#!/usr/bin/env python3
"""Git merge driver for `manual/programs-crypto-and-probability/assumptions.md`.

`manual/programs-crypto-and-probability/assumptions.md` organizes named hardness assumptions into
Markdown sections (`## …` and `### …`) containing prose notes and five-column inventory tables
(`scripts/assumptions_format.py`). Pull requests routinely append, update, or retire rows in the
same table, add new sections, or edit disjoint lines of prose. A plain text merge reports adjacent
row appends or boundary edits as conflicts; this driver merges them symmetrically:

- sections (`## …`) and subsections (`### …`) merge three ways by heading, interleaving disjoint
  new sections added at the same gap in heading order and preserving one-sided section additions
  and deletions while refusing delete-vs-edit conflicts;
- prose chunks merge line by line three ways (`resolve_sources_conflict.merge_lines`), keeping
  disjoint line edits and refusing overlapping insertions or accidental Setext headings;
- inventory table headers and separators take one-sided updates (`pick`) and refuse two-sided
  conflicting changes;
- inventory table rows merge three ways by normalized assumption name (`merge3` + `combine_keys`),
  interleaving disjoint additions at the same gap in normalized key order, taking one-sided row
  edits and deletions, and refusing delete-vs-edit conflicts, two-sided conflicting edits on the
  same key, duplicate keys anywhere in the merged document, or malformed table syntax.

Any refusal or error leaves `git merge-file`'s text merge and exits 1, so Git reports a conflict.

`.gitattributes` names the driver `assumptionsmd` for
`manual/programs-crypto-and-probability/assumptions.md`; enable it once per clone with

    git config merge.assumptionsmd.driver 'python3 scripts/resolve_assumptions_conflict.py --driver %O %A %B'

Where it is not configured (on GitHub, or in another clone), Git uses its ordinary text merge.
`scripts/check_restack.py` and `scripts/restack_mechanical.py` run this checkout's driver for the
file whatever the local configuration says.
"""

from __future__ import annotations

import argparse
import collections
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import assumptions_format as af  # noqa: E402
from merge_driver import Refusal, pick, run_fail_closed_driver  # noqa: E402
import resolve_sources_conflict as rsc  # noqa: E402
import sources_format  # noqa: E402

ASSUMPTIONS = af.INVENTORY_REL
H2_HEADING = re.compile(r" {0,3}##[ \t]+\S")
H3_HEADING = re.compile(r" {0,3}###[ \t]+\S")


@dataclass(frozen=True)
class Table:
    """One validated inventory table: its raw header, separator, and `(key, raw_line)` rows."""
    header: str
    sep: str
    rows: list[tuple[str, str]]

    def to_lines(self) -> list[str]:
        return [self.header, self.sep, *(raw for _, raw in self.rows)]


def _fence_end(lines: list[str], i: int, side: str) -> int | None:
    """Exclusive end line of a CommonMark §4.5 fenced code block at `lines[i]`, refusing unclosed
    fences."""
    end = sources_format.fence_end(lines, i)
    if end is None:
        return None
    fence = sources_format.FENCE.match(lines[i])
    assert fence is not None
    close = re.compile(
        rf" {{0,3}}{re.escape(fence.group(1)[0])}{{{len(fence.group(1))},}}[ \t]*$"
    )
    if end == len(lines) and (end == i + 1 or not close.match(lines[end - 1])):
        raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: unclosed fenced code block")
    return end


def _parse_block_tables(lines: list[str], side: str, *, seen: set[str] | None = None
                        ) -> tuple[list[list[str]], list[Table]]:
    """Split `lines` into non-table prose line chunks and strictly validated inventory tables."""
    chunks: list[list[str]] = []
    tables: list[Table] = []
    chunk: list[str] = []
    i = 0
    while i < len(lines):
        if (end := _fence_end(lines, i, side)) is not None:
            chunk.extend(lines[i:end])
            i = end
            continue
        line = lines[i]
        if line.lstrip().startswith("|"):
            if af.cells(line) != af.HEADER:
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: unexpected pipe line outside "
                              "an inventory table")
            stripped = line.strip()
            if not (stripped.startswith("|") and stripped.endswith("|")):
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: malformed table header")
            if i + 1 >= len(lines) or not af.is_valid_separator(lines[i + 1]):
                raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: missing or malformed table "
                              "separator")
            chunks.append(chunk)
            chunk = []
            header, sep = line, lines[i + 1]
            i += 2
            rows: list[tuple[str, str]] = []
            while i < len(lines) and lines[i].lstrip().startswith("|"):
                row_line = lines[i]
                if (af.cells(row_line) == af.HEADER or af.is_valid_separator(row_line)
                        or af.is_separator_line(row_line)):
                    raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: unexpected header or "
                                  "separator inside table")
                row_stripped = row_line.strip()
                if not (row_stripped.startswith("|") and row_stripped.endswith("|")):
                    raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: malformed table row")
                try:
                    key, _, _, _, _ = af.parse_row_cells(row_line)
                except ValueError as err:
                    raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: {err}") from err
                if seen is not None:
                    if key in seen:
                        raise Refusal(f"{ASSUMPTIONS} ({side}) line {i + 1}: duplicate assumption "
                                      f"`{key}`")
                    seen.add(key)
                rows.append((key, row_line))
                i += 1
            tables.append(Table(header, sep, rows))
            continue
        chunk.append(line)
        i += 1
    chunks.append(chunk)
    return chunks, tables


def _split_sections(lines: list[str], heading_re: re.Pattern[str], side: str, what: str
                    ) -> tuple[list[str], list[str], dict[str, list[str]]]:
    """Split `lines` into a preamble and unique heading sections outside fenced code blocks."""
    starts: list[int] = []
    keys: list[str] = []
    i = 0
    while i < len(lines):
        if (end := _fence_end(lines, i, side)) is not None:
            i = end
            continue
        if heading_re.match(lines[i]):
            starts.append(i)
            keys.append(lines[i].rstrip())
        i += 1
    if len(set(keys)) != len(keys):
        dups = sorted(k for k, count in collections.Counter(keys).items() if count > 1)
        raise Refusal(f"{ASSUMPTIONS} ({side}) has duplicate {what} `{dups[0]}`")

    def trimmed(a: int, b: int) -> list[str]:
        while b > a and not lines[b - 1].strip():
            b -= 1
        return lines[a:b]

    bounds = starts + [len(lines)]
    preamble = trimmed(0, bounds[0])
    sections = {key: trimmed(a, b) for key, a, b in zip(keys, bounds, bounds[1:])}
    return preamble, keys, sections


def _parse_document(text: str, side: str) -> tuple[list[str], list[str], dict[str, list[str]]]:
    """Validate one version of `assumptions.md` globally and split it into preamble and `## `
    sections."""
    if "\r" in text:
        raise Refusal(f"{ASSUMPTIONS} ({side}) contains carriage returns")
    if text and not text.endswith("\n"):
        raise Refusal(f"{ASSUMPTIONS} ({side}) does not end with a newline")
    lines = text.split("\n")[:-1]
    seen: set[str] = set()
    _parse_block_tables(lines, side, seen=seen)
    preamble, h2_keys, h2_sections = _split_sections(lines, H2_HEADING, side, "section heading")
    # Also validate subsection heading uniqueness within each block upfront.
    _split_sections(preamble, H3_HEADING, side, "subsection heading")
    for body in h2_sections.values():
        _split_sections(body, H3_HEADING, side, "subsection heading")
    return preamble, h2_keys, h2_sections


def _align_added_tables(b_tables: list[Table], side_chunks: list[list[str]],
                        side_tables: list[Table], label: str
                        ) -> tuple[list[list[str]], list[Table]]:
    """When one side added bare table(s) inside a leaf block without a heading, match each base
    table uniquely by overlapping keys and fold newly added table(s) into their surrounding prose
    chunk so `merge_lines` can place them."""
    if not b_tables or len(side_tables) <= len(b_tables):
        raise Refusal(f"{ASSUMPTIONS}: inventory table count changed in {label}")
    side_key_sets = [{k for k, _ in t.rows} for t in side_tables]
    all_base_keys: set[str] = set()
    matched: list[int] = []
    prev = -1
    for b_table in b_tables:
        b_keys = {k for k, _ in b_table.rows}
        if not b_keys:
            raise Refusal(f"{ASSUMPTIONS}: empty base table cannot be matched in {label}")
        all_base_keys |= b_keys
        hits = [idx for idx, s_keys in enumerate(side_key_sets) if s_keys & b_keys]
        if len(hits) != 1 or hits[0] <= prev:
            raise Refusal(f"{ASSUMPTIONS}: inventory table structure diverged in {label}")
        matched.append(hits[0])
        prev = hits[0]
    matched_set = set(matched)
    for idx, s_keys in enumerate(side_key_sets):
        if idx not in matched_set and (s_keys & all_base_keys):
            raise Refusal(f"{ASSUMPTIONS}: base rows split across tables in {label}")
    new_chunks: list[list[str]] = []
    for slot in range(len(b_tables) + 1):
        lo = 0 if slot == 0 else matched[slot - 1] + 1
        hi = len(side_tables) if slot == len(b_tables) else matched[slot]
        combined = list(side_chunks[lo])
        for u in range(lo, hi):
            combined.extend(side_tables[u].to_lines())
            combined.extend(side_chunks[u + 1])
        new_chunks.append(combined)
    return new_chunks, [side_tables[idx] for idx in matched]


def _merge_table(b_table: Table, o_table: Table, t_table: Table, label: str) -> list[str]:
    """Three-way merge of one inventory table's header, separator, and rows."""
    header = pick(f"{label} header", b_table.header, o_table.header, t_table.header)
    sep = pick(f"{label} separator", b_table.sep, o_table.sep, t_table.sep)
    assert header is not None and sep is not None
    b_keys = [k for k, _ in b_table.rows]
    o_keys = [k for k, _ in o_table.rows]
    t_keys = [k for k, _ in t_table.rows]
    merged_keys = rsc.merge3(b_keys, o_keys, t_keys, f"{label} rows", rsc.combine_keys)
    key_counts = collections.Counter(merged_keys)
    twice = sorted(k for k, count in key_counts.items() if count > 1)
    if twice:
        raise Refusal(f"{ASSUMPTIONS}: `{twice[0]}` appears more than once in {label}")
    b_map, o_map, t_map = dict(b_table.rows), dict(o_table.rows), dict(t_table.rows)
    for key in b_keys:
        if key in key_counts:
            continue
        for side_name, side_map in (("ours", o_map), ("theirs", t_map)):
            if key in side_map and side_map[key] != b_map[key]:
                raise Refusal(f"one side deleted row `{key}` and {side_name} changed it")
    out = [header, sep]
    for key in merged_keys:
        row = pick(f"row `{key}`", b_map.get(key), o_map.get(key), t_map.get(key))
        if row is None:
            raise Refusal(f"{ASSUMPTIONS}: row `{key}` is missing in {label}")
        out.append(row)
    return out


def _merge_leaf_block(b_lines: list[str], o_lines: list[str], t_lines: list[str],
                      label: str) -> list[str]:
    """Three-way merge of a leaf block's prose chunks and inventory tables."""
    if o_lines == t_lines or t_lines == b_lines:
        return list(o_lines)
    if o_lines == b_lines:
        return list(t_lines)
    b_chunks, b_tables = _parse_block_tables(b_lines, "base")
    o_chunks, o_tables = _parse_block_tables(o_lines, "ours")
    t_chunks, t_tables = _parse_block_tables(t_lines, "theirs")
    if not b_tables and (not o_tables or not t_tables):
        return rsc.merge_lines(b_lines, o_lines, t_lines, label)
    if len(o_tables) != len(b_tables):
        o_chunks, o_tables = _align_added_tables(b_tables, o_chunks, o_tables, label)
    if len(t_tables) != len(b_tables):
        t_chunks, t_tables = _align_added_tables(b_tables, t_chunks, t_tables, label)
    out: list[str] = []
    for idx, (b_table, o_table, t_table) in enumerate(zip(b_tables, o_tables, t_tables)):
        out.extend(rsc.merge_lines(b_chunks[idx], o_chunks[idx], t_chunks[idx],
                                   f"{label} prose"))
        out.extend(_merge_table(b_table, o_table, t_table, f"{label} table {idx + 1}"))
    out.extend(rsc.merge_lines(b_chunks[-1], o_chunks[-1], t_chunks[-1], f"{label} prose"))
    return out


def _join_sections(preamble: list[str], blocks: list[list[str]]) -> list[str]:
    """Join non-empty preamble and section blocks with one blank line between adjacent blocks."""
    parts = ([preamble] if preamble else []) + blocks
    out: list[str] = []
    for idx, part in enumerate(parts):
        if idx > 0:
            out.append("")
        out.extend(part)
    return out


def _merge_section_level(
    b_pre: list[str], b_keys: list[str], b_secs: dict[str, list[str]],
    o_pre: list[str], o_keys: list[str], o_secs: dict[str, list[str]],
    t_pre: list[str], t_keys: list[str], t_secs: dict[str, list[str]],
    what: str,
    merge_body: Callable[[list[str], list[str], list[str], str], list[str]],
) -> list[str]:
    """Three-way merge of a preamble and ordered heading-keyed sections."""
    merged_pre = merge_body(b_pre, o_pre, t_pre, f"preamble of {what}")
    merged_keys = rsc.merge3(b_keys, o_keys, t_keys, f"the order of {what}", rsc.combine_keys)
    key_counts = collections.Counter(merged_keys)
    twice = sorted(k for k, count in key_counts.items() if count > 1)
    if twice:
        raise Refusal(f"both sides added or moved {what} `{twice[0]}` to different places")
    for key in b_keys:
        if key in key_counts:
            continue
        for side_name, side_secs in (("ours", o_secs), ("theirs", t_secs)):
            if key in side_secs and side_secs[key] != b_secs[key]:
                raise Refusal(f"one side deleted {what} `{key}` and {side_name} changed it")
    blocks: list[list[str]] = []
    for key in merged_keys:
        b, o, t = b_secs.get(key), o_secs.get(key), t_secs.get(key)
        if b is None:
            if o is not None and t is not None and o != t:
                raise Refusal(f"both sides added {what} `{key}` with different text")
            block = o if o is not None else t
            assert block is not None
        elif o is None or t is None:
            raise Refusal(f"one side deleted {what} `{key}` and the other moved it")
        elif o == t or t == b:
            block = o
        elif o == b:
            block = t
        else:
            block = merge_body(b, o, t, f"{what} `{key}`")
        blocks.append(block)
    return _join_sections(merged_pre, blocks)


def _merge_subsections(b_lines: list[str], o_lines: list[str], t_lines: list[str],
                       label: str) -> list[str]:
    """Three-way merge of one `## ` section (or top-level preamble), splitting on `### `."""
    if o_lines == t_lines or t_lines == b_lines:
        return list(o_lines)
    if o_lines == b_lines:
        return list(t_lines)
    b_pre, b_keys, b_secs = _split_sections(b_lines, H3_HEADING, "base", "subsection heading")
    o_pre, o_keys, o_secs = _split_sections(o_lines, H3_HEADING, "ours", "subsection heading")
    t_pre, t_keys, t_secs = _split_sections(t_lines, H3_HEADING, "theirs", "subsection heading")
    return _merge_section_level(
        b_pre, b_keys, b_secs,
        o_pre, o_keys, o_secs,
        t_pre, t_keys, t_secs,
        f"subsections of {label}",
        _merge_leaf_block,
    )


def merge_assumptions(base: str, ours: str, theirs: str) -> str:
    """Three-way merge of `manual/programs-crypto-and-probability/assumptions.md`, or raise
    `Refusal`."""
    b_pre, b_keys, b_secs = _parse_document(base, "base")
    o_pre, o_keys, o_secs = _parse_document(ours, "ours")
    t_pre, t_keys, t_secs = _parse_document(theirs, "theirs")
    merged_lines = _merge_section_level(
        b_pre, b_keys, b_secs,
        o_pre, o_keys, o_secs,
        t_pre, t_keys, t_secs,
        "sections",
        _merge_subsections,
    )
    result = "\n".join(merged_lines) + ("\n" if merged_lines else "")
    _parse_document(result, "merged")
    return result


def driver(base_path: str, ours_path: str, theirs_path: str) -> int:
    """Git merge driver: write the merged inventory to `ours_path`, else fail closed."""
    return run_fail_closed_driver(
        "resolve_assumptions_conflict", merge_assumptions, base_path, ours_path, theirs_path
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--driver", nargs=3, metavar=("BASE", "OURS", "THEIRS"), required=True,
                        help="run as a git merge driver (%%O %%A %%B)")
    args = parser.parse_args(argv)
    return driver(*args.driver)


if __name__ == "__main__":
    raise SystemExit(main())
