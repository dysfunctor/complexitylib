#!/usr/bin/env python3
"""Git merge driver for `scripts/reduction_witnesses_baseline.json`: merge entries three ways by key.

`scripts/reduction_witnesses_baseline.json` records one uncertified reduction per line, grouped by
`module` and then reduction name (`scripts/reduction_witnesses_format.py`). Two branches that add,
update, or prune entries next to each other conflict as text, although the entry-wise merge is
mechanical: keep each side's disjoint additions, one-sided edits, and one-sided deletions, and
write the merged entries in canonical `(module, name)` order.

Every input version is strictly validated against the baseline schema (rejecting CRLF, missing
trailing newline, invalid JSON, duplicate JSON keys at any nesting level, blank reduction keys, or
malformed entry values). Conflicting edits on the same key, delete-vs-edit conflicts, conflicting
additions of the same key, and schema errors are refused: the driver then leaves `git merge-file`'s
text merge and exits 1, so Git reports a conflict.

`.gitattributes` names the driver `witnessesjson` for `scripts/reduction_witnesses_baseline.json`;
enable it once per clone with

    git config merge.witnessesjson.driver 'python3 scripts/resolve_witnesses_conflict.py --driver %O %A %B'

Where it is not configured (on GitHub, or in another clone), Git uses its ordinary text merge.
`scripts/check_restack.py` and `scripts/restack_mechanical.py` run this checkout's driver for the
file whatever the local configuration says.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from merge_driver import Refusal, pick, run_fail_closed_driver  # noqa: E402
import reduction_witnesses_format as rwf  # noqa: E402

WITNESSES = rwf.BASELINE_REL


def parse_witnesses(text: str, side: str) -> dict[str, dict]:
    """Parse and strictly validate one version of `reduction_witnesses_baseline.json`."""
    if "\r" in text:
        raise Refusal(f"{WITNESSES} ({side}) contains carriage returns")
    if text and not text.endswith("\n"):
        raise Refusal(f"{WITNESSES} ({side}) does not end with a newline")

    def no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
        obj: dict[str, object] = {}
        for key, value in pairs:
            if key in obj:
                raise Refusal(f"{WITNESSES} ({side}) has duplicate JSON key `{key}`")
            obj[key] = value
        return obj

    try:
        data = json.loads(text, object_pairs_hook=no_dup_pairs)
    except json.JSONDecodeError as err:
        raise Refusal(f"{WITNESSES} ({side}) is invalid JSON: {err}") from err
    if not isinstance(data, dict):
        raise Refusal(f"{WITNESSES} ({side}) must be a JSON object")
    entries: dict[str, dict] = {}
    for name, value in data.items():
        if not isinstance(name, str) or not name.strip():
            raise Refusal(f"{WITNESSES} ({side}) has a blank reduction key")
        if not rwf.valid_entry(value):
            raise Refusal(f"{WITNESSES} ({side}) has malformed entry `{name}`")
        entries[name] = rwf.normalize_entry(value)
    return entries


def merge_witnesses(base: str, ours: str, theirs: str) -> str:
    """Three-way merge of `reduction_witnesses_baseline.json`, or raise `Refusal`."""
    b_map = parse_witnesses(base, "base")
    o_map = parse_witnesses(ours, "ours")
    t_map = parse_witnesses(theirs, "theirs")
    merged: dict[str, dict] = {}
    for key in sorted(b_map.keys() | o_map.keys() | t_map.keys()):
        chosen = pick(f"entry `{key}`", b_map.get(key), o_map.get(key), t_map.get(key))
        if chosen is not None:
            merged[key] = chosen
    result = rwf.baseline_text(merged)
    parse_witnesses(result, "merged")
    return result


def driver(base_path: str, ours_path: str, theirs_path: str) -> int:
    """Git merge driver: write the merged baseline to `ours_path`, else fail closed."""
    return run_fail_closed_driver(
        "resolve_witnesses_conflict", merge_witnesses, base_path, ours_path, theirs_path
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
