#!/usr/bin/env python3
"""Shared table schema and row parser for `manual/programs-crypto-and-probability/assumptions.md`.

Imported by both `scripts/check_hardness_assumptions.py` (the post-build inventory checker) and
`scripts/resolve_assumptions_conflict.py` (the opt-in `assumptionsmd` Git merge driver) so both
share one definition of the inventory table header, statuses, cell splitting and name
normalization.
"""

from __future__ import annotations

import re

INVENTORY_REL = "manual/programs-crypto-and-probability/assumptions.md"
HEADER = ["Assumption", "Status", "Source definition", "Deviations or relation", "Nonvacuity"]
STATUSES = ("standard", "novel", "vocabulary")
CODE = re.compile(r"`([^`]+)`")
PREFIX = "Cslib.Crypto."


def cells(line: str) -> list[str]:
    """The cells of a Markdown table row, splitting at `|` outside code spans."""
    out, current, code = [], "", False
    for ch in line.strip().strip("|"):
        if ch == "`":
            code = not code
        if ch == "|" and not code:
            out.append(current.strip())
            current = ""
        else:
            current += ch
    return out + [current.strip()]


def normalize_name(raw: str) -> str:
    """Resolve an inventory assumption name relative to `Cslib.Crypto.` unless already qualified."""
    return raw if raw.startswith("Cslib.") else PREFIX + raw


def is_separator_line(line: str) -> bool:
    """Whether `line` contains only Markdown table separator characters (`|`, `-`, `:`, space)."""
    return set(line.replace("|", "").strip()) <= set("-: ")


def is_valid_separator(line: str) -> bool:
    """Whether `line` is a well-formed 5-column Markdown separator row for an inventory table."""
    stripped = line.strip()
    if not (stripped.startswith("|") and stripped.endswith("|")):
        return False
    if not is_separator_line(stripped):
        return False
    cols = cells(stripped)
    return len(cols) == len(HEADER) and all("-" in col for col in cols)


def parse_row_cells(line: str) -> tuple[str, str, str, str, str]:
    """Parse an inventory table row into `(name, status, source, relation, nonvacuity)` or raise
    `ValueError` with a diagnostic message."""
    row = cells(line)
    if len(row) != len(HEADER):
        raise ValueError(f"expected {len(HEADER)} cells, found {len(row)}")
    names = CODE.findall(row[0])
    if len(names) != 1:
        raise ValueError("the first cell names one declaration in backticks")
    status = row[1].strip().lower()
    if status not in STATUSES:
        raise ValueError(f"status {row[1]!r} is not one of {', '.join(STATUSES)}")
    return normalize_name(names[0]), status, row[2], row[3], row[4]
