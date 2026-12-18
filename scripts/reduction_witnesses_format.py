#!/usr/bin/env python3
"""Shared schema and canonical formatter for `scripts/reduction_witnesses_baseline.json`.

Imported by both `scripts/check_reduction_witnesses.py` (the post-build reduction-witness checker)
and `scripts/resolve_witnesses_conflict.py` (the opt-in `witnessesjson` Git merge driver) so both
share one schema definition and canonical JSON formatting.
"""

from __future__ import annotations

import json

BASELINE_REL = "scripts/reduction_witnesses_baseline.json"
KINDS = ("gap", "via_certified_program", "exempt")
VIA = "via_certified_program"
# The declarations that a `via_certified_program` entry names.
VIA_FIELDS = ("program", "certificate", "equality", "headline")
# The file that holds the equality, when it is not the entry's `module`.
EQUALITY_MODULE = "equality_module"
# An entry whose equality holds only at the headline's instance: `"scope": "instance"`, with the
# reduction's consumers outside its module pinned by name, each with one of `TAGS`.
SCOPE, INSTANCE, CONSUMERS = "scope", "instance", "consumers"
TAGS = ("headline", "concrete", "reduction")
# The fields of an entry of each kind, in the order they are written; `EQUALITY_MODULE` is
# optional, and so are `SCOPE` and `CONSUMERS`, which come together.
FIELDS = {"gap": ("module", "kind", "why"), "exempt": ("module", "kind", "why"),
          VIA: ("module", "kind", "program", "certificate", "equality", EQUALITY_MODULE,
                "headline", SCOPE, CONSUMERS, "why")}
OPTIONAL = frozenset({EQUALITY_MODULE, SCOPE, CONSUMERS})


def valid_entry(value: object) -> bool:
    """Whether a baseline value has the fields of its kind, the optional ones aside, as strings,
    a `via_certified_program` entry names its four declarations, and an entry scoped to one
    instance has `"scope": "instance"` with its consumers, an object from names to `TAGS`."""
    if not isinstance(value, dict):
        return False
    kind = value.get("kind")
    if not isinstance(kind, str) or kind not in KINDS:
        return False
    fields = set(FIELDS[kind])
    consumers = value.get(CONSUMERS, {})
    return (fields - OPTIONAL <= set(value) <= fields
            and (SCOPE in value) == (CONSUMERS in value)
            and all(isinstance(v, str) for f, v in value.items() if f != CONSUMERS)
            and bool(value["module"].strip())
            and all(value[f].strip() for f in (*VIA_FIELDS, EQUALITY_MODULE) if f in value)
            and value.get(SCOPE, INSTANCE) == INSTANCE
            and isinstance(consumers, dict)
            and all(isinstance(n, str) and n.strip() and isinstance(t, str) and t in TAGS
                    for n, t in consumers.items()))


def normalize_entry(entry: dict) -> dict:
    """Return `entry` with fields in canonical `FIELDS` order and sorted `consumers` keys."""
    def value(f: str) -> object:
        return dict(sorted(entry[f].items())) if f == CONSUMERS else entry[f]

    return {f: value(f) for f in FIELDS[entry["kind"]] if f in entry}


def baseline_text(entries: dict[str, dict]) -> str:
    """One entry per line, grouped by module, so concurrent edits rarely touch the same lines."""
    order = sorted(entries, key=lambda n: (entries[n]["module"], n))
    lines = [f" {json.dumps(n, ensure_ascii=False)}: "
             + json.dumps(normalize_entry(entries[n]), ensure_ascii=False)
             for n in order]
    return "{\n" + ",\n".join(lines) + ("\n" if lines else "") + "}\n"
