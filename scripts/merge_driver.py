#!/usr/bin/env python3
"""Shared helpers for the repository's opt-in Git merge drivers.

Provides the common `Refusal` exception, three-way value selection (`pick`), atomic file
replacement (`write_atomic`), and a fail-closed Git merge-driver runner (`run_fail_closed_driver`)
that falls back to `git merge-file` and exits 1 on any refusal or error.
"""

from __future__ import annotations

from collections.abc import Callable
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import TypeVar

T = TypeVar("T")


class Refusal(Exception):
    """The structured merge cannot decide; a person must resolve the conflict."""


def pick(label: str, base: T | None, ours: T | None, theirs: T | None) -> T | None:
    """Three-way choice: a one-sided change wins; identical changes agree."""
    if ours == theirs or theirs == base:
        return ours
    if ours == base:
        return theirs
    raise Refusal(f"both sides changed {label} differently")


def write_atomic(path: str, data: bytes) -> None:
    """Replace the file at `path` with `data` atomically."""
    target = Path(path).resolve()
    fd, tmp = tempfile.mkstemp(dir=target.parent, prefix=f".{target.name}.")
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(data)
        os.replace(tmp, target)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def run_fail_closed_driver(name: str, merger: Callable[[str, str, str], str],
                           base_path: str, ours_path: str, theirs_path: str) -> int:
    """Git merge driver: write the structured merge to `ours_path`, else leave `git merge-file`'s
    text merge and exit 1 so Git always reports a conflict on refusal or error."""
    try:
        texts = [Path(p).read_bytes().decode("utf-8") for p in (base_path, ours_path, theirs_path)]
        write_atomic(ours_path, merger(*texts).encode("utf-8"))
        return 0
    except Exception as err:  # noqa: BLE001 - every failure leaves a conflict
        print(f"{name}: {err}; leaving a text merge as a conflict", file=sys.stderr)
    merged = subprocess.run(
        ["git", "merge-file", "-p", "-L", "ours", "-L", "base", "-L", "theirs",
         ours_path, base_path, theirs_path],
        capture_output=True,
    )
    if 0 <= merged.returncode < 128:  # the number of conflicts; 255 is an error
        write_atomic(ours_path, merged.stdout)
    return 1
