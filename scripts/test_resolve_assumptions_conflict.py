"""Tests for scripts/resolve_assumptions_conflict.py."""

from __future__ import annotations

import contextlib
import io
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import assumptions_format as af  # noqa: E402
import resolve_assumptions_conflict as rac  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]
SCRIPT = pathlib.Path(rac.__file__).resolve()
HEADER = "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
SEP = "|---|---|---|---|---|\n"


def row(name: str, status: str = "standard", source: str = "[K1] Def 1",
        relation: str = "—", nonvacuity: str = "—") -> str:
    return f"| `{name}` | {status} | {source} | {relation} | {nonvacuity} |"


def section(heading: str, *rows: str, intro: str = "", outro: str = "") -> str:
    parts = [f"## {heading}"]
    if intro:
        parts.append(intro)
    if rows:
        parts.append(HEADER + SEP + "\n".join(rows))
    if outro:
        parts.append(outro)
    return "\n\n".join(parts)


def doc(*sections: str, preamble: str = "# Assumptions inventory") -> str:
    return "\n\n".join((preamble, *sections)) + "\n"


def merge_file_returncode(base: str, ours: str, theirs: str) -> int:
    with tempfile.TemporaryDirectory() as tmp:
        paths = [os.path.join(tmp, name) for name in ("base", "ours", "theirs")]
        for path, text in zip(paths, (base, ours, theirs)):
            pathlib.Path(path).write_text(text, encoding="utf-8")
        return subprocess.run(
            ["git", "merge-file", "-p", paths[1], paths[0], paths[2]], capture_output=True
        ).returncode


class MergeAssumptionsTests(unittest.TestCase):
    def merged(self, base: str, ours: str, theirs: str) -> str:
        """Merge three ways and assert symmetry under swapping `ours` and `theirs`."""
        result = rac.merge_assumptions(base, ours, theirs)
        self.assertEqual(rac.merge_assumptions(base, theirs, ours), result)
        return result

    def test_disjoint_appends_and_mid_table_inserts_are_symmetric(self) -> None:
        base = doc(
            section("Group", row("Alpha"), row("Zeta")),
            section("Other", row("Cslib.Other.X", status="vocabulary", source="—", relation="G")),
        )
        ours = doc(
            section("Group", row("Alpha"), row("Zeta"), row("Gamma")),
            section("Other", row("Cslib.Other.X", status="vocabulary", source="—", relation="G")),
        )
        theirs = doc(
            section("Group", row("Alpha"), row("Zeta"), row("Beta")),
            section(
                "Other",
                row("Cslib.Other.X", status="vocabulary", source="—", relation="G"),
                row("Cslib.Other.Y", status="novel", source="—", relation="Rel"),
            ),
        )
        result = self.merged(base, ours, theirs)
        self.assertEqual(
            result,
            doc(
                section("Group", row("Alpha"), row("Zeta"), row("Beta"), row("Gamma")),
                section(
                    "Other",
                    row("Cslib.Other.X", status="vocabulary", source="—", relation="G"),
                    row("Cslib.Other.Y", status="novel", source="—", relation="Rel"),
                ),
            ),
        )

    def test_one_sided_row_deletion_merges_with_unrelated_edit_and_append(self) -> None:
        base = doc(section("Encryption", row("Alpha"), row("Beta"), row("Gamma")))
        ours = doc(section("Encryption", row("Alpha"), row("Gamma")))
        theirs = doc(section("Encryption", row("Alpha", nonvacuity="test_a"), row("Beta"),
                             row("Gamma"), row("Delta")))
        self.assertEqual(
            self.merged(base, ours, theirs),
            doc(section("Encryption", row("Alpha", nonvacuity="test_a"), row("Gamma"),
                        row("Delta"))),
        )
        # Deleting the last row while the other side appends right after it merges cleanly.
        ours_last = doc(section("Encryption", row("Alpha"), row("Beta")))
        theirs_append = doc(section("Encryption", row("Alpha"), row("Beta"), row("Gamma"),
                                    row("Delta")))
        self.assertEqual(
            self.merged(base, ours_last, theirs_append),
            doc(section("Encryption", row("Alpha"), row("Beta"), row("Delta"))),
        )

    def test_one_sided_new_section_and_table_merges_with_edits_elsewhere(self) -> None:
        base = doc(
            section("One-way", row("OWF")),
            section("Hashing", row("CRH")),
        )
        ours = doc(
            section("One-way", row("OWF")),
            section("Programmable PRFs", row("PPRF")),
            section("Hashing", row("CRH")),
        )
        # Disjoint section edit (and also an adjacent append at the end of `One-way`).
        theirs = doc(
            section("One-way", row("OWF"), row("PRF")),
            section("Hashing", row("CRH", nonvacuity="test_crh")),
        )
        self.assertEqual(
            self.merged(base, ours, theirs),
            doc(
                section("One-way", row("OWF"), row("PRF")),
                section("Programmable PRFs", row("PPRF")),
                section("Hashing", row("CRH", nonvacuity="test_crh")),
            ),
        )

    def test_both_sides_adding_different_new_sections_at_same_gap_interleaves(self) -> None:
        base = doc(section("Alpha", row("A")), section("Zeta", row("Z")))
        ours = doc(section("Alpha", row("A")), section("Gamma", row("G")), section("Zeta", row("Z")))
        theirs = doc(section("Alpha", row("A")), section("Beta", row("B")),
                     section("Zeta", row("Z")))
        self.assertEqual(
            self.merged(base, ours, theirs),
            doc(section("Alpha", row("A")), section("Beta", row("B")),
                section("Gamma", row("G")), section("Zeta", row("Z"))),
        )

    def test_one_sided_bare_table_addition_and_prose_section_gaining_table(self) -> None:
        # A prose-only section gains a table on one side while the other edits an earlier line.
        base_prose = doc(section("Notes", intro="Line 1.\n\nLine 2.\n\nLine 3."))
        ours_prose = doc(section("Notes", row("NewRow"), intro="Line 1.\n\nLine 2.\n\nLine 3."))
        theirs_prose = doc(section("Notes", intro="Line 1 edited.\n\nLine 2.\n\nLine 3."))
        self.assertEqual(
            self.merged(base_prose, ours_prose, theirs_prose),
            doc(section("Notes", row("NewRow"), intro="Line 1 edited.\n\nLine 2.\n\nLine 3.")),
        )
        # Adding a bare second table inside an existing section while the other side edits table 1.
        base_bare = doc(section("Group", row("Alpha")))
        ours_bare = base_bare + "\n" + HEADER + SEP + row("Beta") + "\n"
        theirs_bare = doc(section("Group", row("Alpha", nonvacuity="test_a")))
        self.assertEqual(
            self.merged(base_bare, ours_bare, theirs_bare),
            theirs_bare + "\n" + HEADER + SEP + row("Beta") + "\n",
        )

    def test_disjoint_prose_edits_and_subsections_merge(self) -> None:
        base = doc(
            section("Lattice", row("LWE"),
                    outro="### Note on LWE\n\nFirst line.\n\nSecond line.\n\nThird line."),
            preamble="# Assumptions inventory\n\nPara 1.\n\nPara 2.\n\nPara 3.",
        )
        ours = base.replace("Para 1.", "Para 1 revised.").replace("First line.", "First edited.")
        theirs = base.replace("Para 3.", "Para 3 revised.").replace("Third line.", "Third edited.")
        expected = ours.replace("Para 3.", "Para 3 revised.").replace(
            "Third line.", "Third edited."
        )
        self.assertEqual(self.merged(base, ours, theirs), expected)

    def test_one_sided_separator_and_header_reformatting_merges(self) -> None:
        base = doc(section("Group", row("Alpha")))
        reformatted_sep = "| --- | --- | --- | --- | --- |\n"
        ours = base.replace(SEP, reformatted_sep)
        theirs = doc(section("Group", row("Alpha"), row("Beta")))
        self.assertEqual(
            self.merged(base, ours, theirs),
            theirs.replace(SEP, reformatted_sep),
        )

    def test_pipes_inside_code_spans_and_commonmark_fences(self) -> None:
        base = doc(
            section("Group", row("Alpha", relation="`a | b`"),
                    outro="```markdown\n| not | a | table |\n```"),
        )
        ours = doc(
            section("Group", row("Alpha", relation="`a | b`"), row("Beta"),
                    outro="```markdown\n| not | a | table |\n```"),
        )
        theirs = doc(
            section("Group", row("Alpha", relation="`a | b`"), row("Gamma"),
                    outro="```markdown\n| not | a | table |\n```"),
        )
        merged = self.merged(base, ours, theirs)
        self.assertIn("`a | b`", merged)
        self.assertIn(row("Beta"), merged)
        self.assertIn(row("Gamma"), merged)
        # CommonMark §4.5: leading tab is NOT a fenced code block opener, so a pipe line after it
        # must be rejected rather than silently masked.
        tab_fence = base + "\n\t```\n| not | a | table |\n\t```\n"
        with self.assertRaises(rac.Refusal):
            rac.merge_assumptions(base, tab_fence, theirs)
        # Unclosed fenced code block is refused.
        unclosed = base + "\n```markdown\n| not | closed |\n"
        with self.assertRaises(rac.Refusal):
            rac.merge_assumptions(base, unclosed, theirs)

    def test_real_assumptions_inventory_round_trips_and_merges_disjoint_appends(self) -> None:
        real = (ROOT / af.INVENTORY_REL).read_text(encoding="utf-8")
        self.assertEqual(rac.merge_assumptions(real, real, real), real)
        ours = real + row("SyntheticA") + "\n"
        theirs = real + row("SyntheticB") + "\n"
        merged = self.merged(real, ours, theirs)
        self.assertTrue(merged.endswith(row("SyntheticA") + "\n" + row("SyntheticB") + "\n"))

    def test_fail_closed_cases(self) -> None:
        base = doc(section("Group", row("Alpha"), row("Beta")))
        # Identical additions agree.
        same = doc(section("Group", row("Alpha"), row("Beta"), row("Gamma")))
        self.assertEqual(self.merged(base, same, same), same)

        bad_inputs = (
            ("crlf", base.replace("\n", "\r\n")),
            ("no_trailing_nl", base.rstrip("\n")),
            ("duplicate_row", doc(section("Group", row("Alpha"), row("Beta"), row("Alpha")))),
            ("duplicate_qualified_row",
             doc(section("Group", row("Alpha"), row("Beta"), row("Cslib.Crypto.Alpha")))),
            ("duplicate_section", base + "\n" + section("Group", row("Gamma")) + "\n"),
            ("short_row", base + "| `Gamma` | standard |\n"),
            ("no_backtick_name", base + "| Gamma | standard | [K1] | — | — |\n"),
            ("bad_status", base + row("Gamma", status="assumed") + "\n"),
            ("missing_trailing_pipe", base + "| `Gamma` | standard | [K1] | — | —\n"),
            ("orphaned_pipe_row", base + "\n" + row("Gamma") + "\n"),
            ("header_changed", base.replace("| Nonvacuity |", "| Test |")),
            ("bad_separator", base.replace("|---|---|---|---|---|", "|---|---|---|---|")),
        )
        for label, bad in bad_inputs:
            with self.subTest(label=label), self.assertRaises(rac.Refusal):
                rac.merge_assumptions(base, bad, base + row("Delta") + "\n")

        # Conflicting row edits, delete-vs-edit, conflicting same-key additions, conflicting prose,
        # conflicting separator edits, and duplicate key inserted in different sections/tables.
        two = doc(section("Group", row("Alpha"), row("Beta")), section("Other", row("Zeta")))
        conflict_cases = (
            ("same_row_edit", base,
             doc(section("Group", row("Alpha", source="[K1]"), row("Beta"))),
             doc(section("Group", row("Alpha", source="[K2]"), row("Beta")))),
            ("delete_vs_edit", base,
             doc(section("Group", row("Alpha"))),
             doc(section("Group", row("Alpha"), row("Beta", nonvacuity="test_b")))),
            ("same_key_diff_text", base,
             base + row("Gamma", source="[K1]") + "\n",
             base + row("Gamma", source="[K2]") + "\n"),
            ("same_key_diff_gaps", base,
             doc(section("Group", row("Gamma"), row("Alpha"), row("Beta"))),
             doc(section("Group", row("Alpha"), row("Gamma"), row("Beta")))),
            ("same_key_diff_tables", two,
             doc(section("Group", row("Alpha"), row("Beta"), row("Dup")),
                 section("Other", row("Zeta"))),
             doc(section("Group", row("Alpha"), row("Beta")),
                 section("Other", row("Zeta"), row("Dup")))),
            ("delete_section_vs_edit", two,
             doc(section("Group", row("Alpha"), row("Beta"))),
             doc(section("Group", row("Alpha"), row("Beta")),
                 section("Other", row("Zeta", nonvacuity="test_z")))),
            ("same_prose_line", base,
             base.replace("# Assumptions inventory", "# Inventory A"),
             base.replace("# Assumptions inventory", "# Inventory B")),
            ("conflicting_separators", base,
             base.replace(SEP, "| --- | --- | --- | --- | --- |\n"),
             base.replace(SEP, "|:---|:---|:---|:---|:---|\n")),
        )
        for label, b, o, t in conflict_cases:
            with self.subTest(label=label):
                with self.assertRaises(rac.Refusal):
                    rac.merge_assumptions(b, o, t)
                with self.assertRaises(rac.Refusal):
                    rac.merge_assumptions(b, t, o)

    @unittest.skipUnless(shutil.which("git"), "git is required")
    def test_driver_fails_closed_even_when_git_merge_file_would_exit_zero(self) -> None:
        # Duplicate key inserted in two different sections merges cleanly under plain `git
        # merge-file`, yet the driver MUST exit 1 rather than silently accepting a duplicate key.
        base = doc(section("Group", row("Alpha")), section("Other", row("Zeta")))
        ours = doc(section("Group", row("Alpha"), row("Dup")), section("Other", row("Zeta")))
        theirs = doc(section("Group", row("Alpha")), section("Other", row("Zeta"), row("Dup")))
        self.assertEqual(merge_file_returncode(base, ours, theirs), 0)
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            b_p, o_p, t_p = tmp / "base", tmp / "ours", tmp / "theirs"
            b_p.write_text(base, encoding="utf-8")
            o_p.write_text(ours, encoding="utf-8")
            t_p.write_text(theirs, encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = rac.main(["--driver", str(b_p), str(o_p), str(t_p)])
            self.assertEqual(rc, 1)
            self.assertIn("duplicate assumption", err.getvalue())

    @unittest.skipUnless(shutil.which("git"), "git is required")
    def test_driver_cli_resolves_disjoint_appends(self) -> None:
        base = doc(section("Group", row("Alpha")))
        ours = doc(section("Group", row("Alpha"), row("Gamma")))
        theirs = doc(section("Group", row("Alpha"), row("Beta")))
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            b_p, o_p, t_p = tmp / "base", tmp / "ours", tmp / "theirs"
            b_p.write_text(base, encoding="utf-8")
            o_p.write_text(ours, encoding="utf-8")
            t_p.write_text(theirs, encoding="utf-8")
            self.assertEqual(rac.main(["--driver", str(b_p), str(o_p), str(t_p)]), 0)
            self.assertEqual(
                o_p.read_text(encoding="utf-8"),
                doc(section("Group", row("Alpha"), row("Beta"), row("Gamma"))),
            )


if __name__ == "__main__":
    unittest.main()
