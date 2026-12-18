"""Tests for scripts/resolve_witnesses_conflict.py."""

from __future__ import annotations

import contextlib
import io
import json
import pathlib
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import reduction_witnesses_format as rwf  # noqa: E402
import resolve_witnesses_conflict as rwc  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]


def entry(module: str, kind: str = "gap", why: str = "tracked in #5293",
          **extra: object) -> dict:
    return {"module": module, "kind": kind, **extra, "why": why}


class MergeWitnessesTests(unittest.TestCase):
    def merged(self, base: str, ours: str, theirs: str) -> str:
        """Merge three ways and assert symmetry under swapping `ours` and `theirs`."""
        result = rwc.merge_witnesses(base, ours, theirs)
        self.assertEqual(rwc.merge_witnesses(base, theirs, ours), result)
        return result

    def test_disjoint_additions_and_empty_base_are_symmetric(self) -> None:
        empty = rwf.baseline_text({})
        e1 = entry("CslibFrontier/B.lean")
        e2 = entry(
            "CslibFrontier/A.lean",
            kind="via_certified_program",
            program="P",
            certificate="C",
            equality="E",
            equality_module="CslibFrontier/A2.lean",
            headline="H",
            scope="instance",
            consumers={"X": "concrete", "H": "headline"},
        )
        ours = rwf.baseline_text({"Cslib.Crypto.b": e1})
        theirs = rwf.baseline_text({"Cslib.Crypto.a": e2})
        self.assertEqual(
            self.merged(empty, ours, theirs),
            rwf.baseline_text({"Cslib.Crypto.a": e2, "Cslib.Crypto.b": e1}),
        )

    def test_one_sided_deletion_and_both_sided_deletion_merge(self) -> None:
        base_entries = {
            "Cslib.Crypto.R01": entry("CslibFrontier/Crypto/A.lean", why="old"),
            "Cslib.Crypto.R02": entry("CslibFrontier/Crypto/B.lean", why="keep"),
        }
        base = rwf.baseline_text(base_entries)
        ours = rwf.baseline_text({"Cslib.Crypto.R02": base_entries["Cslib.Crypto.R02"]})
        theirs = rwf.baseline_text({
            **base_entries,
            "Cslib.Crypto.R21": entry("CslibFrontier/Crypto/Z.lean", why="added"),
        })
        self.assertEqual(
            self.merged(base, ours, theirs),
            rwf.baseline_text({
                "Cslib.Crypto.R02": base_entries["Cslib.Crypto.R02"],
                "Cslib.Crypto.R21": entry("CslibFrontier/Crypto/Z.lean", why="added"),
            }),
        )
        # Both sides deleting the same entry agree (even leaving an empty object).
        only_r01 = rwf.baseline_text({"Cslib.Crypto.R01": base_entries["Cslib.Crypto.R01"]})
        self.assertEqual(self.merged(only_r01, rwf.baseline_text({}), rwf.baseline_text({})),
                         rwf.baseline_text({}))

    def test_real_witnesses_baseline_round_trips_and_merges_disjoint_appends(self) -> None:
        real = (ROOT / rwf.BASELINE_REL).read_text(encoding="utf-8")
        self.assertEqual(rwc.merge_witnesses(real, real, real), real)
        data = json.loads(real)
        ours = rwf.baseline_text({**data, "Cslib.Crypto.SyntheticA": entry("CslibFrontier/A.lean")})
        theirs = rwf.baseline_text(
            {**data, "Cslib.Crypto.SyntheticB": entry("CslibFrontier/B.lean")}
        )
        merged = self.merged(real, ours, theirs)
        self.assertEqual(len(json.loads(merged)), len(data) + 2)

    def test_unhashable_json_values_are_rejected_without_type_error(self) -> None:
        base = rwf.baseline_text({"Cslib.Crypto.A": entry("CslibFrontier/A.lean")})
        valid_theirs = rwf.baseline_text({
            "Cslib.Crypto.A": entry("CslibFrontier/A.lean"),
            "Cslib.Crypto.B": entry("CslibFrontier/B.lean"),
        })
        unhashable_entries = (
            {"module": "D.lean", "kind": [], "why": "x"},
            {"module": "D.lean", "kind": {}, "why": "x"},
            entry("D.lean", kind="via_certified_program", program="P", certificate="C",
                  equality="E", headline="H", scope="instance", consumers={"X": []}),
            entry("D.lean", kind="via_certified_program", program="P", certificate="C",
                  equality="E", headline="H", scope="instance", consumers={"X": {}}),
        )
        for bad_entry in unhashable_entries:
            self.assertFalse(rwf.valid_entry(bad_entry))
            bad = json.dumps({"Cslib.Crypto.A": entry("CslibFrontier/A.lean"),
                              "Cslib.Crypto.Bad": bad_entry}) + "\n"
            with self.subTest(bad_entry=bad_entry), self.assertRaises(rwc.Refusal):
                rwc.merge_witnesses(base, bad, valid_theirs)

    def test_fail_closed_cases(self) -> None:
        base_entries = {
            "Cslib.Crypto.A": entry("CslibFrontier/A.lean", why="base"),
            "Cslib.Crypto.B": entry("CslibFrontier/B.lean", why="base"),
        }
        base = rwf.baseline_text(base_entries)
        valid_theirs = rwf.baseline_text({
            **base_entries, "Cslib.Crypto.C": entry("CslibFrontier/C.lean"),
        })
        bad_cases = (
            ("crlf", base.replace("\n", "\r\n")),
            ("no_trailing_nl", base.rstrip("\n")),
            ("invalid_json", "{not json\n"),
            ("non_object", "[]\n"),
            ("duplicate_json_key",
             '{\n "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "x"},\n'
             ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "y"}\n}\n'),
            ("blank_key", json.dumps({" ": entry("A.lean")}) + "\n"),
            ("blank_module", json.dumps({**base_entries, "Cslib.Crypto.D": entry("  ")}) + "\n"),
            ("bad_kind", json.dumps({
                **base_entries, "Cslib.Crypto.D": entry("D.lean", kind="other")}) + "\n"),
            ("extra_field", json.dumps({
                **base_entries, "Cslib.Crypto.D": {**entry("D.lean"), "extra": "x"}}) + "\n"),
            ("missing_why", json.dumps({
                **base_entries, "Cslib.Crypto.D": {"module": "D.lean", "kind": "gap"}}) + "\n"),
            ("scope_without_consumers", json.dumps({
                **base_entries,
                "Cslib.Crypto.D": entry(
                    "D.lean", kind="via_certified_program", program="P", certificate="C",
                    equality="E", headline="H", scope="instance"),
            }) + "\n"),
            ("bad_consumer_tag", json.dumps({
                **base_entries,
                "Cslib.Crypto.D": entry(
                    "D.lean", kind="via_certified_program", program="P", certificate="C",
                    equality="E", headline="H", scope="instance", consumers={"X": "bogus"}),
            }) + "\n"),
        )
        for label, bad in bad_cases:
            with self.subTest(label=label), self.assertRaises(rwc.Refusal):
                rwc.merge_witnesses(base, bad, valid_theirs)

        # Conflicting edit on same key, delete-vs-edit, and conflicting addition of same key.
        conflicts = (
            ("same_key_edit",
             rwf.baseline_text({**base_entries, "Cslib.Crypto.A": entry("A.lean", why="1")}),
             rwf.baseline_text({**base_entries, "Cslib.Crypto.A": entry("A.lean", why="2")})),
            ("delete_vs_edit",
             rwf.baseline_text({"Cslib.Crypto.B": base_entries["Cslib.Crypto.B"]}),
             rwf.baseline_text({**base_entries, "Cslib.Crypto.A": entry("A.lean", why="edited")})),
            ("same_key_add",
             rwf.baseline_text({**base_entries, "Cslib.Crypto.D": entry("D.lean", why="1")}),
             rwf.baseline_text({**base_entries, "Cslib.Crypto.D": entry("D.lean", why="2")})),
        )
        for label, ours, theirs in conflicts:
            with self.subTest(label=label):
                with self.assertRaises(rwc.Refusal):
                    rwc.merge_witnesses(base, ours, theirs)
                with self.assertRaises(rwc.Refusal):
                    rwc.merge_witnesses(base, theirs, ours)

    @unittest.skipUnless(shutil.which("git"), "git is required")
    def test_driver_cli_resolves_and_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = pathlib.Path(tmpdir)
            base_p, ours_p, theirs_p = tmp / "base", tmp / "ours", tmp / "theirs"
            base_p.write_text(rwf.baseline_text({"Cslib.Crypto.A": entry("A.lean")}))
            ours_p.write_text(rwf.baseline_text({
                "Cslib.Crypto.A": entry("A.lean"),
                "Cslib.Crypto.B": entry("B.lean"),
            }))
            theirs_p.write_text(rwf.baseline_text({
                "Cslib.Crypto.A": entry("A.lean"),
                "Cslib.Crypto.C": entry("C.lean"),
            }))
            self.assertEqual(rwc.main(["--driver", str(base_p), str(ours_p), str(theirs_p)]), 0)
            self.assertEqual(set(json.loads(ours_p.read_text())),
                             {"Cslib.Crypto.A", "Cslib.Crypto.B", "Cslib.Crypto.C"})

            # Delete-vs-edit must fail closed with exit 1.
            base_p.write_text(rwf.baseline_text({"Cslib.Crypto.A": entry("A.lean", why="base")}))
            ours_p.write_text(rwf.baseline_text({}))
            theirs_p.write_text(rwf.baseline_text({"Cslib.Crypto.A": entry("A.lean", why="edit")}))
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = rwc.main(["--driver", str(base_p), str(ours_p), str(theirs_p)])
            self.assertEqual(rc, 1)
            self.assertIn("both sides changed", err.getvalue())


if __name__ == "__main__":
    unittest.main()
