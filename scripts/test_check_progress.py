"""Exercise live audit progress through both check runners, with real subprocesses."""

import io
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import time
import unittest
from contextlib import redirect_stdout
from unittest.mock import MagicMock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_progress as progress  # noqa: E402
import full_check as full  # noqa: E402
import quick_check as quick  # noqa: E402


CHILD = """
from pathlib import Path
import sys, time
root = Path(sys.argv[1])
print('retained diagnostic', flush=True)
print('Cache-restore audit: checking 1 source(s) serially.', flush=True)
deadline = time.monotonic() + 5
while not (root / 'seen').exists():
    if time.monotonic() > deadline:
        raise SystemExit(99)
    time.sleep(0.01)
print('Cache-restore audit [1/1]: Demo.lean (elapsed 0.1s)', flush=True)
(root / 'exited').touch()
raise SystemExit(int(sys.argv[2]))
"""


class ProgressTests(unittest.TestCase):
    def test_both_runners_stream_before_exit_and_preserve_failure_logs(self):
        for runner in ("full", "quick"):
            for exit_code in (0, 7):
                with self.subTest(runner=runner, exit_code=exit_code), \
                     tempfile.TemporaryDirectory() as temp, \
                     patch.object(tempfile, "tempdir", temp):
                    root = Path(temp)
                    test = self

                    class Output(io.StringIO):
                        def write(self, text):
                            if text.startswith("Cache-restore audit: checking"):
                                test.assertFalse((root / "exited").exists())
                                (root / "seen").touch()
                            return super().write(text)

                    out = Output()
                    command = [sys.executable, "-u", "-c", CHILD, str(root), str(exit_code)]
                    if runner == "full":
                        step = full.Step("audit", (shlex.join(command),), progress=True)
                        result = full.run_steps((step,), "unused", root=root, out=out)
                        self.assertEqual(result, int(bool(exit_code)))
                    else:
                        with redirect_stdout(out):
                            result = quick.run_check(root, command, "audit", progress=True)
                        self.assertEqual(result, exit_code)
                    self.assertIn("[1/1]: Demo.lean (elapsed 0.1s)", out.getvalue())
                    logs = list(root.rglob("*.log"))
                    if exit_code:
                        self.assertEqual(len(logs), 1)
                        self.assertIn("retained diagnostic", logs[0].read_text())
                        self.assertIn("Cache-restore audit", logs[0].read_text())
                        self.assertIn("FAIL  audit", out.getvalue())
                        self.assertIn("Full log", out.getvalue())
                    else:
                        self.assertEqual(logs, [])
                        self.assertNotIn("retained diagnostic", out.getvalue())
                        self.assertIn("ok    audit", out.getvalue())

    def test_interruption_reaps_child_and_propagates(self):
        child = MagicMock()
        child.__enter__.return_value = child
        child.stdout.__iter__.side_effect = KeyboardInterrupt
        with patch.object(progress.subprocess, "Popen", return_value=child), \
             self.assertRaises(KeyboardInterrupt):
            progress.run_logged(["unused"], log=io.BytesIO(), progress=io.StringIO())
        child.kill.assert_called_once()
        child.wait.assert_called_once()

    def test_full_audit_requests_progress_even_when_ci_is_set(self):
        step, = (s for s in full.LOCAL_STEPS
                 if any("check_cache_restores.py" in cmd for cmd in s.commands))
        self.assertTrue(step.progress)
        self.assertIn("--progress", step.commands[0])

    def test_timeout_and_check_kwargs_with_and_without_progress(self):
        cmd_ok = [
            sys.executable, "-u", "-c",
            "import os; print('Cache-restore audit: ' + os.environ['MARKER']); print('detail')",
        ]
        cmd_fail = [sys.executable, "-u", "-c", "print('boom'); raise SystemExit(7)"]
        env = {**os.environ, "MARKER": "hello"}

        for use_progress in (False, True):
            with self.subTest(use_progress=use_progress), tempfile.TemporaryFile() as log, \
                 tempfile.TemporaryFile() as fail_log:
                out = io.StringIO() if use_progress else None
                res = progress.run_logged(cmd_ok, log=log, progress=out, timeout=5, check=True, env=env)
                self.assertEqual(res.returncode, 0)
                log.seek(0)
                log_bytes = log.read()
                self.assertIn(b"Cache-restore audit: hello", log_bytes)
                self.assertIn(b"detail", log_bytes)
                if use_progress:
                    self.assertIn("Cache-restore audit: hello", out.getvalue())
                    self.assertNotIn("detail", out.getvalue())

                fail_out = io.StringIO() if use_progress else None
                with self.assertRaises(subprocess.CalledProcessError) as ctx:
                    progress.run_logged(cmd_fail, log=fail_log, progress=fail_out, timeout=5, check=True)
                self.assertEqual(ctx.exception.returncode, 7)
                fail_log.seek(0)
                self.assertIn(b"boom", fail_log.read())

        # check=True failure on an already-exited child must not call child.kill().
        child = MagicMock()
        child.__enter__.return_value = child
        child.stdout = iter([b"line\n"])
        child.wait.return_value = 3
        with patch.object(progress.subprocess, "Popen", return_value=child), \
             self.assertRaises(subprocess.CalledProcessError) as ctx:
            progress.run_logged(["unused"], log=io.BytesIO(), progress=io.StringIO(), check=True)
        self.assertEqual(ctx.exception.returncode, 3)
        child.kill.assert_not_called()

    def test_timeout_expires_on_silent_hang_partial_output_and_post_eof_wait(self):
        # 1. Silent hang
        t0 = time.monotonic()
        with self.assertRaises(subprocess.TimeoutExpired) as ctx:
            progress.run_logged(
                [sys.executable, "-u", "-c", "import time; time.sleep(10)"],
                log=io.BytesIO(),
                progress=io.StringIO(),
                timeout=0.15,
            )
        self.assertEqual(ctx.exception.timeout, 0.15)
        self.assertLess(time.monotonic() - t0, 3.0)

        # 2. Partial line without newline emitted before hang is still flushed to log.
        log = io.BytesIO()
        out = io.StringIO()
        with self.assertRaises(subprocess.TimeoutExpired) as ctx:
            progress.run_logged(
                [sys.executable, "-u", "-c",
                 "import sys, time; sys.stdout.write('Cache-restore audit: partial'); sys.stdout.flush(); time.sleep(10)"],
                log=log,
                progress=out,
                timeout=0.25,
            )
        self.assertEqual(ctx.exception.timeout, 0.25)
        self.assertIn(b"Cache-restore audit: partial", log.getvalue())
        self.assertIn("Cache-restore audit: partial", out.getvalue())

        # 3. Close both ends used for output so the parent sees EOF before the child exits.
        log = io.BytesIO()
        out = io.StringIO()
        t0 = time.monotonic()
        with self.assertRaises(subprocess.TimeoutExpired) as ctx:
            progress.run_logged(
                [sys.executable, "-u", "-c",
                 "import os, time; print('Cache-restore audit: done', flush=True); "
                 "os.close(1); os.close(2); time.sleep(10)"],
                log=log,
                progress=out,
                timeout=0.2,
            )
        self.assertEqual(ctx.exception.timeout, 0.2)
        self.assertLess(time.monotonic() - t0, 3.0)
        self.assertIn("Cache-restore audit: done", out.getvalue())

    def test_timeout_non_selectable_fallback_reaps_child(self):
        child = MagicMock()
        child.__enter__.return_value = child
        child.stdout = iter([b"line\n"])
        child.wait.side_effect = [subprocess.TimeoutExpired(["unused"], 0.05), 0]
        with patch.object(progress.subprocess, "Popen", return_value=child), \
             self.assertRaises(subprocess.TimeoutExpired) as ctx:
            progress.run_logged(["unused"], log=io.BytesIO(), progress=io.StringIO(), timeout=0.2)
        self.assertEqual(ctx.exception.timeout, 0.2)
        child.kill.assert_called_once()
        self.assertEqual(child.wait.call_count, 2)

    def test_timeout_regular_file_stdout_falls_back_cleanly_without_eperm_or_kill(self):
        with tempfile.TemporaryFile() as backing:
            backing.write(b"retained\nCache-restore audit: from-file\n")
            backing.seek(0)
            child = MagicMock()
            child.__enter__.return_value = child
            child.stdout = backing
            child.wait.return_value = 0
            log = io.BytesIO()
            out = io.StringIO()
            with (
                patch.object(progress.subprocess, "Popen", return_value=child),
                patch.object(progress.selectors, "DefaultSelector",
                             side_effect=AssertionError("regular files must bypass the selector")),
            ):
                res = progress.run_logged(["unused"], log=log, progress=out, timeout=1.0)
        self.assertEqual(res.returncode, 0)
        self.assertIn(b"retained\n", log.getvalue())
        self.assertIn(b"Cache-restore audit: from-file\n", log.getvalue())
        self.assertEqual(out.getvalue(), "Cache-restore audit: from-file\n")
        child.kill.assert_not_called()


if __name__ == "__main__":
    unittest.main()
