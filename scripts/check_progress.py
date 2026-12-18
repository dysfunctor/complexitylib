"""Keep check logs while showing cache-audit progress before the command finishes."""

from __future__ import annotations

import io
import os
import selectors
import stat
import subprocess
import sys
import threading
import time
from typing import BinaryIO, TextIO


PROGRESS_PREFIXES = (b"Cache-restore audit", b"Files with restored or missing traces",
                     b"Re-elaborating ")


def _emit_line(line: bytes, log: BinaryIO, progress: TextIO) -> None:
    log.write(line)
    log.flush()
    if line.startswith(PROGRESS_PREFIXES):
        progress.write(line.decode(errors="replace"))
        progress.flush()


def _selectable_fd(stream) -> int | None:
    if sys.platform == "win32":
        return None
    try:
        fd = stream.fileno()
        if not isinstance(fd, int) or fd < 0:
            return None
        # kqueue accepts regular files but may never report a final read at EOF.
        if stat.S_ISREG(os.fstat(fd).st_mode):
            return None
    except (AttributeError, OSError, ValueError, io.UnsupportedOperation):
        return None
    return fd


def _stream_with_deadline(child, command, *, log: BinaryIO, progress: TextIO,
                          timeout: float) -> int:
    deadline = time.monotonic() + timeout
    fd = _selectable_fd(child.stdout)
    if fd is not None:
        selector = selectors.DefaultSelector()
        try:
            selector.register(fd, selectors.EVENT_READ)
        except (OSError, ValueError):
            selector.close()
        else:
            try:
                pending = b""
                while True:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0 or not selector.select(remaining):
                        if pending:
                            _emit_line(pending, log, progress)
                        raise subprocess.TimeoutExpired(command, timeout)
                    chunk = os.read(fd, 65536)
                    if not chunk:
                        break
                    pending += chunk
                    if b"\n" in pending:
                        parts = pending.split(b"\n")
                        pending = parts.pop()
                        for part in parts:
                            _emit_line(part + b"\n", log, progress)
                if pending:
                    _emit_line(pending, log, progress)
            finally:
                selector.close()
            try:
                return child.wait(timeout=max(0.0, deadline - time.monotonic()))
            except subprocess.TimeoutExpired:
                raise subprocess.TimeoutExpired(command, timeout) from None

    timed_out = threading.Event()

    def _expire() -> None:
        timed_out.set()
        try:
            child.kill()
        except OSError:
            pass

    timer = threading.Timer(max(0.0, timeout), _expire)
    timer.daemon = True
    timer.start()
    try:
        for line in child.stdout:
            _emit_line(line, log, progress)
        if timed_out.is_set():
            raise subprocess.TimeoutExpired(command, timeout)
        try:
            returncode = child.wait(timeout=max(0.0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            raise subprocess.TimeoutExpired(command, timeout) from None
        if timed_out.is_set():
            raise subprocess.TimeoutExpired(command, timeout)
        return returncode
    finally:
        timer.cancel()


def run_logged(command, *, log: BinaryIO, progress: TextIO | None = None,
               timeout: float | None = None, check: bool = False,
               **kwargs) -> subprocess.CompletedProcess:
    if progress is None:
        return subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                              timeout=timeout, check=check, **kwargs)
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          **kwargs) as child:
        try:
            if timeout is None:
                for line in child.stdout:
                    _emit_line(line, log, progress)
                returncode = child.wait()
            else:
                returncode = _stream_with_deadline(
                    child, command, log=log, progress=progress, timeout=timeout,
                )
        except BaseException:
            # Match subprocess.run's interruption handling: reap the child and propagate the
            # exception rather than reporting a completed check or continuing to the next one.
            child.kill()
            child.wait()
            raise
    result = subprocess.CompletedProcess(command, returncode)
    if check:
        result.check_returncode()
    return result
