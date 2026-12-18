"""Check the comparisons against pinned Lean sources without changing Frontier's dependencies."""

import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = "3344da59991ed94f9ba711217b29c1d760badfa6"
DIGEST = "bb045ef0db8b5692709a43b2d5dc2c8f9809db3ae6197b38586a3c5c2e78cabb"
ENTRIES = (
    "OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard",
    "OAI.LinearAlgebra.MatrixExponent.Rounds.Installation",
)


def fetch():
    """Read only Lean source text, never extract paths or links from the archive."""
    sources = {}
    url = f"https://codeload.github.com/openai/math/tar.gz/{REV}"
    with urllib.request.urlopen(url, timeout=120) as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
        for item in tar:
            path = item.name.removeprefix(f"math-{REV}/lean/")
            if path.startswith("OAI/LinearAlgebra/") and path.endswith(".lean") and item.isfile():
                sources[path] = tar.extractfile(item).read()
            if item.name.startswith(f"math-{REV}/preprints/"):
                break
    return sources.__getitem__


def prepare(read, dst):
    """Collect the import closure and verify all original bytes before patching."""
    sources = {}
    todo = list(ENTRIES)
    while todo:
        path = todo.pop().replace(".", "/") + ".lean"
        if path in sources:
            continue
        data = sources[path] = read(path)
        todo.extend(re.findall(r"^import (OAI\.[\w.]+)", data.decode(), re.M))
    digest = hashlib.sha256()
    for name, data in sorted(sources.items()):
        digest.update(name.encode() + b"\0" + hashlib.sha256(data).digest())
    if digest.hexdigest() != DIGEST:
        raise SystemExit(f"Unexpected OpenAI sources. Check the revision ({REV}).")
    for name, data in sources.items():
        out = dst / name
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    subprocess.run(["git", "apply", "--directory", str(dst.relative_to(ROOT)),
                    str(HERE / "toolchain.patch")], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="local openai/math checkout at the pinned revision")
    parser.add_argument("--distinctness", action="store_true", help="only build the Boolean result")
    args = parser.parse_args()
    read = (lambda name: (args.source / "lean" / name).read_bytes()) if args.source else fetch()
    (ROOT / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as staging:
        dst = Path(staging)
        prepare(read, dst)
        # Lake resolves srcDir relative to the configuration file. Keep the package root
        # and manifest unchanged, extending only a temporary copy for this invocation.
        with tempfile.NamedTemporaryFile(mode="w", suffix=".toml", dir=ROOT) as config:
            config.write((ROOT / "lakefile.toml").read_text())
            config.write(f'''
[[lean_lib]]
name = "OAI"
srcDir = "{dst.relative_to(ROOT).as_posix()}"
allowNonModules = true
leanOptions = {{weak.linter.mathlibStandardSet = false}}

[[lean_lib]]
name = "MatrixExponent"
srcDir = "comparisons"
allowNonModules = true
leanOptions = {{warningAsError = true}}
''')
            config.flush()
            target = "MatrixExponent.Distinctness" if args.distinctness else "MatrixExponent.Check"
            subprocess.run(["lake", "-f", config.name, "build", target], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
