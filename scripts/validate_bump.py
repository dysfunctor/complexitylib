#!/usr/bin/env python3
"""Check a pin bump locally on current `main`, and report exactly what was checked.

Usage: python3 scripts/validate_bump.py PR SHA [--tree DIR] [--check COMMAND] [--rounds N]
                                        [--repo OWNER/NAME]

A pin bump invalidates every build cache, so each hosted build of it is cold, and `main` moves
while it builds. This script gives its owner an answer without waiting for one: it merges the
PR's head SHA into the current `main` in a worktree of its own, runs the local form of the
required check there, and reports the commit of `main`, the PR head, the tree and the command.

It changes nothing on GitHub and is no substitute for the merge queue: a bump still lands
through `scripts/queue_pr.py` (policy/build-and-files.md, "Landing a pin bump"). Its result is
evidence for the owner and reviewers, for example that the head still builds after `main` moved,
or which admitted fix it needs first.

It refuses unless PR is open with head SHA. It then reads `main`, and in a detached worktree at
`--tree` (default `.worktrees/validate-bump-PR` in the primary checkout) merges SHA into it and
commits the result locally; the commit is never pushed. Only a tree this script created is
reused: it must be the root of a detached worktree of this repository that carries the script's
marker, and it is then reset, so that a rerun builds incrementally. A new tree may not lie
inside another worktree, apart from the primary checkout. One run at a time may use a tree. The
fetch does not touch the checkout's `FETCH_HEAD`.

The merge is Git's ordinary text merge of exactly those two commits. The custom merge drivers
that `.gitattributes` names are pinned to it, as GitHub ignores them; the merge settings are
those of `scripts/check_restack.py`, whatever the checkout configures; replace refs, grafts and
hooks are off; `core.attributesFile` is not read; and a repository whose `info/attributes` sets
anything is refused. Before and after the check the tree must hold no file that the reported
tree does not account for: an untracked file counts unless a tracked `.gitignore` ignores it
(the checkout's own `info/exclude` and `core.excludesFile` are not honoured), and a Lean source
outside `.lake` counts even then. The tree is still a *local candidate*: GitHub computes
its own merge when the PR is queued, and only the merge group's build validates what lands.

`--check` (default `scripts/check.sh --base {base}`, with `{base}` replaced by that commit of
`main`) runs in the tree. A conflict or a failing check stops the run, and so does a tree that
is no longer exactly the prepared commit afterwards. If `main` moved during the check, it merges
and checks again, up to `--rounds` times, and says so when `main` is still moving at the end. A
result from another `--check` is reported as a diagnosis, not as full validation.

Exit status: 0 when the check passed on the reported tree, 1 when the PR is refused, does not
merge or fails the check, 2 on a `gh` or `git` error.
"""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_restack as cr  # noqa: E402
import queue_pr  # noqa: E402
from queue_pr import GhError  # noqa: E402

# `{base}` is replaced by the commit of `main` that the tree was merged into.
DEFAULT_CHECK = "scripts/check.sh --base {base}"
# A file in a worktree's Git directory that marks the tree as this script's own, so that it never
# resets a tree it did not create.
MARKER = "validate-bump"
IDENTITY = ("-c", "user.name=validate-bump",
            "-c", "user.email=validate-bump@users.noreply.github.com")
# The merge drivers `.gitattributes` names. GitHub ignores custom drivers, so each of these, and
# any other driver the checkout configures, is pinned to Git's own three-way text merge.
ATTRIBUTE_DRIVERS = ("leanagg", "bibkeys", "sourcesmd", "assumptionsmd", "witnessesjson")
TEXT_MERGE = "git merge-file %A %O %B"


class Refused(Exception):
    """A precondition does not hold; the message says which."""


# Every Git command runs without replace refs, grafts or system attributes
# (`check_restack.environment`) and without the checkout's hooks, so that the commits named in
# the report are the ones merged and nothing of the surrounding checkout runs or is rewritten.
NO_HOOKS = ("-c", f"core.hooksPath={os.devnull}")


def run_git(*args: str, cwd: Path) -> subprocess.CompletedProcess:
    return subprocess.run(["git", *NO_HOOKS, *args], cwd=cwd, capture_output=True, text=True,
                          env=cr.environment())


def git(*args: str, cwd: Path) -> str:
    result = run_git(*args, cwd=cwd)
    if result.returncode != 0:
        raise GhError(f"git {' '.join(args)}: {result.stderr.strip() or result.stdout.strip()}")
    return result.stdout.strip()


def gh_json(*args: str) -> object:
    result = subprocess.run(["gh", "api", *args], capture_output=True, text=True)
    if result.returncode != 0:
        raise GhError(result.stderr.strip() or result.stdout.strip())
    try:
        return json.loads(result.stdout)
    except ValueError as error:
        raise GhError("GitHub returned invalid JSON") from error


def main_sha(owner: str, name: str) -> str:
    data = gh_json(f"repos/{owner}/{name}/git/ref/heads/main")
    sha = data.get("object", {}).get("sha") if isinstance(data, dict) else None
    if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha):
        raise GhError("GitHub returned no commit for `main`")
    return sha


def check_head(owner: str, name: str, number: int, sha: str) -> None:
    """Refuse unless pull request `number` is open with head `sha`."""
    data = gh_json(f"repos/{owner}/{name}/pulls/{number}")
    if not isinstance(data, dict) or not isinstance(data.get("head"), dict):
        raise GhError(f"GitHub returned no pull request #{number}")
    if data.get("state") != "open":
        raise Refused(f"the pull request is {data.get('state')}")
    if data["head"].get("sha") != sha:
        raise Refused(f"its head is {data['head'].get('sha')}, not {sha}")


def common_dir(path: Path) -> Path:
    return Path(git("rev-parse", "--path-format=absolute", "--git-common-dir", cwd=path))


@contextlib.contextmanager
def exclusive(root: Path, tree: Path):
    """Hold the lock of `tree` for the block; a second run on the same tree is refused."""
    name = MARKER + "-" + "".join(ch if ch.isalnum() else "-" for ch in str(tree)) + ".lock"
    with open(common_dir(root) / name, "w") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            raise Refused(f"another validate_bump run is using {tree}") from None
        yield


def own_tree(root: Path, tree: Path) -> bool:
    """Whether the existing directory `tree` is the root of a detached worktree of `root`'s
    repository that this script created. A subdirectory of such a worktree is not: Git commands
    run there act on the worktree that contains it. Nor is a marked worktree that someone has
    since put on a branch, whose edits are theirs."""
    result = run_git("rev-parse", "--show-toplevel", "--absolute-git-dir", cwd=tree)
    if result.returncode != 0:
        return False
    top, git_dir = result.stdout.splitlines()[:2]
    return (Path(top).resolve() == tree.resolve()
            and common_dir(tree).resolve() == common_dir(root).resolve()
            and (Path(git_dir) / MARKER).exists()
            and run_git("symbolic-ref", "--quiet", "HEAD", cwd=tree).returncode != 0)


def check_new_tree_place(root: Path, tree: Path) -> None:
    """Refuse a new `tree` inside any worktree other than the primary checkout: a candidate
    nested in another candidate would be reset and built under a lock of its own."""
    ancestor = tree.parent
    while not ancestor.exists():
        ancestor = ancestor.parent
    result = run_git("rev-parse", "--show-toplevel", cwd=ancestor)
    if result.returncode == 0 and Path(result.stdout.strip()).resolve() != root.resolve():
        raise Refused(f"{tree} would lie inside the worktree {result.stdout.strip()}; choose a "
                      "`--tree` outside other worktrees")


def text_merge_config(tree: Path) -> list[str]:
    """`-c` options for an ordinary three-way text merge whatever the checkout configures:
    `check_restack.MERGE_CONFIG` (which fixes `merge.default=text` among others), no external
    attributes file, and Git's text merge in place of every merge driver the checkout could
    run."""
    result = run_git("config", "--name-only", "--get-regexp", r"^merge\..*\.driver$", cwd=tree)
    names = {key[len("merge."):-len(".driver")] for key in result.stdout.split()}
    options = [*cr.MERGE_CONFIG, "-c", f"core.attributesFile={os.devnull}"]
    for name in sorted((names | set(ATTRIBUTE_DRIVERS)) - cr.BUILTIN_DRIVERS):
        options += ["-c", f"merge.{name}.driver={TEXT_MERGE}"]
    if names & cr.BUILTIN_DRIVERS:
        raise Refused("the checkout configures a merge driver named "
                      f"{', '.join(sorted(names & cr.BUILTIN_DRIVERS))}, which replaces a "
                      "built-in one; remove it")
    return options


# Where the build keeps its outputs; a Lean file there is no source.
CACHE_DIRECTORY = ".lake"


def untracked(tree: Path) -> list[str]:
    """Files in `tree` that the reported tree does not account for.

    A file counts unless a tracked `.gitignore` of the tree ignores it: the rules of
    `info/exclude` and `core.excludesFile` belong to the checkout, not to the tree, and are not
    honoured. A Lean source outside the build's cache directory counts even when a tracked rule
    ignores it, since the build could read it."""
    local = ("-c", f"core.excludesFile={os.devnull}")
    plain = git(*local, "ls-files", "--others", "--exclude-per-directory=.gitignore", cwd=tree)
    hidden = git(*local, "ls-files", "--others", "--ignored",
                 "--exclude-per-directory=.gitignore", "--", ":(glob)**/*.lean",
                 f":(exclude){CACHE_DIRECTORY}", cwd=tree)
    return sorted(set(plain.splitlines()) | set(hidden.splitlines()))


def prepare_tree(root: Path, tree: Path, owner: str, name: str, number: int, base: str,
                 sha: str) -> tuple[str, str]:
    """Leave `tree` a detached worktree at a local commit that merges `sha` into `base`.

    Returns that commit and its tree. The commit is never pushed. An existing `tree` is reused
    only when `own_tree` holds. The merge is the ordinary text merge of exactly those two
    commits: see `text_merge_config`, `NO_HOOKS` and `check_restack.check_local_attributes`."""
    try:
        cr.check_local_attributes(root)
    except cr.GitError as error:
        raise Refused(str(error)) from error
    git("fetch", "--quiet", "--no-write-fetch-head",
        f"https://github.com/{owner}/{name}.git", base, f"refs/pull/{number}/head", cwd=root)
    for commit in (base, sha):
        if git("rev-parse", "--verify", "--quiet", f"{commit}^{{commit}}", cwd=root) != commit:
            raise GhError(f"{commit} is not a commit in this repository after the fetch")
    if tree.exists():
        if not own_tree(root, tree):
            raise Refused(f"{tree} exists and is not a detached worktree root that this script "
                          "created; pass another `--tree`")
        git("reset", "--quiet", "--hard", cwd=tree)
        git("checkout", "--quiet", "--detach", base, cwd=tree)
    else:
        check_new_tree_place(root, tree)
        git("worktree", "add", "--quiet", "--detach", str(tree), base, cwd=root)
        (Path(git("rev-parse", "--absolute-git-dir", cwd=tree)) / MARKER).write_text(
            "created by scripts/validate_bump.py\n")
    result = run_git(*IDENTITY, *text_merge_config(tree), "merge", "--no-commit", "--no-ff",
                     "--quiet", sha, cwd=tree)
    if result.returncode != 0:
        conflicts = git("diff", "--name-only", "--diff-filter=U", cwd=tree)
        run_git("merge", "--abort", cwd=tree)
        raise Refused(f"{sha[:12]} does not merge into `main` at {base[:12]} by Git's text "
                      "merge: " + (", ".join(conflicts.split()) or result.stderr.strip()))
    git(*IDENTITY, "commit", "--quiet", "--allow-empty", "--no-verify", "-m",
        f"validate_bump: #{number} at {sha} onto {base}", cwd=tree)
    # A head that `main` already contains merges to `main` itself, with one parent.
    parents = git("rev-list", "--parents", "-n", "1", "HEAD", cwd=tree).split()[1:]
    contained = run_git("merge-base", "--is-ancestor", sha, base, cwd=tree).returncode == 0
    if parents != ([base] if contained else [base, sha]):
        raise GhError("the local merge commit does not have the two named commits as parents")
    if extra := untracked(tree):
        raise Refused(f"{tree} holds files that the reported tree does not account for "
                      "(untracked, or ignored only by a rule of this checkout, or Lean sources "
                      "under an ignored path), which the check could read: "
                      f"{', '.join(extra[:5])}{' ...' if len(extra) > 5 else ''}; remove them")
    return git("rev-parse", "HEAD", cwd=tree), git("rev-parse", "HEAD^{tree}", cwd=tree)


def run_check(command: str, tree: Path) -> bool:
    print(f"Running `{command}` in {tree} (the first run is the cold build) ...", flush=True)
    return subprocess.run(shlex.split(command), cwd=tree).returncode == 0


def validate(owner: str, name: str, number: int, sha: str, *, root: Path, tree: Path,
             check: str, rounds: int) -> int:
    check_head(owner, name, number, sha)
    with exclusive(root, tree):
        for attempt in range(1, rounds + 1):
            base = main_sha(owner, name)
            print(f"Round {attempt}: checking {sha[:12]} merged into `main` at {base[:12]}.")
            prepared, built = prepare_tree(root, tree, owner, name, number, base, sha)
            command = check.replace("{base}", base)
            if not run_check(command, tree):
                raise Refused(f"`{command}` failed on {sha[:12]} merged into `main` at "
                              f"{base[:12]}; the tree is kept at {tree}")
            if (git("rev-parse", "HEAD", cwd=tree) != prepared
                    or git("status", "--porcelain", "--untracked-files=no", cwd=tree)
                    or untracked(tree)):
                raise Refused(f"{tree} is no longer exactly the prepared commit {prepared[:12]} "
                              f"after `{command}` (changed or new unignored files); the result "
                              "describes no known tree")
            check_head(owner, name, number, sha)
            current = main_sha(owner, name)
            if current == base:
                break
            print("`main` moved during the check.")
    kind = "Validated" if check == DEFAULT_CHECK else "Diagnosis only (not the full check)"
    print(f"{kind}: `{command}` passed on a local candidate tree.\n"
          f"  main:    {base}\n"
          f"  PR head: {sha} (#{number})\n"
          f"  tree:    {built}\n"
          "The tree is Git's text merge of the head into that commit of `main`. GitHub computes "
          "its own merge when the PR is queued, and the merge group's build is what validates "
          "the landing.")
    if current != base:
        print(f"`main` has since moved to {current}; this result is for the commit above.")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("pr", type=int, help="the pin-bump pull request")
    parser.add_argument("sha", help="its full head commit")
    parser.add_argument("--tree", type=Path, metavar="DIR",
                        help="worktree to build in (default .worktrees/validate-bump-PR)")
    parser.add_argument("--check", default=DEFAULT_CHECK, metavar="COMMAND",
                        help=f"what to run in the tree (default `{DEFAULT_CHECK}`); another "
                             "command gives a diagnosis, not full validation")
    parser.add_argument("--rounds", type=int, default=2, metavar="N",
                        help="how many times to check again when `main` moves (default 2)")
    parser.add_argument("--repo", default=queue_pr.REPO,
                        help=f"OWNER/NAME (default {queue_pr.REPO})")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[0-9a-f]{40}", args.sha):
        parser.error("SHA must be the full 40-character commit hash")
    if not re.fullmatch(r"[^/\s]+/[^/\s]+", args.repo):
        parser.error("--repo must be OWNER/NAME")
    if args.rounds < 1 or not shlex.split(args.check):
        parser.error("--rounds must be at least 1 and --check a command")
    owner, name = args.repo.split("/", 1)
    try:
        root = common_dir(queue_pr.ROOT).parent
        tree = (args.tree or root / ".worktrees" / f"validate-bump-{args.pr}").resolve()
        return validate(owner, name, args.pr, args.sha, root=root, tree=tree, check=args.check,
                        rounds=args.rounds)
    except Refused as refused:
        print(f"#{args.pr} not validated: {refused}.")
        return 1
    except GhError as error:
        print(f"validate_bump: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
