"""Check the standalone PR 187 source set. Only --build invokes Lean.

Run from a checkout with the pinned Lean dependencies already present.
Supply a new directory on a build host for the fresh objects and replay.
"""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess


REPORT = Path(__file__).resolve().parent
TREES = (REPORT, REPORT.parent / "hasse-vertex-integrity-gkz")
LEAN = REPORT.parents[2] / "lean"
AUDIT = LEAN / "HasseCoverAudit.lean"
CHECKS = LEAN / "HasseCoverChecks.lean"
TARGETS = {"pairedFlow_runs", "pairedFinish_runs", "countingFPT", "countingTime", "finiteCountingFPT"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|implemented_by)\b")


def source(path):
    """Ignore nested Lean comments and string literals in these report files."""
    text = path.read_text(encoding="utf-8")
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    block = re.compile(r'/-|-/')
    parts, depth, pos = [], 0, 0
    while match := (block if depth else tokens).search(text, pos):
        if not depth:
            parts.append(text[pos:match.start()])
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/":
            depth -= 1
            if depth < 0:
                raise ValueError(f"unmatched comment end in {path}")
        pos = match.end()
    if depth:
        raise ValueError(f"unclosed comment in {path}")
    parts.append(text[pos:])
    code = " ".join(parts)
    if match := FORBIDDEN.search(code):
        raise ValueError(f"unexpected {match[0]} in {path}")
    return code


def imports(code):
    return [name for name in re.findall(r"^import\s+(\S+)", code, re.M)
            if name.split(".")[0] != "Mathlib"]


def plan():
    paths = {}
    for tree in TREES:
        for file in sorted(tree.glob("*.lean")):
            if file.stem in paths:
                raise ValueError(f"duplicate module {file.stem}")
            paths[file.stem] = file
    graph = {name: imports(source(path)) for name, path in paths.items()}
    audit = source(AUDIT)
    checks = source(CHECKS)
    roots = imports(audit)
    todo, seen = roots.copy(), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    owners = re.findall(r"`(\w+)", audit.split("let names : List Name := [", 1)[1].split("]", 1)[0])
    if len(owners) != len(set(owners)) or set(owners) != seen or seen != paths.keys():
        raise ValueError(f"audit mismatch, owners {set(owners) ^ seen}, files {paths.keys() ^ seen}")
    if missing := set(imports(checks)) - seen:
        raise ValueError(f"unaudited check imports {missing}")
    requests = re.findall(r"^#print axioms (\S+)", audit, re.M)
    if len(requests) != len(set(requests)):
        raise ValueError("duplicate axiom request")
    for key in sorted(TARGETS):
        if f"HasseCounting.Stack.SampleSweep.{key}" not in requests:
            raise ValueError(f"missing axiom request for {key}")
    order = list(TopologicalSorter(graph).static_order())
    print(f"Static checks passed for {len(order)} report modules and both drivers. "
          f"{len(requests)} distinct axiom requests.", flush=True)
    return [paths[name] for name in order]


def build(order, work):
    """Preserve the new outputs for inspection. Never reuse a report object."""
    work.mkdir()
    env = os.environ.copy()
    deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True)
    env["LEAN_PATH"] = str(work) + os.pathsep + deps.strip()
    flags = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]

    def run(*args):
        print(*args, flush=True)
        subprocess.run(args, env=env, cwd=LEAN, check=True)

    if (LEAN.parent / ".git").exists():
        run("git", "rev-parse", "HEAD")
        run("git", "status", "--short", "--", *TREES, AUDIT, CHECKS)
    run("lean", "--version")
    for file in order:
        run(*flags, f"--root={file.parent}", "-o", work / (file.stem + ".olean"), file)
    run(*flags, AUDIT)
    run(*flags, CHECKS)
    env["LEAN_NUM_THREADS"] = "1"
    run("leanchecker", "-v", *(file.stem for file in order))
    print("Fresh compilation, audit, executable checks and kernel replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", action="store_true", help="print dependency order")
    parser.add_argument("--build", type=Path, metavar="NEW_DIR", help="build and replay on a Lean host")
    args = parser.parse_args()
    modules = plan()
    if args.order:
        print(*(file.stem for file in modules), flush=True)
    if args.build:
        build(modules, args.build.resolve())
    else:
        print("Static checks only. No Lean verification performed.")
