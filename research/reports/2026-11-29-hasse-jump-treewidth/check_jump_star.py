"""Check the joint import plan offline. The default mode never invokes Lean.

After fresh builds of both inputs, use the coordinator's Lean 4.35.0 environment
from #196 lean/ with lake env python3 -B .../check_jump_star.py --run ROOT194 TMP.
ROOT194 is the pinned worktree root. TMP is an existing private scratch directory.
The run mode uses the bakkie memory setting of 49152 MiB.
Keep the input build logs separately. File presence alone cannot prove freshness.
"""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

REPORT = Path(__file__).resolve().parent
ROOT = REPORT.parents[2]
PIN = "69bc78a14908875dd53dc451f8cad5d2f47aa4e8"
AUDIT = "JumpStarAudit"
LIB = Path("lean/.lake/build/lib/lean")
STAR = "MathProofs.HasseStarForest."


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo, text=True)


def plan():
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json"):
        if (ROOT / "lean" / name).read_text() != git(ROOT, "show", f"{PIN}:lean/{name}"):
            raise SystemExit(f"Companion mismatch in {name}")

    # These sources use one plain import per line. Match the actual audit's
    # list and reject omissions, duplicates and reverse dependencies.
    audit = (REPORT / f"{AUDIT}.lean").read_text()
    guard = audit.split("let joint := [", 1)[1].split("]", 1)[0]
    order = re.findall(r"`(JumpStar\w+)", guard) + [AUDIT]
    if sorted(order) != sorted(p.stem for p in REPORT.glob("JumpStar*.lean")):
        raise SystemExit("Joint guard differs from the set of proof files")
    active, seen = set(), set()

    def visit(mod):
        if mod in seen:
            return
        if mod in active:
            raise SystemExit(f"Import cycle at {mod}")
        active.add(mod)
        path = "lean/" + mod.replace(".", "/") + ".lean"
        if mod.startswith(STAR):
            code = git(ROOT, "show", f"{PIN}:{path}")
        elif mod.startswith("MathProofs."):
            code = (ROOT / path).read_text()
            if mod.startswith("MathProofs.HasseTreedepth.") and code != git(ROOT, "show", f"{PIN}:{path}"):
                raise SystemExit(f"Shared source differs from the companion: {mod}")
        else:
            code = (REPORT / f"{mod}.lean").read_text()
        for dep in re.findall(r"^import ((?:MathProofs\.|JumpStar)[.\w]+)", code, re.M):
            if dep.startswith("JumpStar") and order.index(dep) >= order.index(mod):
                raise SystemExit(f"Build {dep} before {mod}")
            visit(dep)
        active.remove(mod)
        seen.add(mod)

    visit(AUDIT)
    seen.remove(AUDIT)
    if {m for m in seen if m.startswith("JumpStar")} != set(order[:-1]):
        raise SystemExit("Unreachable joint proof")
    star = sum(m.startswith(STAR) for m in seen)
    local = len(seen) - star - len(order) + 1
    if f"current != {local} || companion != {star}" not in audit:
        raise SystemExit("Audit module counts disagree with the source graph")
    print(f"Static plan only. Local {local}, companion {star}, joint {len(order)-1}.")
    print("Matching shared sources:", sum(m.startswith("MathProofs.HasseTreedepth.") for m in seen))
    print(" ".join(order))
    return order, seen


def overlay(scratch, current, companion, modules):
    # Lean 4.35.0 SearchPath.findWithExt chooses the first MathProofs/
    # directory, even for a missing submodule. Merge the three families
    # in one fresh root. Never link the companion's HasseTreedepth.
    package = scratch / "MathProofs"
    package.mkdir()
    for family in ("HasseJump", "HasseTreedepth", "HasseStarForest"):
        source = companion if family == "HasseStarForest" else current
        (package / family).symlink_to(source / "MathProofs" / family, target_is_directory=True)
    for mod in modules:
        if mod.startswith("MathProofs.") and not (scratch / (mod.replace(".", "/") + ".olean")).is_file():
            raise SystemExit(f"Missing joint input object for {mod}")


def audit_log(log, modules):
    checked = re.findall(r"\bchecked ((?:MathProofs\.|JumpStar)\S*) (\d+)\b", log)
    if sorted(name for name, _ in checked) != sorted(modules):
        raise SystemExit("Joint sweep names differ from source graph")
    # A truncated output can include the last module but omit the final
    # guard. Reconstruct the closing counters from the plan and the rows.
    companion = sum(m.startswith(STAR) for m in modules)
    joint = sum(m.startswith("JumpStar") for m in modules)
    local = len(modules) - companion - joint
    declarations = sum(int(n) for _, n in checked)
    totals = re.findall(r"\blocal=(\d+) companion=(\d+) joint=(\d+) declarations=(\d+)\b", log)
    expected_totals = (local, companion, joint, declarations)
    if not declarations or [tuple(map(int, row)) for row in totals] != [expected_totals]:
        raise SystemExit(f"Expected one joint sweep summary {expected_totals}, got {totals}")
    source = (REPORT / f"{AUDIT}.lean").read_text()
    expected = re.findall(r"^#print axioms (\S+)", source, re.M)
    # Lean 4.35.0 Print.printAxiomsOf has two output forms. Long names
    # and lists can force a line break after the colon or a comma.
    reports = re.findall(
        r"'(\S+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        log,
    )
    if not expected or sorted(name for name, _ in reports) != sorted(expected):
        raise SystemExit("Missing or unexpected explicit axiom reports")
    for name, dependencies in reports:
        axioms = {a.strip() for a in dependencies.split(",")} if dependencies else set()
        extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise SystemExit(f"Unexpected axiom report for {name}: {sorted(extra)}")
    print(f"Matched {len(checked)} modules, {declarations} declarations "
          f"and {len(reports)} explicit axiom reports.")


def run(order, modules, companion, tmp):
    if git(companion, "rev-parse", "HEAD").strip() != PIN:
        raise SystemExit(f"Expected #194 at {PIN}")
    for repo in (ROOT, companion):
        if git(repo, "status", "--porcelain", "--", "lean", REPORT.relative_to(ROOT)):
            raise SystemExit(f"Dirty sources in {repo}")
    paths = [Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    if (ROOT / LIB).resolve() not in paths or not os.environ.get("LEAN_SYSROOT"):
        raise SystemExit("Run inside the #196 Lake environment")
    tools = Path(os.environ["LEAN_SYSROOT"]) / "bin"
    scratch = Path(tempfile.mkdtemp(dir=tmp, prefix="jump-star-"))
    print(f"Joint artifacts in {scratch}", flush=True)
    overlay(scratch, ROOT / LIB, companion / LIB, modules)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [scratch, *paths])))
    heads = f"#196 {git(ROOT, 'rev-parse', 'HEAD').strip()}\n#194 {PIN}\n"
    (scratch / "inputs.txt").write_text(heads + env["LEAN_PATH"] + "\n" + " ".join(order) + "\n")

    def invoke(label, *cmd):
        print(*cmd, flush=True)
        log = scratch / (label + ".log")
        with log.open("x") as out:
            subprocess.run(cmd, cwd=REPORT, env=env, stdout=out, stderr=subprocess.STDOUT, check=True)

    for mod in order:
        invoke(mod, tools / "lean", "-M49152", "--trust=0", "-DwarningAsError=true",
               "-o", scratch / f"{mod}.olean", f"{mod}.lean")
    audit_log((scratch / f"{AUDIT}.log").read_text(), modules)
    invoke("kernel", tools / "leanchecker", "--fresh", "-v", AUDIT)
    if f"replaying {AUDIT} with --fresh" not in (scratch / "kernel.log").read_text():
        raise SystemExit("Missing fresh kernel replay marker")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", nargs=2, type=Path, metavar=("ROOT194", "TMP"))
    args = parser.parse_args()
    order, modules = plan()
    if args.run:
        run(order, modules, *(p.resolve(strict=True) for p in args.run))
