"""Check the standalone PR 187 source set. Only --build invokes Lean.

Run from a checkout with the pinned Lean dependencies already present.
Supply a new directory on a build host for the fresh objects and replay.
"""
import argparse
from collections import Counter
from graphlib import TopologicalSorter
import json
from runpy import run_path
import os
from pathlib import Path
import re
import subprocess


REPORT = Path(__file__).resolve().parent
TREES = (REPORT, REPORT.parent / "hasse-vertex-integrity-gkz")
LEAN = REPORT.parents[2] / "lean"
AUDIT = LEAN / "HasseCoverAudit.lean"
CHECKS = LEAN / "HasseCoverChecks.lean"
SWEEP = "HasseCounting.Stack.SampleSweep"
TARGETS = {"pairedFlow_runs", "pairedFinish_runs", "pairedSample_runs", "pairedSweep_runs",
           "pairedInterpolation_runs", "countingFPT", "countingTime_four", "countingTime",
           "countingTime_labels", "finiteCountingFPT", "pairedMachine", "pairedBody_eq",
           "pairedBody_runs", "pairedTrace", "pairedCost_eq", "pairedCost_labels",
           "pairedFactor_prim", "pairedTrace_bounds", "pairedMachine_raw", "pairedCountingTime",
           "adaptiveMachine", "adaptiveCode", "adaptiveTrace", "adaptiveFactor_prim",
           "adaptiveCountingTime", "adaptiveCountingFPT", "adaptiveMachine_empty",
           "fullCore_coefficient", "fullCore_count", "ifFull_runs", "adaptiveBudget_full",
           "fullFactor_prim", "fullBudget_bits", "adaptiveMachine_full", "adaptiveReplay_full",
           "directValue_eq", "directKernel", "directSweep", "directInterpolation",
           "lag_budget_range", "pairedReplayBound", "adaptiveReplayBound",
           "Segment.check_trace", "Segment.both_traces", "Segment.both_cutoffs", "Segment.both_machines",
           "pairedReplay", "adaptiveReplay_empty", "adaptiveReplay_bits", "adaptiveReplay_outputs"}
COST_PROOFS = {"HasseVertexCoverFPT.labels_odd_le", "HasseVertexCoverFPT.BooleanTime.mono",
               "HasseVertexCoverFPT.labels_eight_raw", "HasseVertexCoverFPT.labels_eight_input",
               "HasseCounting.Stack.Flow.wrap_word", "HasseCounting.Stack.Trace.outputs",
               "HasseCounting.Stack.Ctrl.ordFactor_primitive",
               "HasseCounting.Stack.Grid.times_loop_exact", "HasseCounting.Stack.Layout.dbl_exact",
               "HasseCounting.Stack.Lagrange.lagrangeFlow_exact", "HasseCounting.Stack.Lagrange.lagrangeTicks_le",
               "HasseCounting.Stack.Lagrange.lagrangeTicks_lower", "HasseCounting.Stack.Points.pointsOf_clock",
               "HasseCounting.Stack.Trace.of_steps", "HasseCounting.Stack.Replay.machine_iff",
               "HasseCounting.Stack.Lagrange.lagrangeCost_mixed",
               "HasseCounting.Stack.Points.gridOfCost_labels",
               "HasseCounting.Stack.Site.atTest_eq", "HasseCounting.ConvolutionReplay.words_cast",
               "HasseCounting.ConvolutionReplay.sparseValue_eq", "HasseCounting.ConvolutionReplay.sparseValue_num",
               "HasseCounting.ConvolutionReplay.coeff_exact", "HasseCounting.ConvolutionReplay.sample_point",
               "HasseCounting.ConvolutionReplay.recover_on", "HasseCounting.ConvolutionReplay.recover_subset",
               "HasseCounting.ConvolutionReplay.recover_eq", "HasseCounting.ConvolutionReplay.bits_eq",
               "HasseCounting.Stack.Replay.halt_unique", "HasseCounting.Stack.Replay.cutoff",
               "HasseCounting.Stack.Replay.store_write", "HasseCounting.Stack.Replay.issue_eq",
               "HasseCounting.Stack.Replay.run_trace", "HasseCounting.Stack.Replay.follow",
               "HasseCounting.Stack.Replay.replay_iff", "HasseCounting.Stack.Replay.replay_outputs"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|sorryAx|implemented_by)\b")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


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


def sweep_theorems(code):
    """Public named proofs in the sample modules, which use named namespace ends."""
    stack = []
    for line in code.splitlines():
        if m := re.match(r"^namespace\s+([\w.]+)", line):
            stack.append(m[1])
        elif stack and line.strip() == "end " + stack[-1]:
            stack.pop()
        elif m := re.match(r"^\s*(?:@\[[^]]*\]\s*)?(?:theorem|lemma)\s+([\w.']+)", line):
            name = ".".join([*stack, m[1]])
            if name.startswith(SWEEP + "."):
                yield name


def plan():
    paths = {}
    for tree in TREES:
        for file in sorted(tree.glob("*.lean")):
            if file.stem in paths:
                raise ValueError(f"duplicate module {file.stem}")
            paths[file.stem] = file
    graph, proofs = {}, set()
    for name, path in paths.items():
        code = source(path)
        graph[name] = imports(code)
        proofs.update(sweep_theorems(code))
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
    if missing := (proofs | COST_PROOFS | {f"{SWEEP}.{key}" for key in TARGETS}) - set(requests):
        raise ValueError(f"missing axiom requests for {sorted(missing)}")
    order = list(TopologicalSorter(graph).static_order())
    print(f"Static checks passed for {len(order)} report modules and both drivers. "
          f"{len(requests)} distinct axiom requests including {len(proofs)} public sample proofs.",
          flush=True)
    return [paths[name] for name in order], graph, requests


def check_audit(output, requests, count):
    """Check the combined driver's output alone, excluding per-module print commands."""
    if not re.search(rf"^{count} modules, \d+ stored entries, \d+ declarations, "
                     r"\d+ theorem entries$", output, re.M):
        raise ValueError("missing combined module totals")
    reports = Counter()
    used = set()
    for name, deps in re.findall(
            r"'([\w.']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
            output):
        reports[name] += 1
        used.update(a.strip() for a in deps.split(",") if a.strip())
    if diff := reports - Counter(requests):
        raise ValueError(f"unexpected or repeated axiom reports: {diff}")
    if missing := set(requests) - reports.keys():
        raise ValueError(f"missing axiom reports: {sorted(missing)}")
    union = re.findall(r"^Axiom union \[([^]]*)\]", output, re.M)
    if len(union) != 1:
        raise ValueError("missing or repeated declaration audit")
    all_used = {a.strip() for a in union[0].split(",") if a.strip()}
    if not used <= all_used <= STANDARD:
        raise ValueError(f"inconsistent axiom sets: named {used}, combined {all_used}")
    print(f"Matched {len(reports)} axiom reports and checked the combined axiom union.", flush=True)


def check_replays(output):
    """Require actual clocks for the complete runs before recording build success."""
    rows = re.findall(r"^Full (.+?) returned (\d+) in (\d+) of (\d+) transitions\.$", output, re.M)
    actual = [(case, int(count), int(clock), int(fuel)) for case, count, clock, fuel in rows]
    expected = run_path(str(REPORT / "check_flow.py"))["predictions"]()
    if actual != expected:
        raise ValueError(f"replay log differs from Python model: {actual!r}, expected {expected!r}")
    for message in ("Matched the exact Lagrange clocks for one to three pairs, "
                    "including zero over a negative denominator.",
                    "Rejected nine altered segment witnesses.",
                    "Passed the proper-core prefix comparison at the eleven-transition offset.",
                    "Passed the original 49-point grid and reached the unary square of 66283."):
        if output.count(message) != 1:
            raise ValueError(f"missing or repeated replay check: {message}")

    segments = [line for line in output.splitlines() if line.startswith("Segments ")]
    predictions = list(run_path(str(REPORT / "check_segments.py"))["predictions"]())
    if segments != predictions:
        raise ValueError(f"unexpected controller segments: {segments!r}, expected {predictions!r}")
    print(f"Matched {len(segments)} segment schedules for both controllers.", flush=True)

    conv = re.findall(r"^Convolution (.+?) grid (\d+) width bits (\d+) last (\d+) "
                      r"coefficient (\d+) count (\d+)\.$", output, re.M)
    rows = [(name, *map(int, fields)) for name, *fields in conv]
    target = run_path(str(REPORT / "check_interpolation.py"))["predictions"]()
    if rows != target:
        raise ValueError(f"convolution log differs from Python model: {rows!r}, expected {target!r}")
    short = re.findall(r"^Short proper returned (\d+) in (\d+) of (\d+) transitions\.$", output, re.M)
    if len(short) != 1:
        raise ValueError("missing or repeated shortened proper-core run")
    result, used, limit = map(int, short[0])
    if result != 3 or not 0 < used <= limit == 500_000_000:
        raise ValueError(f"unexpected shortened proper-core run: {short!r}")
    split = re.findall(r"^Short records ready at (\d+), Lagrange (\d+), suffix (\d+)\.$", output, re.M)
    if len(split) != 1:
        raise ValueError("missing or repeated short Lagrange clock")
    prefix, ticks, suffix = map(int, split[0])
    lag = run_path(str(REPORT / "check_lagrange.py"))
    lag["check_source"]()
    if (ticks != lag["positive"](4, 40, 11) or prefix <= 2154 + 11 or suffix != 2656
            or prefix + ticks + suffix != used):
        raise ValueError(f"unexpected short Lagrange clock: {split!r}, total {used}")
    print(f"Matched {len(rows)} convolution rows and the short proper-core split clock.", flush=True)


def compile_reports(order, graph, compile_one):
    """Collect independent failures without importing stale objects for failed dependencies."""
    failed, blocked = set(), set()
    for file in order:
        name = file.stem
        if any(dep in failed or dep in blocked for dep in graph[name]):
            blocked.add(name)
            continue
        try:
            compile_one(file)
        except subprocess.CalledProcessError as error:
            if error.returncode != 1:
                raise
            failed.add(name)
    if failed:
        raise SystemExit(f"Failed modules: {sorted(failed)}\nBlocked modules: {sorted(blocked)}\n"
                         "Combined audit, execution checks and replay skipped.")


def build(order, graph, requests, work):
    """Preserve the new outputs for inspection. Never reuse a report object."""
    work.mkdir()
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (LEAN / "lean-toolchain").read_text().strip()
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    print(f"Pins: {env['ELAN_TOOLCHAIN']}, Mathlib {rev}", flush=True)
    deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=LEAN, env=env, text=True)
    env["LEAN_PATH"] = str(work) + os.pathsep + deps.strip()
    flags = ["lean", "-j2", "--trust=0", "-DwarningAsError=true"]

    def run(*args, capture=False):
        print(*args, flush=True)
        result = subprocess.run(args, env=env, cwd=LEAN, text=True,
                                stdout=subprocess.PIPE if capture else None)
        if capture:
            print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    if (LEAN.parent / ".git").exists():
        run("git", "rev-parse", "HEAD")
        run("git", "status", "--short", "--", *TREES, AUDIT, CHECKS)
    run("lean", "--version")
    def compile_one(file):
        obj = work / (file.stem + ".olean")
        run(*flags, f"--root={file.parent}", "-o", obj, file)
        if not obj.is_file():
            raise FileNotFoundError(obj)

    compile_reports(order, graph, compile_one)
    check_audit(run(*flags, AUDIT, capture=True), requests, len(order))
    check_replays(run(*flags, CHECKS, capture=True))
    env["LEAN_NUM_THREADS"] = "1"
    run("leanchecker", "-v", *(file.stem for file in order))
    print("Fresh compilation, audit, executable checks and kernel replay passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", action="store_true", help="print dependency order")
    parser.add_argument("--build", type=Path, metavar="NEW_DIR", help="build and replay on a Lean host")
    args = parser.parse_args()
    modules, dependencies, requested = plan()
    if args.order:
        print(*(file.stem for file in modules), flush=True)
    if args.build:
        build(modules, dependencies, requested, args.build.resolve())
    else:
        print("Static checks only. No Lean verification performed.")
