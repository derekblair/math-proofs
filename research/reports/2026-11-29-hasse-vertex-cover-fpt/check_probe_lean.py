"""Emit and check a scoped Lean driver for division receipts.

The predictions are grouped calculations. The only fresh native evidence
is the separate ordered log supplied to check_probe_checkpoint.py.
"""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from pathlib import Path
from runpy import run_path
import sys

from check_probe_slices import W, address, cuts

DRIVER = run_path(str(Path(__file__).with_name("check-machine.py")))
ROOTS = ["HasseDispatchHalt", "HasseStepIndex", "HasseDispatchLater", "HasseProbePrefix"]
DIV = DRIVER["SWEEP"] + ".Segment.Witness.DivisionGaps."
ISSUED = "HasseCounting.Stack.Replay.Batch.Issued."
PREDICT = f"""
open {DIV}Dispatch in
#eval show IO Unit from do
  for k in [0:49] do
    IO.println ("Sample " ++ String.intercalate " " ((clocks k).map toString))
open {DIV}Probes in
#eval show IO Unit from do
  for p in [0:196] do
    let s := fileScan p
    for j in [0:s.parts] do
      IO.println ("ProbeReturn " ++ String.intercalate " " ((s.record p j).map toString))
"""


def scope():
    with redirect_stdout(sys.stderr):
        order, graph, names = DRIVER["plan"]()
    owners = DRIVER["dependency_closure"](graph, ROOTS)
    files = [f for f in order if f.stem in owners]
    requests = [n for n in names if n.startswith(DIV+"Transfer.")]
    requests += [n for n in names if n.startswith(DIV+"Dispatch.")]
    requests += ["HasseCounting.Stack.Trace.mount", "HasseCounting.Stack.Routines.div_trace"]
    requests += ["HasseCounting.Stack.Replay.follow", "HasseCounting.Stack.Replay.Batch.walk_ok"]
    requests += ["HasseCounting.Stack.Replay.walk_steps", "HasseCounting.Stack.Replay.Linked.unique"]
    requests += ["HasseCounting.Stack.Replay."+name for name in
                 ["scan_step", "scan_injective", "scan_finished", "metered_steps", "walk_pause"]]
    requests += ["HasseCounting.Stack.Lagrange."+name for name in
                 ["denominator_step", "denominator_sign", "positiveTicks_exact"]]
    requests += ["HasseCounting.Stack.seek_exact", "HasseCounting.Stack.bumpFlow_exact"]
    requests += [DIV+"Probes."+n for n in
                 ["address", "prediction", "sample_file", "file_valid", "file_receipt",
                  "resume_totals"]]
    requests += [ISSUED+n for n in ["Spaced.separate", "gap_iff", "touches_iff", "avoids_iff",
                                    "bracketed_iff", "furthest_le", "frontier_iff"]]
    assert requests and set(requests) <= set(names)
    return files, owners, requests


def driver(owners, requests):
    head, _, body = DRIVER["audit_sections"](DRIVER["AUDIT"].read_text())
    modules = ",\n    ".join("`"+n for n in sorted(owners))
    return "\n".join([*(f"import {n}" for n in ROOTS), head+modules+body,
                      *("#print axioms "+n for n in requests), PREDICT])


def predictions():
    for p in range(196):
        parts = 56 if p % 4 else 32
        left, stop, _, _, phase = address(p)
        points = iter(cuts(p, parts))
        assert next(points)[0] == left
        for j, (right, fields) in enumerate(points):
            data = (p, j, left, right, right-left, phase, 793, *fields)
            yield "ProbeReturn " + " ".join(map(str, data))
            left = right
        assert left == stop


def sample_clocks():
    """Derive the four call boundaries from the dispatch polynomial."""
    for k in range(49):
        start = address(4*k)[2]
        end = start + W*(4*W+5)+1
        yield f"Sample {k} {start-7*(W+1)} {start} {end} {end+4*(W+1)}"


def check(output, owners, requests):
    if "error:" in output or "sorryAx" in output:
        raise ValueError("failed Lean log")
    DRIVER["check_audit"](output, requests, owners)
    clocks = [line for line in output.splitlines() if line.startswith("Sample ")]
    if clocks != list(sample_clocks()):
        raise ValueError("mismatched sample clocks")
    print("Matched all four boundaries at 49 sample calls.")
    actual = (line for line in output.splitlines() if line.startswith("ProbeReturn "))
    total = 0
    for total, (want, got) in enumerate(zip(predictions(), actual, strict=True), 1):
        if want != got:
            raise ValueError(f"prediction {total}: {want} != {got}")
    assert total == 49*32+147*56
    print("Matched", total, "predicted division records at 196 probes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = ArgumentParser()
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--order", action="store_true")
    action.add_argument("--driver", action="store_true")
    action.add_argument("--check", type=Path, help="log of the fresh driver run")
    args = parser.parse_args()
    files, owners, requests = scope()
    if args.order:
        print(*files, sep="\n")
    elif args.driver:
        print(driver(owners, requests))
    else:
        check(args.check.read_text(), owners, requests)
