"""Scope the combined Lean audit to one or more report modules.

Use the same module names with --order, --driver and --check LOG. Build
the listed imports from source and compile the driver separately. The
independent stage is a prefix of the complete order, so one build can
check both stages without compiling any report module twice. LOG
must contain the driver's Lean output alone. This script never runs Lean.
"""
from argparse import ArgumentParser
from contextlib import redirect_stdout
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import re
from runpy import run_path
import sys


DRIVER = run_path(str(Path(__file__).with_name("check-machine.py")))
declarations = DRIVER["declarations"]


def targets(paths, requests, owners):
    """Resolve every full-audit request exactly once before restricting it."""
    wanted = set(requests)
    found, proofs = {}, set()
    for path in paths:
        code = DRIVER["source"](path)
        for name, theorem in declarations(code):
            if name in wanted:
                if name in found:
                    raise ValueError(f"ambiguous owner for {name}")
                found[name] = path.stem
            if theorem and path.stem in owners:
                proofs.add(name)
    if missing := wanted - found.keys():
        raise ValueError(f"unresolved audit requests {sorted(missing)}")
    names = [n for n in requests if found[n] in owners]
    if not proofs.issubset(names) or {found[n] for n in names} != owners:
        raise ValueError("incomplete named audit coverage")
    return names, len(proofs)


@dataclass
class Scope:
    files: list[Path]
    names: list[str]
    minimum: int
    source: str
    marker: str

    def check(self, output):
        if re.search(r"error:|warning:|sorryAx|PANIC", output):
            raise ValueError("failed Lean log")
        lines = output.splitlines()
        if lines[-1:] != [self.marker] or lines.count(self.marker) != 1:
            raise ValueError("missing, repeated or mismatched clock audit completion")
        counts = re.findall(r" (\d+) theorem entries$", output, re.M)
        if len(counts) != 1 or int(counts[0]) < self.minimum:
            raise ValueError("incomplete theorem inventory")
        return DRIVER["check_audit"](output, self.names, {p.stem for p in self.files})


def stage_roots(paths, graph, stage):
    """Recover a closed prefix of the serial queue, including isolated roots."""
    if stage not in ("independent", "complete"):
        raise ValueError(f"unknown stage {stage}")
    owners, imported = set(), set()
    deferred = set()
    for path in paths:
        name = path.stem
        if name in owners or name in deferred or any(
                dep not in owners and dep not in deferred for dep in graph[name]):
            raise ValueError(f"invalid build order at {name}")
        if stage == "independent" and (name.startswith("HasseEdgeProof")
                                       or not deferred.isdisjoint(graph[name])):
            deferred.add(name)
            continue
        if deferred:
            raise ValueError(f"invalid build order at {name}")
        owners.add(name)
        imported.update(graph[name])
    if not owners or owners | deferred != graph.keys():
        raise ValueError(f"incomplete {stage} plan")
    return sorted(owners - imported)


def audit_tail(text, names, stage):
    """Preserve the typed examples alongside the stage's named requests."""
    if stage is None:
        return "\n".join("#print axioms "+n for n in names)
    tail = text[text.index("\n#print axioms ")+1:].rstrip()
    if stage == "independent":
        before, rest = tail.split("-- Begin exact count checks\n")
        _, after = rest.split("-- End exact count checks\n")
        wanted = set(names)
        tail = "\n".join(line for line in (before+after).splitlines()
                         if not line.startswith("#print axioms ") or line.removeprefix("#print axioms ") in wanted)
    if re.findall(r"^#print axioms (\S+)", tail, re.M) != names:
        raise ValueError("stage and named requests differ")
    return tail


def scope(roots, *, stage=None):
    if stage is not None and roots:
        raise ValueError("choose either a stage or explicit roots")
    if stage is None and (not roots or len(set(roots)) != len(roots)):
        raise ValueError("specify one or more distinct report module names")
    with redirect_stdout(sys.stderr):
        paths, graph, requests = DRIVER["plan"]()
    if stage is not None:
        roots = stage_roots(paths, graph, stage)
    if missing := set(roots) - graph.keys():
        raise ValueError(f"unknown report modules {sorted(missing)}")
    owners = DRIVER["dependency_closure"](graph, roots)
    files = [path for path in paths if path.stem in owners]
    if {p.stem for p in files} != owners or len(files) != len(owners):
        raise ValueError("incomplete or repeated module list")
    names, minimum = targets(paths, requests, owners)
    if not names or not minimum:
        raise ValueError("no public proofs in scope")
    text = DRIVER["AUDIT"].read_text()
    head, _, body = DRIVER["audit_sections"](text)
    # The full driver's fixed lower bound is too large for small imports.
    # Here the bound counts public source theorems in precisely these files.
    guard = "theorems ≥ 1626"
    if body.count(guard) != 1:
        raise ValueError("unexpected full audit guard")
    body = body.replace(guard, f"theorems ≥ {minimum}")
    modules = ",\n    ".join("`"+name for name in sorted(owners))
    source = "\n".join([*(f"import {name}" for name in roots), head+modules+body,
                        audit_tail(text, names, stage)])+"\n"
    digest = sha256(source.encode())
    for path in files:
        digest.update(path.stem.encode()+b"\0"+sha256(path.read_bytes()).digest())
    marker = "Clock audit complete "+digest.hexdigest()
    return Scope(files, names, minimum, source+f'#eval IO.println "{marker}"\n', marker)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--stage", choices=("independent", "complete"),
                        help="audit before the long bit counts or include the whole queue")
    parser.add_argument("roots", nargs="*", metavar="MODULE", help="e.g. HasseEdgeSlices")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--order", action="store_true", help="list sources in build order")
    action.add_argument("--driver", action="store_true", help="emit the Lean audit")
    action.add_argument("--check", type=Path, metavar="LOG", help="check the Lean audit output")
    args = parser.parse_args()
    try:
        audit = scope(args.roots, stage=args.stage)
        if args.order:
            print(*audit.files, sep="\n")
        elif args.driver:
            sys.stdout.write(audit.source)
        else:
            audit.check(args.check.read_text())
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
