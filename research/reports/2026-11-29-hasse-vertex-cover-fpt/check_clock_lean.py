"""Scope the combined Lean audit to one or more report modules.

Use the same module names with --order, --driver and --check LOG. Build
the listed imports from source and compile the driver separately. The
independent stage is a prefix of the complete order, so one build can
check both stages without compiling any report module twice. --prefix N
checks just the first N modules before the independent stage, with all
their public requests. It does not include later typed examples. LOG
must contain the driver's Lean output alone. --groups N includes the
first N groups in build order and joins them with the precise missing
intervals in batch order. --stage positive also checks the sum
before the final clock module. With --counts-first the stages are
prerequisites, positive, exact and complete. Each is the smallest
import closure for its target. --defer-batches adds a before-batches
stage before the two long grid checks and a before-tails stage after
the visit checks and their independent consequences. It retains all
subsequent stages. --grid-last inserts the groups and their sum between
before-batches and the first grid check. --sparse takes explicit group
numbers, checks both tables on the sparse rows and prices the selected
groups on the common retained interval and all four actual grids.
It also translates the clock residue tests to the unselected groups.
This script never runs Lean.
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
    subtotal: str = ""

    def check(self, output, previous=None):
        lines = output.splitlines()
        if lines[-1:] != [self.marker] or lines.count(self.marker) != 1:
            raise ValueError("missing, repeated or mismatched clock audit completion")
        counts = re.findall(r" (\d+) theorem entries$", output, re.M)
        if len(counts) != 1 or int(counts[0]) < self.minimum:
            raise ValueError("incomplete theorem inventory")
        return DRIVER["check_audit"](output, self.names, {p.stem for p in self.files},
                                     files=self.files, previous=previous)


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


def check_block(text, block):
    begin, end = (f"-- {side} {block} checks\n" for side in ("Begin", "End"))
    if text.count(begin) != 1 or text.count(end) != 1 or text.index(end) <= text.index(begin):
        raise ValueError(f"invalid {block} check markers")
    before, rest = text.split(begin)
    checks, after = rest.split(end)
    if not checks.strip():
        raise ValueError(f"missing {block} checks")
    return before, checks, after


def audit_tail(text, names, stage):
    """Preserve the typed examples alongside the stage's named requests."""
    if stage is None:
        return "\n".join("#print axioms "+n for n in names)
    if stage == "before-batches":
        _, checks, _ = check_block(text, "pre-grid")
        examples = [line for line in checks.splitlines() if not line.startswith("#print axioms ")]
        return audit_tail(text, names, None)+"\n"+"\n".join(examples)
    if stage == "exact":
        _, checks, _ = check_block(text, "exact count")
        return (audit_tail(text, names, None)+"\nsection\n"
                "open HasseCounting.Stack HasseCounting.Stack.SampleSweep.Segment\n"+checks+"end")
    tail = text[text.index("\n#print axioms ")+1:].rstrip()
    if stage in ("independent", "before-tails"):
        block = "tail" if stage == "before-tails" else "exact count"
        before, _, after = check_block(tail, block)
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
    return render(roots, files, names, minimum, stage)


def render(roots, files, names, minimum, stage, extra="", subtotal=""):
    owners = {p.stem for p in files}
    text = DRIVER["AUDIT"].read_text()
    source = "\n".join([*(f"import {name}" for name in roots), DRIVER["scoped_audit"](owners, minimum),
                        audit_tail(text, names, stage)])+"\n"+extra
    digest = sha256(source.encode())
    for path in files:
        digest.update(path.stem.encode()+b"\0"+sha256(path.read_bytes()).digest())
    marker = "Clock audit complete "+digest.hexdigest()
    return Scope(files, names, minimum, source+f'#eval IO.println "{marker}"\n', marker, subtotal)


def counts_first_scopes():
    """Bring the positive sum, then the exact clocks, ahead of unrelated modules.

    Stable sorting by nested import closures preserves the existing small
    groups first. Check every import again before generating any driver.
    """
    with redirect_stdout(sys.stderr):
        paths, graph, requests = DRIVER["plan"]()
    total = "HasseEdgePositiveTotal"
    groups = {f"HasseEdgeProof{i:02}" for i in range(64)}
    if set(graph[total]) != groups:
        raise ValueError("unexpected positive sum imports")
    positive = DRIVER["dependency_closure"](graph, [total])
    prerequisites = positive - groups - {total}
    exact = DRIVER["dependency_closure"](graph, ["HasseEdgeExact"])
    if not prerequisites or not positive < exact:
        raise ValueError("unexpected exact clock imports")
    ordered = sorted(paths, key=lambda p: (p.stem not in exact, p.stem not in positive,
                                          p.stem not in prerequisites))
    roots = stage_roots(ordered, graph, "complete")

    def within(owners, imports, stage):
        files = ordered[:len(owners)]
        if ({p.stem for p in files} != owners or
                DRIVER["dependency_closure"](graph, imports) != owners):
            raise ValueError("incomplete count audit prefix")
        names, minimum = targets(paths, requests, owners)
        return render(imports, files, names, minimum, stage)

    imported = {dep for name in prerequisites for dep in graph[name]}
    return (within(prerequisites, sorted(prerequisites-imported), None),
            within(exact, ["HasseEdgeExact"], "exact"),
            within(set(graph), roots, "complete"))


def deferred_scopes():
    """Audit the largest closed prefix before each of the two reductions."""
    with redirect_stdout(sys.stderr):
        paths, graph, requests = DRIVER["plan"]()
    visits, tails = "HasseEdgeVisitChecks", "HasseEdgeTailChecks"
    if not {visits, tails} <= graph.keys():
        raise ValueError("missing grid batch checks")
    # Keep the expensive bit counts in their own final phase, even though
    # they now check their own inputs independently of both grid reductions.
    stage_roots(paths, graph, "independent")
    phase = {visits: 1, tails: 2}
    for path in paths:
        name = path.stem
        initial = 3 if name.startswith("HasseEdgeProof") else phase.get(name, 0)
        phase[name] = max(initial, max((phase[d] for d in graph[name]), default=0))
    if phase[visits] != 1:
        raise ValueError("visit checks depend on tail checks")
    ordered = sorted(paths, key=lambda path: phase[path.stem])

    def stage(name):
        roots = stage_roots(ordered, graph, name)
        owners = DRIVER["dependency_closure"](graph, roots)
        files = ordered[:len(owners)]
        if {p.stem for p in files} != owners:
            raise ValueError(f"invalid deferred {name} prefix")
        names, minimum = targets(paths, requests, owners)
        return render(roots, files, names, minimum, name)

    early = stage("independent")
    cuts = [sum(v < i for v in phase.values()) for i in (1, 2)]
    before, after_visits = prefix_stages(early, cuts, stages=["before-batches", "before-tails"])
    return before, after_visits, early, stage("complete")


def grid_last_scopes():
    """Move the 64 independent groups and their join ahead of both grid checks."""
    before, visits, early, full = deferred_scopes()
    counts = full.files[len(early.files):-1]
    if len(counts) != 65 or full.files[-1].stem != "HasseEdgeExact":
        raise ValueError("unexpected certificate suffix")
    files = before.files + counts + early.files[len(before.files):] + full.files[-1:]
    graph = {p.stem: DRIVER["imports"](DRIVER["source"](p)) for p in files}
    roots = stage_roots(files, graph, "complete")
    complete = render(roots, files, full.names, full.minimum, "complete")
    after_visits, = prefix_stages(complete, [len(visits.files)+len(counts)], stages=["before-tails"])
    return before, after_visits, complete


def prefix_stages(early, counts, *, stages=None):
    """Recover the exact roots of each requested initial segment, including isolated files."""
    previous = 0
    if stages is None:
        counts = tuple(counts)
        stages = [None] * len(counts)
    for n, stage in zip(counts, stages, strict=True):
        if type(n) is not int or not previous < n < len(early.files):
            raise ValueError(f"prefix sizes must increase strictly before module {len(early.files)}")
        files = early.files[:n]
        owners, imported = set(), set()
        for path in files:
            deps = DRIVER["imports"](DRIVER["source"](path))
            if path.stem in owners or not owners.issuperset(deps):
                raise ValueError(f"invalid prefix at {path.stem}")
            owners.add(path.stem)
            imported.update(deps)
        names, minimum = targets(early.files, early.names, owners)
        if not minimum:
            raise ValueError("prefix has no public proofs")
        yield render(sorted(owners-imported), files, names, minimum, stage)
        previous = n


def residual_check(selected, bits):
    """Make Lean account for every unselected batch exactly once in the full sum."""
    from check_edge_certificates import combine

    parts, gaps = [], []
    start = 0
    for g in sorted(selected):
        if not start <= 4*g < 256:
            raise ValueError("invalid or repeated group")
        if start < 4*g:
            parts.append(f"h{start}")
            gaps.append((start, 4*g-start))
        parts.append(f"span{g:02}")
        start = 4*g+4
    if start < 256:
        parts.append(f"h{start}")
        gaps.append((start, 256-start))
    join = combine(parts)
    if not gaps:
        return ["set_option maxHeartbeats 2000000 in",
                f"example : totalJobs Job.count = {bits} := by",
                f"  have h := {join}",
                "  norm_num only [Nat.reduceAdd] at h",
                "  exact Span.complete h"]

    variables = [f"x{b}" for b, _ in gaps]
    return [
        "set_option maxHeartbeats 2000000 in",
        f"example : ∃ {' '.join(variables)} : ℕ,",
        *(f"    Span {b} {n} x{b} ∧" for b, n in gaps),
        f"    totalJobs Job.count = {bits} + ({' + '.join(variables)}) := by",
        "  have gap (b n : ℕ) : ∃ p, Span b n p := by unfold Span; exact ⟨_, rfl⟩",
        *(f"  obtain ⟨x{b}, h{b}⟩ := gap {b} {n}" for b, n in gaps),
        "  refine ⟨"+", ".join(variables+[f"h{b}" for b, _ in gaps])+", ?_⟩",
        f"  have h := {join}",
        "  norm_num only [Nat.reduceAdd] at h",
        "  exact (Span.complete h).trans (by omega)",
    ]


# Keep the indices in Sparse.first stable as more groups are checked.
SPARSE = (31, 47, 55, 59, 61, 62, 63, 15)


def grid_check(groups, shared, visits):
    """Propose each full-width contribution. Lean checks the complement as well."""
    from check_edge_allocations import GRID_BITS, TARGET
    from check_grid_setup import dimensions

    cols = list(map(sum, zip(*(visits[4*g+i] for g in groups for i in range(4)), strict=True)))
    assert cols[8:] == [0, 0]
    charges = []
    for n in range(3, 7):
        _, _, width, points = dimensions(2, n)
        extension = (width-320)*(cols[2]+(points-20)*cols[3])
        charges.append(shared+sum(cols[4:n+2])+extension)

    def selection(items):
        return "({"+", ".join(map(str, items))+"} : Finset ℕ)"

    # Keep the whole-grid test identical to the one used for the halt clocks.
    windows = Path(__file__).with_name("HasseEdgeWindows.lean").read_text()
    targets, residuals = [], []
    for n, (width, total, known) in enumerate(zip(GRID_BITS, TARGET, charges, strict=True), 3):
        targets.append(total % (1 << width))
        residuals.append((total-known) % (1 << width))
        assert f"Layout.gridInspections 2 {n} % 2^{width} = {targets[-1]}" in windows

    chosen = selection(groups)
    rest = f"(∑ r ∈ Finset.range 64 \\ {chosen}, Sparse.portion k.val r)"
    modulus = f"2^(({list(GRID_BITS)} : List ℕ).getD k.val 0)"
    lines = [
        "set_option maxRecDepth 8000 in",
        "set_option maxHeartbeats 4000000 in",
        "example (k : Fin 4) :",
        f"    Layout.gridInspections 2 (k.val+3) = {rest} +",
        f"      ({charges} : List ℕ).getD k.val 0 ∧",
        f"    (Layout.gridInspections 2 (k.val+3) % {modulus} =",
        f"       ({targets} : List ℕ).getD k.val 0 ↔",
        f"     {rest} % {modulus} = ({residuals} : List ℕ).getD k.val 0) := by",
        "  have cancel {g x b m u v : ℕ} (full : g = x+b) (target : (v+b)%m = u)",
        "      (rem : v%m = v) : g = x+b ∧ (g%m = u ↔ x%m = v) := by",
        "    have h : (x+b)%m = (v+b)%m ↔ x%m = v%m :=",
        "      ⟨Nat.ModEq.add_right_cancel' b, Nat.ModEq.add_right b⟩",
        "    rw [rem, target, ← full] at h",
        "    exact ⟨full, h⟩",
        "  refine cancel ?_ ?_ ?_",
        f"  have incl : {chosen} ⊆ Finset.range 64 := by decide",
        "  rw [Sparse.grid_partition k.val k.isLt, ← Finset.sum_sdiff incl]",
        "  refine congrArg (_ + ·) ?_",
    ]
    for j, g in enumerate(groups[:-1]):
        rest = selection(groups[j+1:])
        lines.append(f"  rw [Finset.sum_insert (by decide : {g} ∉ {rest})]")
    lines.append("  rw [Finset.sum_singleton]")
    for g in groups:
        lines.append(f"  rw [Sparse.portion_eq k.val k.isLt {SPARSE.index(g)} "
                     f"(r := {g}) (by decide) span{g:02}]")
    lines.append("  all_goals fin_cases k <;> decide +kernel")
    return lines


def sparse_scope(groups):
    """Join the selected positive spans and check their actual signed inspection cost."""
    import check_edge_certificates as cert
    import check_edge_tails as tails
    import check_edge_inspections as visits

    if not __debug__:
        raise RuntimeError("enable assertions for certificate source checks")
    if not groups or len(groups) != len(set(groups)) or not set(groups) <= set(SPARSE):
        raise ValueError(f"choose distinct groups from {SPARSE}")
    groups = sorted(groups)
    roots = ["HasseEdgeGridShares", *(f"HasseEdgeProof{g:02}" for g in groups)]
    base = scope(roots)
    with redirect_stdout(sys.stderr):
        rows = cert.ordered()
        amounts = cert.read(rows)
        cert.compare(rows, amounts)
        tail = tails.batches()

    checks = [f"namespace {cert.NAMESPACE}", "open HasseCounting.Stack.Minor"]
    jobs = bits = extra = 0
    for g in groups:
        selected = [j for row in rows[4*g:4*g+4] for j in row]
        value = sum(sum(amounts[j]) for j in selected)
        pairs, depth, count, _, early, _ = map(sum, zip(*tail[4*g:4*g+4], strict=True))
        assert count == len(selected)
        jobs += count
        bits += value
        extra += pairs*322*tails.N - depth + early
        checks.append(f"example : Span {4*g} 4 {value} := span{g:02}")
    checks.extend(residual_check(groups, bits))
    price = " + ".join(f"Sparse.charge {4*g}" for g in groups)
    checks.extend(["set_option maxRecDepth 8000 in", "set_option maxHeartbeats 3000000 in",
                   f"example : {price} = {bits+extra} := by"])
    for g in groups:
        i = SPARSE.index(g)
        checks.append(f"  have h{g} := Sparse.charge_eq {i} span{g:02}")
        checks.append(f"  rw [show Sparse.first {i} = {4*g} by decide] at h{g}")
    checks.extend(["  rw ["+", ".join(f"h{g}" for g in groups)+"]", "  decide +kernel",
                   *grid_check(groups, bits+extra, visits.batches()), f"end {cert.NAMESPACE}"])
    subtotal = (f"Groups {groups}, jobs {jobs}, slices {jobs*cert.COUNT}, "
                f"{bits} proposed bits, {bits+extra} proposed inspections")
    print(subtotal, file=sys.stderr)
    return render(roots, base.files, base.names, base.minimum, None, "\n".join(checks)+"\n", subtotal)


def count_stages(early, complete, counts, *, counts_first=False, grid_last=False):
    """Check each selected group at its exact type, even before the final join.

    Reconstruct the job ordering, multiplicities and natural totals from
    the inputs. The groups are scheduled by source size, not by row number.
    Their sum in Python is only a proposed subtotal. The positive stage
    additionally requires the Lean theorem joining all 256 rows.
    """
    if not __debug__:
        raise RuntimeError("enable assertions for certificate source checks")
    import check_edge_certificates as cert

    counts = tuple(counts)
    if any(k != "positive" and (type(k) is not int or not 1 <= k <= 64) for k in counts):
        raise ValueError("expected 1 to 64 certificate groups")
    first = len(early.files)
    rest = complete.files[first:]
    if (complete.files[:first] != early.files or len(rest) < 66
            or (not (counts_first or grid_last) and len(rest) != 66)
            or {p.name for p in rest[:64]} != {cert.filename(g) for g in range(64)}
            or rest[64].stem != "HasseEdgePositiveTotal" or rest[-1].stem != "HasseEdgeExact"):
        raise ValueError("unexpected certificate queue")
    roots = re.findall(r"^import (\w+)", early.source, re.M)
    with redirect_stdout(sys.stderr):
        rows = cert.ordered()
        amounts = cert.read(rows)
        cert.compare(rows, amounts)
    groups = []
    for path in rest[:64]:
        g = int(path.stem[-2:])
        occurrences = [j for row in rows[4*g:4*g+4] for j in row]
        groups.append((g, len(occurrences), sum(sum(amounts[j]) for j in occurrences)))

    for count in counts:
        positive = count == "positive"
        n = 64 if positive else count
        included = rest[:n+int(positive)]
        declarations = set(early.names)
        checks = [f"namespace {cert.NAMESPACE}"]
        for g, _, amount in groups[:n]:
            proof = f"span{g:02}"
            checks.append(f"example : Span {4*g} 4 {amount} := {proof}")
            declarations.add(f"{cert.NAMESPACE}.{proof}")
        jobs = sum(j for _, j, _ in groups[:n])
        bits = sum(b for _, _, b in groups[:n])
        if positive:
            declarations.add(f"{cert.NAMESPACE}.positive_bits")
            checks.append(f"example : totalJobs Job.count = {bits} := positive_bits")
        else:
            checks.extend(residual_check([g for g, _, _ in groups[:n]], bits))
        checks.append(f"end {cert.NAMESPACE}")
        names = [name for name in complete.names if name in declarations]
        if set(names) != declarations:
            raise ValueError("missing certificate requests")
        subtotal = f"Groups {n}, jobs {jobs}, slices {jobs*cert.COUNT}, {bits} proposed bits"
        print(subtotal, file=sys.stderr)
        stage = "before-batches" if grid_last else None if counts_first else "independent"
        yield render(roots+[p.stem for p in included], early.files+included, names,
                     early.minimum+len(included), stage,
                     "\n".join(checks)+"\n", subtotal)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    order = parser.add_mutually_exclusive_group()
    order.add_argument("--counts-first", action="store_true", help="prioritize the bit total and exact clocks")
    order.add_argument("--defer-batches", action="store_true", help="audit unrelated work before grid checks")
    order.add_argument("--grid-last", action="store_true", help="check all independent counts before visits")
    stage = parser.add_mutually_exclusive_group()
    stage.add_argument("--stage", choices=("before-batches", "before-tails", "independent", "prerequisites",
                                           "positive", "exact", "complete"))
    stage.add_argument("--prefix", type=int, metavar="N", help="audit a build prefix before long counts")
    stage.add_argument("--groups", type=int, metavar="N", help="include the first N certificate groups")
    stage.add_argument("--sparse", nargs="+", type=int, metavar="GROUP",
                       help="price selected sparse groups with both tables")
    parser.add_argument("roots", nargs="*", metavar="MODULE", help="e.g. HasseEdgeSlices")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--order", action="store_true", help="list sources in build order")
    action.add_argument("--driver", action="store_true", help="emit the Lean audit")
    action.add_argument("--check", type=Path, metavar="LOG", help="check the Lean audit output")
    args = parser.parse_args()
    try:
        if args.stage in ("before-batches", "before-tails") and not (args.defer_batches or args.grid_last):
            parser.error(f"{args.stage} requires --defer-batches or --grid-last")
        if args.sparse is not None:
            if args.roots or args.counts_first or args.grid_last or args.defer_batches:
                parser.error("--sparse supplies its own order and roots")
            audit = sparse_scope(args.sparse)
        elif args.counts_first:
            if args.roots or (args.prefix is None and args.groups is None
                              and args.stage in (None, "independent")):
                parser.error("--counts-first requires a prefix, groups or a count-first stage")
            early, exact, full = counts_first_scopes()
            if args.prefix is not None:
                audit, = prefix_stages(early, [args.prefix])
            elif args.groups is not None or args.stage == "positive":
                audit, = count_stages(early, exact, [args.stage if args.groups is None else args.groups],
                                      counts_first=True)
            else:
                audit = {"prerequisites": early, "exact": exact, "complete": full}[args.stage]
        elif args.stage in ("prerequisites", "exact"):
            parser.error("this stage requires --counts-first")
        elif args.defer_batches or args.grid_last:
            if args.roots or (args.stage is None and args.prefix is None and args.groups is None):
                parser.error("choose a deferred stage, prefix or group count")
            if args.grid_last:
                if args.stage == "independent":
                    parser.error("--grid-last checks the positive sum before either grid")
                before, after_visits, full = grid_last_scopes()
                early = before
            else:
                before, after_visits, early, full = deferred_scopes()
            if args.prefix is not None:
                audit, = prefix_stages(before, [args.prefix])
            elif args.groups is not None or args.stage == "positive":
                audit, = count_stages(early, full, [args.stage if args.groups is None else args.groups],
                                      grid_last=args.grid_last)
            else:
                audit = {"before-batches": before, "before-tails": after_visits,
                         "independent": early, "complete": full}[args.stage]
        elif args.prefix is not None:
            if args.roots:
                parser.error("choose either a build prefix or explicit roots")
            audit, = prefix_stages(scope([], stage="independent"), [args.prefix])
        elif args.groups is not None or args.stage == "positive":
            if args.roots:
                parser.error("choose either a stage or explicit roots")
            audit, = count_stages(scope([], stage="independent"), scope([], stage="complete"),
                                  [args.stage if args.groups is None else args.groups])
        else:
            audit = scope(args.roots, stage=args.stage)
        if args.order:
            print(*audit.files, sep="\n")
        elif args.driver:
            sys.stdout.write(audit.source)
        else:
            audit.check(args.check.read_text())
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
