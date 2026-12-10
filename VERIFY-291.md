# PR #291 verification: Strengthen the minimum cubic-vertex count for Erdos-Gyarfas

**Verdict: FAIL (headline).** The PR's headline theorem has no Lean statement.
It claims at least (2n+9)/3 cubic vertices in every minimal Erdős–Gyárfás
counterexample of order n ≥ 54. That result is computer-assisted only, and
the PR itself says it is "not formalized in Lean". No Lean theorem in the PR
implies it, so the bar "Lean proof verified + paper PDF made" is **not met**
for the headline.

Everything that *is* in Lean passes:

- Every Lean file the PR adds or changes compiles from source with the
  pinned toolchain, Lean 4.35.0, with exit status 0.
- The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.
- No source contains `sorry`, `admit`, `native_decide` or an `axiom`
  declaration.
- Kernel replay with `leanchecker` passes for every module that declares
  constants.
- Each Lean statement faithfully expresses the component claim the PR makes
  for it.

The paper PDF **is made**: 11 pages, in
[`preprints/erdos-gyarfas-doubling-density-December-9-2026/`](preprints/erdos-gyarfas-doubling-density-December-9-2026/).
It states the title bound as computer-assisted and not Lean.

| Item | Result |
|---|---|
| Statement fidelity | **FAIL headline.** The title theorem is not stated in Lean. The PR's Lean-scoped component claims are PASS (faithful). |
| Fresh build | PASS: 38 compile jobs, all exit 0: 14 `lean/` modules, 16 research files, the Halin concatenation, the archived source and 6 renamed copies (sections 3 and 6) |
| sorry / admit / native_decide / axiom scan | PASS: no matches in 31 Lean sources (section 4) |
| `#print axioms` | PASS: 128 reports, standard axioms only; independent `collectAxioms` audit over every constant agrees (section 5) |
| Kernel replay (`leanchecker`) | PASS for every module with constants; one OOM on a root module that declares no constants (section 6) |
| Computer-assisted part of the headline | Re-run first-hand: all five exhaustive searches, identical node counts (section 7). Still not Lean. |
| Paper PDF | Made, 11 pages, visually checked (section 8) |

- Verified head: `efb4be992b252dfc5964bad2fb5231e7e0f88830`. The remote branch
  `peter/eg-doubling-density-20261204` was still at this commit before push.
- PR state: draft, open, base `master`. Two CI `build` checks were SUCCESS on
  this head (`gh pr view 291 --json statusCheckRollup`).
- Proof sources changed: **none**. The verification commits add only
  `VERIFY-291.md` and the preprint folder.
- Lane: math-verify-291, bakkie, 2026-12-09/10. No merge, no un-draft, no PR
  comment.

## 1. Exact headline claims

**PR title:** "Strengthen the minimum cubic-vertex count for Erdos-Gyarfas".

**Headline H1.** This is the PR body's original summary paragraph, quoted
verbatim:

> Using Ducoffe–Dumitru's doubled graph, prove at least (2n+9)/3 cubic
> vertices in every minimal counterexample of order n≥54, up from (2n+3)/3.
> The exact local bound retains high-degree excess and low-degree vertices
> with no high-degree neighbor. Verified finite prefixes through order 16,
> including 36,137,117 nodes in each of two distinct order-16 cycle oracles,
> and literal tight witnesses for the doubled-graph relaxation through order
> 21. The Python midpoint replay independently matches the order-11 and
> order-14 traces. Exact terminal logs are included.

Its precise form is in `research/eg-doubling-density/README.md`. Let G be a
counterexample of minimum order and then minimum size. Let h count vertices
of degree ≥ 4, ℓ count degree-3 vertices, ℓ₀ count degree-3 vertices with no
high-degree neighbour, and E = Σ(deg − 4) over high vertices. Then:

- ℓ ≥ 2h + d + ℓ₀ + E, with d = 5 (h = 6–8), 6 (9–10), 7 (11–13),
  8 (14–15) and 9 (h ≥ 16).
- Hence ℓ ≥ (2n+9)/3 at n ≥ 54.

The dossier says: "This is computer-assisted, not formalized in Lean, and
does not resolve the Erdős–Gyárfás conjecture."

**Headline H2, the barrier.** "Also gives a self-contained high-girth strip
barrier: no proportional improvement can use just 2-degeneracy and any fixed
finite set of cycle exclusions. This does not prove the conjecture, establish
priority, or provide a Lean formalization."

**Stacked claims at the top of the PR body** (the branch accumulated many
checkpoints). Each states its own Lean scope:

- Lean-scoped items:
  - the four-hexagon patch;
  - the nine norm-three wrap paths;
  - 220/97 HNFs with an 8-cycle each;
  - seven local torus lemmas;
  - the CutMasks equivalences "with no axioms";
  - the "Lean-checked two-separator dichotomy";
  - the "Lean-checked apex degree bound";
  - "Lean proves every edge deletion leaves a simple 4- or 8-cycle in the
    standalone labelled plane-tree Halin graph";
  - the open-fringe classification.
- Explicitly *not* Lean in the PR's own words:
  - the full orientable toroidal three-port theorem;
  - the genus cutoff 630(g−1)+378;
  - order 79 excluded, giving the scoped bound 260;
  - orders 65–77, 212, 218 and other checkpoints;
  - the cut-shore obligations.

## 2. Statement fidelity

**Overall: FAIL headline.** The title theorem (H1), the deficit table and
the barrier (H2) have **no Lean statement anywhere in the PR**. Nor is there
a weaker or scoped version that mentions degree-3 vertex counts, the doubled
graph M, or 2-degenerate C4/C8-free deficits. I checked every `theorem` in
all 25 `.lean` files, the 5 `.lean.inc` chunks and the archived
`StaticTransfer.lean`.

`ErdosGyarfasNearGirth.lean` (header: "Arithmetic only") and
`ErdosGyarfasFiniteTurns.lean` (header: "gives no theorem about adjacency,
graph girth, or the existence of specified cycles") are arithmetic and finite
lemmas, not the headline. The external inputs (Ducoffe–Dumitru Lemmas 3.2 and
3.5), the order-quotient argument and the search programs are all
unformalized.

The Lean components themselves are faithful to the scope the PR claims for
them:

| PR claim (scope as the PR states it) | Lean declaration(s) | Fidelity |
|---|---|---|
| Four-hexagon patch: simple 16-edge boundary, unit honeycomb edges and multiplicities, marked-root radius exactly 4 | `TorusPatch.face_cycles`, `face_edges_unit`, `face_edge_count` (24), `vertex_count` (17), `face_edge_multiplicities`, `shared_edge_count` (4), `boundary_length` (16), `boundary_nodup`, `boundary_is_cycle`, `boundary_cycle_edges_unit`, `in_ball_iff`, `marked_root_radius_le4`, `marked_root_radius_ge4` | PASS |
| Nine norm-three wrap paths: whole sign-normalized roster, 8 honeycomb edges each, only ±period alias is the endpoint pair | `TorusWrap.roster9`, `mem_roster`, `normThree_hasWrap`, `everyWitness`, `witnessRoster_exact/distinct` | PASS |
| All 220 index ≤ 16 HNFs, the 97 with no nonzero period of norm ≤ 2, a simple 8-cycle in each | `TorusHNF.roster220`, `mem_roster`, `can_zero_iff`, `compatible_iff`, `compatible97`, `hnf_cycle8_lattice`, `everyWitness` | PASS. `roster220` proves that the enumeration list has length 220 and `mem_roster` characterizes membership. The list is duplicate-free by its nested-range construction, which is not a separate theorem. The 97 are proved distinct (`witnessRoster_exact`, `witnessRoster_distinct`). |
| Seven local lemmas: torus incidence, half-excess patterns, six-wedge sign contradiction, two off-hub decagon cases; "wedge and cycle lemmas are axiom-free" | `TorusClosing.torus_incidence`, `torus_face_patterns`, `excess_patterns`, `six_wedge_signs` (no axioms), `decagon_offHub`/`decagon_same`/`decagon_crossed` (no axioms) | PASS |
| Two-separator dichotomy for a minimum-order counterexample, given the stated finite shore partition | `EGIdentification.minimum_order_two_separator_dichotomy` (conclusion `DisjointOddCycles A ∨ BipartiteAway A u ∨ BipartiteAway A v`) | PASS |
| Apex degree bound: both colours in every shore; r shores give 2r neighbours, 2r+1 if the separator vertices are adjacent | `minimum_order_apex_mixed_each_shore`, `minimum_order_apex_degree_finite_shores`, `minimum_order_apex_degree_two_shores` | PASS |
| Every edge deletion of the standalone labelled plane-tree Halin graph leaves a simple C4 or C8 | `HalinFringe.PlaneBridge.Halin.without_edge_short_cycle` (and `Halin.without_edge_model`) | PASS |
| Open-fringe classification into leaf, cherry and double cherry | `HalinFringe.openFringe_classify` | PASS |
| CutMasks finite matching and joining mask equivalences "with no axioms" | `ErdosGyarfas.CutMasks.matching_criterion`, `joins_criterion` (both: no axioms) | PASS |
| Order-specific arithmetic used by the eg69/73/75/79, order-57 and Moore notes; 254 static receipts each at orders 61 and 63 | named in section 5 | PASS at their arithmetic or finite scope |

Notes on fidelity:

- **`MinimumOrder` is minimality of order only**, among counterexamples on
  types in the same universe. Ducoffe–Dumitru minimality is lexicographic in
  (|V|, |E|), so it implies `MinimumOrder`. The Lean hypotheses are therefore
  no stronger than the PR's informal ones. The universe restriction is
  harmless, since every finite graph has a copy on `ULift (Fin n)`.
- **Halin.** The Lean statement concerns the PR's own labelled plane-tree
  representation (`Halin X`: a first leaf plus a plane tree with every
  internal node of arity ≥ 2; edges are tree edges plus the leaf ring). That
  this is the usual notion of Halin graph is standard but not formalized, and
  the PR says so: "No equivalence to a separate Mathlib/rotation-system
  model". The PR body's older paragraph "Every Halin graph minus any one edge
  contains a 4- or 8-cycle … not Lean-verified" refers to the abstract
  version. It is not contradicted.
- **Toroidal facts are finite lattice facts.** The PR says so itself: the
  reduction from a geometric torus to these lattices is not formalized.
- `research/erdos-gyarfas-halin-edge-deletion/LEAN.md` says "Lean 4.34.1".
  The check here used the repo pin, 4.35.0, and it passes.

## 3. Fresh build from source

**Toolchain.** Pinned, not floated, nothing installed:

```text
$ cat lean/lean-toolchain
leanprover/lean4:v4.35.0
$ /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
```

Mathlib is needed only by `ErdosGyarfasNearGirth` and the root's existing
imports. It comes from the existing local cache
`/home/derekblair/lean-cache/mathlib-56a00585`. Every package revision
matches `lean/lake-manifest.json`:

```text
mathlib          manifest 56a005855ea1 cache 56a005855ea1 MATCH
plausible        manifest dfa4f38190d0 cache dfa4f38190d0 MATCH
LeanSearchClient manifest d6b4c7be5be7 cache d6b4c7be5be7 MATCH
importGraph      manifest a41f0e9a4dea cache a41f0e9a4dea MATCH
proofwidgets     manifest df72b022e558 cache df72b022e558 MATCH
aesop            manifest 4a174c490d87 cache 4a174c490d87 MATCH
Qq               manifest dce0ad79c486 cache dce0ad79c486 MATCH
batteries        manifest 66e469188fe0 cache 66e469188fe0 MATCH
Cli              manifest c24fe6078c63 cache c24fe6078c63 MATCH
```

**Method.** Lake was not used and the repo's `.lake` was not touched. Each
module was compiled from source by the pinned `lean` binary, one at a time,
under a memory cap. Output went to output directories that did not exist
before the run. The per-module command, recorded as the first line of each
log, was:

```sh
(cd <worktree>/lean && systemd-run --user --scope --quiet -p MemoryMax=12G -p MemorySwapMax=0 \
  -E LEAN_PATH=<9 Mathlib-cache package lib dirs>:<fresh outdir> \
  timeout <t> /home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean \
  --root=. -o <fresh outdir>/<Module>.olean -i <fresh outdir>/<Module>.ilean <Module path>.lean)
```

Research files used `LEAN_PATH=<fresh outdir>`, the file's directory as
cwd, and an 8G cap. The scratch area was
`/tmp/claude-1000/s/010404407448/scratchpad/build291/`, with logs under
`logs-*/` and per-job `summary.tsv`.

An earlier driver attempt failed in my RSS-reporting wrapper (EBADF on a
pipe fd), not in Lean. Its outputs were moved aside and the output
directory was deleted. Everything below comes from the clean rerun.

**Results.** Columns are: label, exit status, wall seconds, peak RSS MiB.

`lean/`: the 8 new modules, the modified root, and the root's 5 unchanged
imports, rebuilt from source because the root imports them. Driver
`DRIVER EXIT 0`.

```text
# summary.tsv (verbatim): label  exit  wall_s  peak_RSS_MiB  source
Mathproofs.Combinatorics.Girth5Floor3v	0	70.1	7180	Mathproofs/Combinatorics/Girth5Floor3v.lean
Mathproofs.Combinatorics.Girth5Extremal	0	2.3	6806	Mathproofs/Combinatorics/Girth5Extremal.lean
Mathproofs.Combinatorics.Girth5Floor3vRegression	0	2.2	6780	Mathproofs/Combinatorics/Girth5Floor3vRegression.lean
Mathproofs.Combinatorics.SidonSat184	0	17.7	5748	Mathproofs/Combinatorics/SidonSat184.lean
Mathproofs.Combinatorics.SidonSat184Census	0	18.2	3796	Mathproofs/Combinatorics/SidonSat184Census.lean
Mathproofs.Combinatorics.ErdosGyarfasNearGirth	0	2.9	6845	Mathproofs/Combinatorics/ErdosGyarfasNearGirth.lean
Mathproofs.Combinatorics.ErdosGyarfasFiniteTurns	0	0.6	1596	Mathproofs/Combinatorics/ErdosGyarfasFiniteTurns.lean
Mathproofs.Combinatorics	0	2.0	7005	Mathproofs/Combinatorics.lean
MathProofs.ErdosGyarfas.CutMasks	0	0.8	1667	MathProofs/ErdosGyarfas/CutMasks.lean
MathProofs.ErdosGyarfas.ParityIdentification	0	2.2	1706	MathProofs/ErdosGyarfas/ParityIdentification.lean
MathProofs.ErdosGyarfas.TorusClosing	0	0.7	1594	MathProofs/ErdosGyarfas/TorusClosing.lean
MathProofs.ErdosGyarfas.TorusHNF	0	4.0	1845	MathProofs/ErdosGyarfas/TorusHNF.lean
MathProofs.ErdosGyarfas.TorusPatch	0	1.1	1627	MathProofs/ErdosGyarfas/TorusPatch.lean
MathProofs.ErdosGyarfas.TorusWrap	0	0.9	1620	MathProofs/ErdosGyarfas/TorusWrap.lean
```

`research/`: the 16 standalone files, each `import Std` or `import Lean`.
Driver `DRIVER EXIT 0`.

```text
# summary.tsv (verbatim): label  exit  wall_s  peak_RSS_MiB  source
eg69-lean-exterior-count	0	0.3	770	eg69-lean-exterior-count.lean
eg69-lean-pure-arithmetic	0	0.6	779	eg69-lean-pure-arithmetic.lean
eg69-lean-three-port-bridge	0	0.3	766	eg69-lean-three-port-bridge.lean
eg-lean-exact-integer-jensen	0	0.4	776	eg-lean-exact-integer-jensen.lean
eg73-lean-near-port	0	0.2	751	eg73-lean-near-port.lean
eg75-single-defect-lean	0	0.7	1586	eg75-single-defect-lean.lean
Pure79P36	0	0.8	1601	Pure79P36.lean
CleanCycleCertificate	0	0.3	758	CleanCycleCertificate.lean
HalinOpenFringe	0	0.9	1628	HalinOpenFringe.lean
Order57CleanHexTransfer	0	0.5	774	Order57CleanHexTransfer.lean
MooreArithmetic	0	0.3	749	MooreArithmetic.lean
MooreArithmetic35	0	0.3	746	MooreArithmetic35.lean
MooreArithmetic37	0	0.3	747	MooreArithmetic37.lean
MooreArithmetic39	0	0.4	747	MooreArithmetic39.lean
MooreArithmetic41	0	0.3	747	MooreArithmetic41.lean
MooreArithmetic43	0	0.3	747	MooreArithmetic43.lean
```

**Halin six-chunk source and archived source.** Driver `DRIVER EXIT 0`.

```text
# summary.tsv (verbatim): label  exit  wall_s  peak_RSS_MiB  source
HalinCombined291	0	2.1	1710	HalinCombined291.lean
StaticTransfer	0	20.7	1330	StaticTransfer.lean
```

- **`HalinCombined291.lean`** is exactly the concatenation that
  `research/erdos-gyarfas-halin-edge-deletion/REPLAY-LEAN.sh` pipes into
  `lean --stdin`. Its SHA-256 is
  `78f2644245d4b4332af47d5b4d014350b8108e21bc8f95a258fbd3177ef10430`, the
  same as `cat HalinOpenFringe.lean HalinRemovedEdge.lean.inc
  labelled-plane-fringe.lean.inc edge-reroot-extraction.lean.inc
  labelled-any-edge.lean.inc embedding-existence.lean.inc | sha256sum`. The
  chunk manifest check `sha256sum -c HALIN-LEAN.sha256` printed OK for all 6
  files, with exit 0.
- **`StaticTransfer.lean`** was extracted from
  `research/erdos-gyarfas-static-transfer-lean/static-transfer61-63-lean.tar.gz`
  (sha256 `fdcfdf5bb08a34c005586bb7d0a7dcc09e8d527c2b7d511d149cdfda59162c71`)
  into a fresh directory. The packet's `sha256sum -c SHA256SUMS` printed OK
  for all 8 entries, with exit 0. Its compile output equals the committed
  `ROOT-LEAN.log` lines: `safe_possible` and `snapshot_sound` use
  [propext, Quot.sound]; `checked_order61` and `checked_order63` use
  [propext].
- **Generated sources.** `research/erdos-gyarfas-torus-{hnf,wrap}-lean/generate.py`
  was run with its template and
  `research/erdos-gyarfas-arm-cap-reduction/torus-all/WITNESSES.jsonl`. It
  regenerated `TorusHNF.lean` and `TorusWrap.lean` byte-identically
  (`cmp` exit 0 for both).

**Diagnostics.** No log contains an error (`grep -l ': error'` over all
logs matched nothing). The warnings, with their verbatim messages, are:

- `Girth5Floor3v` (unchanged dependency), 133 warnings:
  - "Unused tactic linter" ×72;
  - "this tactic is never executed" ×36;
  - "automatically included section variable(s) unused" ×12;
  - "This simp argument is unused" ×6;
  - 4 unreferenced-variable notes.
- `ParityIdentification`, 26 warnings:
  - "Variable name `a`/`b` is not explicitly referenced" at 136:23 and
    136:25;
  - "`simp` already closes the goal" at 352:4;
  - "`if_neg` has been deprecated: Use `ite_eq_right` instead" ×17 and
    "`if_pos` has been deprecated: Use `ite_eq_left` instead" ×6, at
    lines 1291, 1405–1409 and 1438.
- `HalinOpenFringe`, 1 warning: "`simp` already closes the goal" at
  151:4.
- `HalinCombined291`, 2 warnings: the same one at 151:4, and "This simp
  argument is unused" at 1006:30.
- All other modules: no warnings.

**Log tails** (the last lines of each log are the in-source axiom reports):

```text
== MathProofs.ErdosGyarfas.ParityIdentification.log
'EGIdentification.bipartite_or_odd_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_degree_finite_shores' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_mixed_each_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_degree_two_shores' depends on axioms: [propext, Classical.choice, Quot.sound]
== Mathproofs.Combinatorics.ErdosGyarfasNearGirth.log
'NearGirthCounters.overlap_count' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.second_shared_weight' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.k4_triangle_target' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.parallel_quadrilateral_target' depends on axioms: [propext, Quot.sound]
== HalinCombined291.log
'HalinFringe.PlaneBridge.arbitrary_tree_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.arbitrary_outer_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.Halin.without_edge_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.Halin.without_edge_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 4. sorry / admit / native_decide / axiom scan

The scan covers 31 sources: the 25 changed `.lean` files, the 5 Halin
`.lean.inc` chunks, and the archived `StaticTransfer.lean`. The file list is
in section 9.

```text
$ xargs -a scan-files.txt grep -nwE "sorry|admit|native_decide|axiom"
(no output)  exit=123, i.e. grep exit 1 (no match) in every invocation
$ xargs -a scan-files.txt grep -nE "sorry|admit|native|axiom " | grep -v "#print axioms"
(no output)  exit=1
$ xargs -a scan-files.txt grep -nwE "unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler|skipKernelTC|run_cmd|run_tac|run_elab|#eval|elab|macro|syntax|macro_rules|initialize|builtin_initialize|csimp"
(no output)  exit=123 (no match)
$ xargs -a scan-files.txt grep -nE "debug\.|set_option.*(debug|trust|kernel)"
(no output)  exit=123 (no match)
$ xargs -a scan-files.txt grep -h "^ *set_option" | sort | uniq -c
      5 set_option autoImplicit false
      3 set_option maxHeartbeats 0
      1 set_option maxHeartbeats 1500000
      1 set_option maxHeartbeats 4000000
      1 set_option maxHeartbeats 500000
      3 set_option maxRecDepth 10000
      1 set_option maxRecDepth 9000
$ xargs -a scan-files.txt grep -c "^#print axioms" | awk -F: '{s+=$2} END {print s}'
126
```

## 5. `#print axioms` output

**In-source reports.** The 126 `#print axioms` lines produce 128 reports,
because the two `HalinOpenFringe.lean` lines are reported again inside
`HalinCombined291`. The distribution is:

```text
65 [propext, Classical.choice, Quot.sound]
30 [propext, Quot.sound]
 5 [propext]
28 does not depend on any axioms
```

All 128 reports, verbatim from the compile logs, grouped by log. Multi-line
axiom lists in the logs are joined onto one line here.

<details><summary>Full in-source <code>#print axioms</code> output (128 lines)</summary>

```text
### MathProofs.ErdosGyarfas.CutMasks  (2 lines)
'ErdosGyarfas.CutMasks.matching_criterion' does not depend on any axioms
'ErdosGyarfas.CutMasks.joins_criterion' does not depend on any axioms
### MathProofs.ErdosGyarfas.ParityIdentification  (28 lines)
'EGIdentification.even_cycle_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.quotient_min_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.quotient_roster' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.opposite_part_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.added_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.same_part_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.nonadjacent_two_defects_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.adjacent_two_defects_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.two_defects_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.one_defect_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.at_most_two_deficient_core_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.bipartite_at_most_two_deficient_competitor' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.prune_to_min_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.deficiency_preserved_by_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.roster_three_impossible' depends on axioms: [propext, Quot.sound]
'EGIdentification.minimum_order_excludes_bipartite_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_two_boundary_nonbipartite' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.mixed_terminal_odd_cycle' depends on axioms: [propext, Quot.sound]
'EGIdentification.uniform_or_cross_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_two_separator_bipartite_interiors' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.two_separator_bipartite_interiors_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_two_separator_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.two_separator_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.odd_closed_walk_to_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.bipartite_or_odd_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_degree_finite_shores' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_mixed_each_shore' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIdentification.minimum_order_apex_degree_two_shores' depends on axioms: [propext, Classical.choice, Quot.sound]
### MathProofs.ErdosGyarfas.TorusClosing  (7 lines)
'TorusClosing.torus_face_patterns' depends on axioms: [propext, Quot.sound]
'TorusClosing.decagon_offHub' does not depend on any axioms
'TorusClosing.torus_incidence' depends on axioms: [propext, Quot.sound]
'TorusClosing.excess_patterns' depends on axioms: [propext, Quot.sound]
'TorusClosing.six_wedge_signs' does not depend on any axioms
'TorusClosing.decagon_same' does not depend on any axioms
'TorusClosing.decagon_crossed' does not depend on any axioms
### MathProofs.ErdosGyarfas.TorusHNF  (11 lines)
'TorusHNF.can_zero_iff' depends on axioms: [propext, Quot.sound]
'TorusHNF.hnf_cycle8_lattice' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusHNF.mem_roster' depends on axioms: [propext, Quot.sound]
'TorusHNF.short_mem_box' depends on axioms: [propext, Quot.sound]
'TorusHNF.compatible_iff' depends on axioms: [propext, Quot.sound]
'TorusHNF.roster220' does not depend on any axioms
'TorusHNF.compatible97' does not depend on any axioms
'TorusHNF.witnessRoster_exact' does not depend on any axioms
'TorusHNF.witnessRoster_distinct' does not depend on any axioms
'TorusHNF.everyWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusHNF.hnf_cycle8' depends on axioms: [propext, Classical.choice, Quot.sound]
### MathProofs.ErdosGyarfas.TorusPatch  (13 lines)
'TorusPatch.face_cycles' does not depend on any axioms
'TorusPatch.face_edges_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.face_edge_count' does not depend on any axioms
'TorusPatch.vertex_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.face_edge_multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.shared_edge_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.boundary_length' does not depend on any axioms
'TorusPatch.boundary_nodup' does not depend on any axioms
'TorusPatch.boundary_is_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.boundary_cycle_edges_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.in_ball_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.marked_root_radius_le4' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusPatch.marked_root_radius_ge4' depends on axioms: [propext, Classical.choice, Quot.sound]
### MathProofs.ErdosGyarfas.TorusWrap  (7 lines)
'TorusWrap.normThree_mem_box' depends on axioms: [propext, Quot.sound]
'TorusWrap.mem_roster' depends on axioms: [propext, Quot.sound]
'TorusWrap.roster9' does not depend on any axioms
'TorusWrap.witnessRoster_exact' does not depend on any axioms
'TorusWrap.witnessRoster_distinct' does not depend on any axioms
'TorusWrap.everyWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'TorusWrap.normThree_hasWrap' depends on axioms: [propext, Classical.choice, Quot.sound]
### Mathproofs.Combinatorics.ErdosGyarfasFiniteTurns  (7 lines)
'NearGirthFiniteTurns.opposite_turn_pairs' does not depend on any axioms
'NearGirthFiniteTurns.TurnTable.two_flexible_unique' depends on axioms: [propext]
'NearGirthFiniteTurns.TurnTable.two_allowed_uses_flexible' depends on axioms: [propext]
'NearGirthFiniteTurns.TurnTable.three_all_flexible' depends on axioms: [propext]
'NearGirthFiniteTurns.first_return_unique' does not depend on any axioms
'NearGirthFiniteTurns.good_step_deterministic' does not depend on any axioms
'NearGirthFiniteTurns.good_cycles_route_unique' does not depend on any axioms
### Mathproofs.Combinatorics.ErdosGyarfasNearGirth  (4 lines)
'NearGirthCounters.overlap_count' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.second_shared_weight' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.k4_triangle_target' depends on axioms: [propext, Quot.sound]
'NearGirthCounters.parallel_quadrilateral_target' depends on axioms: [propext, Quot.sound]
### CleanCycleCertificate  (4 lines)
'CleanCycleCertificate.saturated_rows' does not depend on any axioms
'CleanCycleCertificate.safe_transfer' depends on axioms: [propext, Quot.sound]
'CleanCycleCertificate.safe_report' depends on axioms: [propext, Quot.sound]
'CleanCycleCertificate.order57_roster' depends on axioms: [propext, Quot.sound]
### HalinOpenFringe  (2 lines)
'HalinFringe.adjacent_child_cycle' depends on axioms: [propext, Quot.sound]
'HalinFringe.openFringe_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
### MooreArithmetic  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### MooreArithmetic35  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### MooreArithmetic37  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### MooreArithmetic39  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### MooreArithmetic41  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### MooreArithmetic43  (1 lines)
'ErdosGyarfasArm.moore_exceeds_selected_order' does not depend on any axioms
### Order57CleanHexTransfer  (1 lines)
'Order57CleanHex.transfer' depends on axioms: [propext, Quot.sound]
### Pure79P36  (1 lines)
'EG79.pure79_p36_roster' depends on axioms: [propext, Quot.sound]
### eg-lean-exact-integer-jensen  (3 lines)
'EGIntegerJensen.tangent_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIntegerJensen.midpoint_lower_from_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGIntegerJensen.exact_integer_jensen' depends on axioms: [propext, Classical.choice, Quot.sound]
### eg69-lean-exterior-count  (3 lines)
'EGExterior.exterior_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGExterior.full_lines_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGExterior.unhealthy_branch_budget' depends on axioms: [propext, Quot.sound]
### eg69-lean-pure-arithmetic  (4 lines)
'EG69.pure_core_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'EG69.seven_profiles' depends on axioms: [propext, Quot.sound]
'EG69.seven_profile_positive_margin' depends on axioms: [propext, Quot.sound]
'EG69.pure_core_arithmetic_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
### eg69-lean-three-port-bridge  (3 lines)
'EGThreePort.two_constant_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGThreePort.lower_bounds_of_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGThreePort.three_arm_lower_bound' depends on axioms: [propext, Quot.sound]
### eg73-lean-near-port  (2 lines)
'EGNearPort.no_two_edge_shortcut_to_six_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'EGNearPort.length_eight_prefix_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
### eg75-single-defect-lean  (3 lines)
'EG75SingleDefect.coordinate_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'EG75SingleDefect.exterior_pair_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'EG75SingleDefect.single_defect_port_contradiction' depends on axioms: [propext, Quot.sound]
### HalinCombined291  (13 lines)
'HalinFringe.adjacent_child_cycle' depends on axioms: [propext, Quot.sound]
'HalinFringe.openFringe_classify' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.removed_edge_model_embeds_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.split_cycle_of_paths' depends on axioms: [propext, Quot.sound]
'HalinFringe.exterior_slit_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.tree_split_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.removed_edge_model_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.extract_tree_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.extract_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.arbitrary_tree_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.arbitrary_outer_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.Halin.without_edge_short_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'HalinFringe.PlaneBridge.Halin.without_edge_model' depends on axioms: [propext, Classical.choice, Quot.sound]
### StaticTransfer  (4 lines)
'StaticTransfer.safe_possible' depends on axioms: [propext, Quot.sound]
'StaticTransfer.snapshot_sound' depends on axioms: [propext, Quot.sound]
'StaticTransfer.checked_order61' depends on axioms: [propext]
'StaticTransfer.checked_order63' depends on axioms: [propext]
```

</details>

**Independent audit.** For each module, a separate audit file imports the
compiled module. An `elab` command then iterates over
`env.header.moduleData[idx].constNames` for that module. For every constant
it lists any `axiomInfo` declarations, takes the union of
`Lean.collectAxioms`, and lists every constant that uses an axiom outside
{propext, Classical.choice, Quot.sound}. All 27 audit runs exited 0. The
generator was `scripts/gen_audit.py` and the outputs are in `build291/audit/`.

```text
module                                           constants theorems axiom_decls axioms_used                               nonstandard_users
Mathproofs.Combinatorics.ErdosGyarfasNearGirth   29   29   []  [propext, Quot.sound]                     []
Mathproofs.Combinatorics.ErdosGyarfasFiniteTurns 90   39   []  [propext]                                 []
Mathproofs.Combinatorics                          0    0   []  []                                        []
MathProofs.ErdosGyarfas.CutMasks                  6    2   []  []                                        []
MathProofs.ErdosGyarfas.ParityIdentification    186  148   []  [propext, Quot.sound, Classical.choice]   []
MathProofs.ErdosGyarfas.TorusClosing             30   16   []  [propext, Quot.sound]                     []
MathProofs.ErdosGyarfas.TorusHNF                 58   36   []  [propext, Quot.sound, Classical.choice]   []
MathProofs.ErdosGyarfas.TorusPatch               64   26   []  [propext, Classical.choice, Quot.sound]   []
MathProofs.ErdosGyarfas.TorusWrap                47   22   []  [propext, Quot.sound, Classical.choice]   []
CleanCycleCertificate                            13    6   []  [propext, Quot.sound]                     []
eg69-lean-exterior-count                         10    9   []  [propext, Classical.choice, Quot.sound]   []
eg69-lean-pure-arithmetic                        25   22   []  [propext, Quot.sound, Classical.choice]   []
eg69-lean-three-port-bridge                      18   14   []  [propext, Quot.sound, Classical.choice]   []
eg73-lean-near-port                              11    5   []  [propext, Classical.choice, Quot.sound]   []
eg75-single-defect-lean                          24   11   []  [propext, Quot.sound, Classical.choice]   []
eg-lean-exact-integer-jensen                     36   33   []  [propext, Quot.sound, Classical.choice]   []
HalinOpenFringe                                 160   86   []  [propext, Quot.sound, Classical.choice]   []
MooreArithmetic (and 35, 37, 39, 41, 43; each)    4    1   []  []                                        []
Order57CleanHexTransfer                          20   11   []  [propext, Quot.sound]                     []
Pure79P36                                        11   11   []  [propext, Quot.sound]                     []
HalinCombined291                                538  328   []  [propext, Quot.sound, Classical.choice]   []
StaticTransfer                                  132   53   []  [propext, Quot.sound]                     []
```

## 6. Kernel replay with leanchecker

The checker is `leanchecker` from the same toolchain
(`.../leanprover--lean4---v4.35.0/bin/leanchecker`). It was run one module at
a time under `systemd-run --user --scope -p MemoryMax=…`, with `PATH`
including the toolchain `bin` and `LEAN_PATH` set to the fresh output
directories.

**`--fresh`, which replays the whole environment from scratch.** It covered
all 25 modules that do not import Mathlib:

- the 7 Lean-only modules under `lean/`;
- the 16 research files;
- `HalinCombined291` and `StaticTransfer`.

`leanchecker` cannot resolve module names with hyphens from the command line
("uncaught exception: Could not resolve module: eg69-lean-exterior-count").
The six hyphenated research files were therefore copied byte-identically
(same SHA-256) to `Eg69ExteriorCount`, `Eg69PureArithmetic`,
`Eg69ThreePortBridge`, `Eg73NearPort`, `Eg75SingleDefect` and
`EgExactIntegerJensen`, then recompiled (all exit 0) and checked under
those names. The recompilation of the renamed copies gave the following
(columns: label, exit, wall seconds, peak RSS MiB, source):

```text
# logs-renamed/summary.tsv (verbatim)
Eg69ExteriorCount	0	0.6	772	Eg69ExteriorCount.lean
Eg69PureArithmetic	0	1.1	779	Eg69PureArithmetic.lean
Eg69ThreePortBridge	0	0.8	770	Eg69ThreePortBridge.lean
Eg73NearPort	0	0.6	758	Eg73NearPort.lean
Eg75SingleDefect	0	1.2	1597	Eg75SingleDefect.lean
EgExactIntegerJensen	0	0.9	780	EgExactIntegerJensen.lean
```

The `--fresh` results follow. Columns are: module, exit status, seconds,
peak RSS MiB.

```text
# fresh.tsv (verbatim): module  exit  seconds  peak_RSS_MiB  checker_output(empty)
Mathproofs.Combinatorics.ErdosGyarfasFiniteTurns	0	98.8	1621	
MathProofs.ErdosGyarfas.CutMasks	0	81.2	1619	
MathProofs.ErdosGyarfas.ParityIdentification	0	79.7	1626	
MathProofs.ErdosGyarfas.TorusClosing	0	82.2	1619	
MathProofs.ErdosGyarfas.TorusHNF	0	106.8	1614	
MathProofs.ErdosGyarfas.TorusPatch	0	131.2	1372	
MathProofs.ErdosGyarfas.TorusWrap	0	123.6	1290	
CleanCycleCertificate	0	83.2	724	
HalinOpenFringe	0	193.3	1352	
MooreArithmetic	0	125.1	937	
MooreArithmetic35	0	151.5	938	
MooreArithmetic37	0	211.6	939	
MooreArithmetic39	0	170.5	938	
MooreArithmetic41	0	130.4	938	
MooreArithmetic43	0	91.6	939	
Order57CleanHexTransfer	0	65.9	939	
Pure79P36	0	70.1	1620	
Eg69ExteriorCount	0	60.4	939	
Eg69PureArithmetic	0	61.3	938	
Eg69ThreePortBridge	0	62.0	940	
Eg73NearPort	0	59.6	940	
Eg75SingleDefect	0	74.4	1620	
EgExactIntegerJensen	0	60.9	939	
HalinCombined291	0	74.5	1622	
StaticTransfer	0	73.9	953	
FRESH DRIVER EXIT 0
```

**Without `--fresh`.** This mode replays the module's own constants after
importing its dependencies.

First loop over the 27 compiled audit targets, 12G cap. The timing column
reads 0.0 because that loop timed with `bc`, which is not installed on
bakkie; this affects the timing column only.

```text
# nonfresh.tsv (verbatim): module  exit  seconds  output
Mathproofs.Combinatorics.ErdosGyarfasNearGirth	0	0.0	 
Mathproofs.Combinatorics.ErdosGyarfasFiniteTurns	0	0.0	 
Mathproofs.Combinatorics	137	0.0	 
MathProofs.ErdosGyarfas.CutMasks	0	0.0	 
MathProofs.ErdosGyarfas.ParityIdentification	0	0.0	 
MathProofs.ErdosGyarfas.TorusClosing	0	0.0	 
MathProofs.ErdosGyarfas.TorusHNF	0	0.0	 
MathProofs.ErdosGyarfas.TorusPatch	0	0.0	 
MathProofs.ErdosGyarfas.TorusWrap	0	0.0	 
CleanCycleCertificate	0	0.0	 
eg69-lean-exterior-count	1	0.0	uncaught exception: Could not resolve module: eg69-lean-exterior-count 
eg69-lean-pure-arithmetic	1	0.0	uncaught exception: Could not resolve module: eg69-lean-pure-arithmetic 
eg69-lean-three-port-bridge	1	0.0	uncaught exception: Could not resolve module: eg69-lean-three-port-bridge 
eg73-lean-near-port	1	0.0	uncaught exception: Could not resolve module: eg73-lean-near-port 
eg75-single-defect-lean	1	0.0	uncaught exception: Could not resolve module: eg75-single-defect-lean 
eg-lean-exact-integer-jensen	1	0.0	uncaught exception: Could not resolve module: eg-lean-exact-integer-jensen 
HalinOpenFringe	0	0.0	 
MooreArithmetic35	0	0.0	 
MooreArithmetic37	0	0.0	 
MooreArithmetic39	0	0.0	 
MooreArithmetic41	0	0.0	 
MooreArithmetic43	0	0.0	 
MooreArithmetic	0	0.0	 
Order57CleanHexTransfer	0	0.0	 
Pure79P36	0	0.0	 
HalinCombined291	0	0.0	 
StaticTransfer	0	0.0	 
```

The six hyphenated names fail only at module-name resolution. They were
checked through byte-identical copies under plain names. The root, the
Mathlib-importing dependencies and the renamed copies were then checked
with the second driver, whose columns are module, exit, seconds and peak
RSS MiB. The cap was 12G, except 24G for the root.

```text
# nonfresh-2.tsv + nonfresh-root.tsv + nonfresh-probe.tsv (verbatim)
Eg69ExteriorCount	0	0.6	698	
Eg69PureArithmetic	0	1.2	703	
Eg69ThreePortBridge	0	0.8	698	
Eg73NearPort	0	0.7	694	
Eg75SingleDefect	0	1.0	1357	
EgExactIntegerJensen	0	0.6	699	
Mathproofs.Combinatorics	247	10.2	28001	
Mathproofs.Combinatorics.ErdosGyarfasNearGirth	0	2.5	6247	
Mathproofs.Combinatorics.SidonSat184Census	0	16.0	3338	
Mathproofs.Combinatorics.Girth5Floor3v	0	2.5	6318	
Mathproofs.Combinatorics.Girth5Extremal	0	2.2	6241	
Mathproofs.Combinatorics.Girth5Floor3vRegression	0	2.1	6243	
Mathproofs.Combinatorics.SidonSat184	0	8.8	5361	
```

`Mathproofs.Combinatorics` declares 0 constants (section 5 audit). Its
`leanchecker` run was killed for memory both times:

- exit 137 under `MemoryMax=12G`;
- under `MemoryMax=24G`, killed after 10.2 s at a peak RSS of 28001 MiB.
  The wrapper reported this as exit 247, which is `sys.exit(-9)`, i.e.
  SIGKILL.

The user systemd journal records both runs as cgroup OOM kills. They are
matched to these runs by time, duration and cap. Verbatim:

```text
Dec 09 23:42:11 bakkie systemd[1270]: run-p1505680-i1506730.scope: The kernel OOM killer killed some processes in this unit.
Dec 09 23:42:12 bakkie systemd[1270]: run-p1505680-i1506730.scope: Failed with result 'oom-kill'.
Dec 09 23:42:12 bakkie systemd[1270]: run-p1505680-i1506730.scope: Consumed 13.208s CPU time over 2.871s wall clock time, 12G memory peak.
Dec 09 23:43:52 bakkie systemd[1270]: run-p1506791-i1544198.scope: The kernel OOM killer killed some processes in this unit.
Dec 09 23:43:53 bakkie systemd[1270]: run-p1506791-i1544198.scope: Failed with result 'oom-kill'.
Dec 09 23:43:53 bakkie systemd[1270]: run-p1506791-i1544198.scope: Consumed 47.792s CPU time over 10.182s wall clock time, 24G memory peak.
```

The cgroup's own peak equals the cap. The wrapper's 28001 MiB is the
process's peak RSS (`ru_maxrss`). RSS also counts shared file-backed pages,
so it can exceed the cgroup's charge.

I did not raise the cap further on this shared machine. The module has no
constants of its own, and each of its seven imports passed `leanchecker`
individually: the two new Erdős–Gyárfás modules and the five unchanged
ones.

## 7. Computer-assisted part of the headline (first-hand replay; not Lean)

**Dossier integrity.** In `research/eg-doubling-density`,
`sha256sum -c SHA256SUMS` printed OK for `README.md`, `count.cc`,
`count_ordered.cc`, `count_midpoint.cc`, `replay.py` and `witnesses.json`.

**Compiler.** `g++ (GCC) 16.2.1 20260810`. Each program was built with
`g++ -O3 -std=c++20 <file>.cc -o <scratch>/<name>`, all exit 0, and run in
a scratch directory:

```text
./count 6 4            exit 0   2 ms   6 4 exhausted / 1 1 2 4 9 9 0
./count 9 5            exit 0   5 ms   9 5 exhausted / 1 1 2 7 28 114 411 1593 3444 0
./count 11 6           exit 0 1.4 s   11 6 exhausted / 1 1 2 8 43 277 1942 14700 107127 520851 783924 0
./count_ordered 6 4    exit 0   2 ms   6 4 exhausted / 1 1 2 4 7 4 0
./count_ordered 9 5    exit 0   2 ms   9 5 exhausted / 1 1 2 6 19 49 98 218 298 0
./count_ordered 11 6   exit 0  21 ms   11 6 exhausted / 1 1 2 7 27 109 421 1634 5838 12338 6754 0
./count_ordered 14 7   exit 0 0.7 s   14 7 exhausted / 1 1 2 7 30 144 747 4087 22237 99716 276001 332550 150842 18309 0
./count_ordered 16 8   exit 0  40 s   16 8 exhausted / 1 1 2 7 31 159 936 6139 42269 274863 1441035 5016097 9678357 10615857 6767074 2294289 0
./count_midpoint 14 7  exit 0 1.4 s   14 7 exhausted / (same vector as count_ordered 14 7)
./count_midpoint 16 8  exit 0  81 s   16 8 exhausted / (same vector as count_ordered 16 8)
python3 -I replay.py         exit 0   strip control: (13120, 1320) / five literal graphs checked; sharp witnesses for h=6..21
python3 -I replay.py 11 6    exit 0   exhausted [1, 1, 2, 7, 27, 109, 421, 1634, 5838, 12338, 6754, 0]
python3 -I replay.py 14 7    exit 0   exhausted [1, 1, 2, 7, 30, 144, 747, 4087, 22237, 99716, 276001, 332550, 150842, 18309, 0]  (43 s)
```

- Every vector agrees exactly with the committed `VERDICTS.log`: `6-4`,
  `9-5`, `11-6`, `ordered-14-7`, `ordered-16-8`, `verdict-mid14`,
  `verdict-mid16`, `independent11` and `independent14`. The extra
  `count_ordered` 6/9/11 runs are not in the log.
- The order-16 vectors sum to 36,137,117 nodes in both C++ oracles, as the PR
  states.
- `count.cc` (no order quotient) covers only (6,4), (9,5) and (11,6). The
  (14,7) and (16,8) exclusions, and so the n ≥ 54 corollary (which needs
  h ≥ 16 → deficit ≥ 9), rely on the written lexicographic order-quotient
  argument. I read it and found it sound, but it is not machine-checked.

**External input.** Ducoffe–Dumitru, arXiv:2609.28594v1 (23 Sep 2026), was
read via its HTML page. It contains everything the dossier uses:

- Lemma 3.2(1): "no edge joins two vertices of H".
- Lemma 3.2(2): every vertex of L has a neighbour in L. The proof of
  Proposition 3.4 uses this for "each v∈L has at most two neighbors in H".
- Lemma 3.5 defines the multigraph M on H, one edge per v ∈ L₂ with
  N(v)∩H = {x,y}. It proves "(1) M is simple; (2) M contains no cycle of
  length 2^k, for any k≥1; (3) M is 2-degenerate" and |L₂| = |E(M)| ≤ 2h−3.
- Minimality is lexicographic in (|V(G)|, |E(G)|).
- Theorem 3.7: ℓ ≥ 2n/3 + 1, i.e. (2n+3)/3.

None of this is formalized in Lean.

## 8. Paper

**Location.** The mirror rule follows the existing `preprints/<slug>/`
layout, as on master: `preprints/chordal-bg-counterexample/` and the
`*-October-*-2026` slugs. So the paper is not at the worktree root:

- `preprints/erdos-gyarfas-doubling-density-December-9-2026/paper.tex`
- `preprints/erdos-gyarfas-doubling-density-December-9-2026/paper.pdf`
- `preprints/erdos-gyarfas-doubling-density-December-9-2026/README.md`

The PR had no paper before; `git diff --name-only` showed no `.tex` or
`.pdf` files.

**Scope of the paper.** Part I states the Lean theorems exactly, transcribed
into mathematical notation with declaration names. Part II states the title
bound as "computer-assisted, not Lean" and gives its proof outline from
Ducoffe–Dumitru, the identity ℓ − 2h = ℓ₀ + E + (2h − |E(M)|), the prefix
reduction, the order quotient and the exclusions. It ends with a
verification summary and scope limits.

**Build.** Tectonic 0.17.0, offline cached bundle, no installation:

```text
$ SOURCE_DATE_EPOCH=1796774400 /home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic \
    --only-cached --keep-logs --outdir <scratch> preprints/erdos-gyarfas-doubling-density-December-9-2026/paper.tex
TECTONIC EXIT 0
```

```text
note: using only cached resource files
note: Running TeX ...
note: Rerunning TeX because "paper.out" changed ...
note: Running xdvipdfmx ...
note: Writing `<scratch>/pdffinalI/paper.pdf` (112.833984375 KiB)
```

- **Digests.** `paper.pdf`: sha256
  `88198234a18aa6b5594a8acebddbc93aae1ad3b3b3dec69504802eef7e9591d0`,
  115,542 bytes. `paper.tex`: sha256
  `f422f95ac1e8db9f14ac5df330e13bf2f59140d729da8bad07c0e9820a4d25ea`.
- **Reproducible.** Two independent builds into fresh directories gave
  byte-identical PDFs (`cmp` reported no difference).
- **`pdfinfo`.**

  ```text
  Pages: 11
  Page size: 612 x 792 pts (letter)
  PDF version: 1.5
  Encrypted: no
  JavaScript: no
  ```

- **`pdffonts`.** 20 fonts (Latin Modern, Type 1C), all embedded, subset
  and with a Unicode map: `20 yes yes yes`.
- **Glyphs.** `paper.log` has 0 "Missing character" lines.
  `pdftotext -layout` gives 543 lines with no U+FFFD replacement
  characters. The source is pure ASCII: `grep -P '[^\x00-\x7F]'` matched
  nothing. The bundle lacks `msam10` and `lmss`, so the source avoids
  `\mathbb`, `\mathsf` and AMS-a symbols.
- **TeX warnings.** 0 overfull boxes and 0 errors. There are 22
  underfull-box warnings: 11 distinct ones, each repeated by the second TeX
  pass. They affect only line spacing. The 90 Fontconfig stderr lines are
  the known noise of this Tectonic build.
- **Visual check.** All 11 pages were rendered with `pdftoppm -r 70 -png`
  and inspected:
  - the title, abstract and status table;
  - theorem environments, inline and display math, including the
    SL(2,11) matrices;
  - the search table and references.

  There are no missing glyphs, clipped lines or blank pages. Long Lean
  names break at underscores, and paths break at `/`.
- **Proofreading.** The full `pdftotext` output was proofread. That pass
  found and fixed three problems before the final build:
  - a status-table cell cut off at "…is not";
  - "Halin graphs" in the abstract and table, now scoped to the plane-tree
    representation that the Lean statement uses;
  - "adds 25 Lean files", now "24 new Lean files", plus the one modified
    import file.

  After these fixes, a per-page comparison of the extracted text showed
  that only pages 1 and 2 changed. Both were inspected again.


## 9. File list

**Lean sources the PR adds or changes.** These were built, scanned and
audited. The SHA-256 prefixes are from `sha256sum` at `efb4be99`.

```text
8b428f31d00f9cd0  lean/MathProofs/ErdosGyarfas/CutMasks.lean
792a98382229da14  lean/MathProofs/ErdosGyarfas/ParityIdentification.lean
7c5e9632d5cc96d3  lean/MathProofs/ErdosGyarfas/TorusClosing.lean
b21cddb5b1fa847d  lean/MathProofs/ErdosGyarfas/TorusHNF.lean
0eb7ee89f8bd63c6  lean/MathProofs/ErdosGyarfas/TorusPatch.lean
b802cfc7949786fa  lean/MathProofs/ErdosGyarfas/TorusWrap.lean
b95edd8cca5042e7  lean/Mathproofs/Combinatorics.lean            (modified: imports the two new modules)
a0751f1699f8858f  lean/Mathproofs/Combinatorics/ErdosGyarfasFiniteTurns.lean
52b66da1bc3eb9aa  lean/Mathproofs/Combinatorics/ErdosGyarfasNearGirth.lean
eadb059b67443b19  research/eg69-lean-components/eg69-lean-exterior-count.lean
51099ad9e553c6cf  research/eg69-lean-components/eg69-lean-pure-arithmetic.lean
2ae9c58a0c33481f  research/eg69-lean-components/eg69-lean-three-port-bridge.lean
2f83ada24f88ed57  research/eg73-three-port-no-clean/eg-lean-exact-integer-jensen.lean
adae3081e7f859ff  research/eg73-three-port-no-clean/eg73-lean-near-port.lean
027b3da3a762054a  research/eg75-three-port-no-clean-single-defect/eg75-single-defect-lean.lean
5bed4a346c7dd218  research/eg79-no-clean-pure-scout/Pure79P36.lean
20a41d2f22e910f4  research/erdos-gyarfas-clean-transfer-generic-lean/CleanCycleCertificate.lean
b48f10d626629a4d  research/erdos-gyarfas-halin-edge-deletion/HalinOpenFringe.lean
9c8ed37f2cedd766  research/erdos-gyarfas-order57-transfer-lean/Order57CleanHexTransfer.lean
f91e6d8cb56cc5b6  research/erdos-gyarfas-three-port-hex-localization/MooreArithmetic.lean
4b566ae69a859c74  research/erdos-gyarfas-three-port-order35/MooreArithmetic35.lean
b71dc5f52b1dac67  research/erdos-gyarfas-three-port-order37/MooreArithmetic37.lean
77a5b4ecfb3d9686  research/erdos-gyarfas-three-port-order39/MooreArithmetic39.lean
1894fdf8d5d633b3  research/erdos-gyarfas-three-port-order41/MooreArithmetic41.lean
392226d7b0b44461  research/erdos-gyarfas-three-port-order43/MooreArithmetic43.lean
062aa20e68040541  research/erdos-gyarfas-halin-edge-deletion/edge-reroot-extraction.lean.inc
1fe2f352142f14e2  research/erdos-gyarfas-halin-edge-deletion/embedding-existence.lean.inc
36a8e16c9d61ba66  research/erdos-gyarfas-halin-edge-deletion/HalinRemovedEdge.lean.inc
4172bc7906834b41  research/erdos-gyarfas-halin-edge-deletion/labelled-any-edge.lean.inc
e6fdc1dae509f110  research/erdos-gyarfas-halin-edge-deletion/labelled-plane-fringe.lean.inc
a23d6f4840615ffd  StaticTransfer.lean  (inside research/erdos-gyarfas-static-transfer-lean/static-transfer61-63-lean.tar.gz)
```

Also included:

- the archived duplicate `eg73-lean-near-port.lean` inside
  `research/eg73-three-port-no-clean/order73-no-clean-source.tar.gz`, which
  is byte-identical to the committed file (sha256 `adae3081e7f8…`);
- the generators `research/erdos-gyarfas-torus-{hnf,wrap}-lean/generate.py`
  and their templates, which regenerate `TorusHNF.lean` and `TorusWrap.lean`
  byte-identically.

**Title-claim dossier:** `research/eg-doubling-density/` (`README.md`,
`count.cc`, `count_ordered.cc`, `count_midpoint.cc`, `replay.py`,
`witnesses.json`, `VERDICTS.log`, `SHA256SUMS`, `coupled-quotient/`).
`coupled-quotient/` is not needed for the headline and was not re-run.

**Added by the verification commits:** `VERIFY-291.md` and
`preprints/erdos-gyarfas-doubling-density-December-9-2026/{paper.tex,paper.pdf,README.md}`.
No proof source, `CONTENTS.md`, `lean/docs/` or `formalization.yaml` was
changed:

- The headline is not Lean-verified, and `lean/docs/018.md` already exists
  on master, so a new family entry would conflict.
- `CONTENTS.md` links catalogued manuscripts individually and counts the
  others in its header: "plus `preprints/rule129/` and 22 post-scope Seam B
  / Seam C preprints under `preprints/`". At `efb4be99`, exactly 22 of the
  37 `preprints/` folders are not linked from `CONTENTS.md`. The new folder
  is a 23rd unlinked one. It is not a Seam B / Seam C preprint, so the
  header would need rewording rather than a bump. That is left to the
  coordinator (section 10).

## 10. Observations for the coordinator

- **CI coverage.** `.github/workflows/lean_action_ci.yml` runs
  `leanprover/lean-action@v1` on `lean/`, which builds the default Lake
  target (`lean_exe mathproofs`, rooted at `Main`). That target imports
  `ErdosGyarfasNearGirth` and `ErdosGyarfasFiniteTurns`. It does **not**
  import the six `lean/MathProofs/ErdosGyarfas/*.lean` modules: they are not
  imported by `Mathproofs.lean`, and `lean_lib MathProofs` is not a default
  target. It builds no research file either. The green CI checks therefore do
  not cover those modules; this receipt does.
- **Stale README.** `lean/README.md` says toolchain v4.34.1, but the pin is
  `leanprover/lean4:v4.35.0`.
- **Root module checker run.** `leanchecker` on `Mathproofs.Combinatorics`
  needs more than 24 GB. It was not completed (section 6).
- **Catalogue.** The new preprint folder is not linked from `CONTENTS.md`.
  The header's count of uncatalogued preprints ("22 post-scope Seam B /
  Seam C preprints") does not cover it. Updating the catalogue is left to
  the merge (section 9).
