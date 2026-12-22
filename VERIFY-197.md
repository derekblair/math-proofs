# PR 197 verification, 22 December 2026

**PARTIAL.** The starting head was `831441d671e54197eec6c94b83e96ee97e0da404`.
It contained two Markdown reports, seven Lean files, six Python programs
and a shell driver. It had no dedicated PDF or verification receipt.
Merge `9e2aaed2ef` incorporated master `0129199622` and its separate
[canonical URM development](lean/docs/urm-treewidth-kotzig.md).
The new proofs use that development. The [paper](preprints/general-urm-treewidth/paper.pdf)
and [source](preprints/general-urm-treewidth/paper.tex) cover the
[forest dossier](research/reports/2026-11-29-general-urm-treewidth/README.md)
and its counting companion, with the canonical reduction in Section 7.

## Successor from dd51c217a724

**PARTIAL.** Master `0129199622` was already included. The successor adds
22 theorems in six files, including 19 in the dossier (54 total there).

| Module | Verified result |
|---|---|
| `URMForestLift` | An occurrence-indexed forest has a bridge test for each retained edge and spans each input edge at its own threshold. Splitting an edge with the weaker half first preserves this certificate, all old threshold connections and the selected loss test. |
| `URMRecompression` | Recorded subdivisions and pendant restorations compose with a left inverse. On a shared vertex type, parent bridge tests and spanning of the retained child edges suffice for the full join. |
| `URMKotzigTransfer` | For a finite simple graph and adjacent involution, canonical cohort feasibility is equivalent to uniqueness among adjacent involutions. The proof derives the dossier Kotzig premise from canonical hereditary uniqueness and Kotzig. |
| `MathProofs.URMTreewidth.Mandatory` | `recoverRequired_spec` verifies an optimal signed witness or infeasibility for required edges within a selectable list. The bonus exceeds twice the sum of absolute selectable weights. |
| `URMOptimumFilter` | Equal-best product rule for a Cartesian join with an upper bound and attained child maxima, plus root filtering given cancellation within each matching fiber. |
| `URMUnrank` | Exact counts under required and allowed sets give a bijection between valid indices and members of the conditioned family. Uniform indices therefore suffice for uniform sampling. |

With Lean 4.35.0 the successor used the predecessor's unchanged import
artifacts and freshly compiled all six files at trust zero. Each passed
individual kernel replay from imports. All 22 theorem axiom queries
used only subsets of `propext`, `Classical.choice`, `Quot.sound`.
The six files contain no proof placeholders, native decision calls or
custom axioms. All six unchanged Python comparisons passed again with
the observations below. They test the Python algorithms independently.
Two cached Tectonic renders agreed on the 10-page PDF, SHA-256
`c95ae262eba4dd19d22cac9f0a33f98e33f6c1d5a5f14f88979a72b8d5474e80`.

For reproduction, build `MathProofs.URMTreewidth.Mandatory` in the
Lean project. The updated dossier driver lists the module order.
For trust-zero checking use `lean --trust=0 -R ROOT -o OUT/NAME.olean ROOT/NAME.lean`
with OUT first on the project Lean path, followed by `leanchecker NAME`
with the toolchain library on that path. Use the dossier as ROOT for
the five standalone modules and the Lean project for Mandatory with
its qualified module path. The successor checks used direct commands.

## Predecessor results at dd51c217a724

For a finite linearly ordered vertex type, simple graph, valid nice
decomposition and integer weights, the mask limits selectable edges while
preserving the ambient graph. Downward closure of URMs makes truncation
of negative weights sound for optimization. A solution of the natural
problem becomes a signed optimum after discarding unselectable and
nonpositive edges. This operation need not preserve the count of optima.

| Theorem in `URMTreewidth` | Scope |
|---|---|
| `signedWeight_le_optimizer` | Upper bound for every URM contained in the mask |
| `signedOptimizer_attained` | Attainment in that same mask |
| `recoverSigned_spec` | Computable optimal URM for any list of selectable edges |
| `recoveryWork_eq` | Initial solve plus one transition budget per entry, including repeats |
| `recoverSigned_optimal` | Global optimality when the list enumerates the introduced edges, and aggregate transition bound |

The exact bound is `(es.length + 1) * (td.nodeCount * dpStepBound t)`.
The work counter charges each probe for one tabulated DP. It does not
assert that evaluation of a recursive Lean expression memoizes subcalls.
The two new files contain six definitions and six theorems including the
private pruning invariant. The seven dossier files contain 35 theorem
or lemma declarations. The cohort existence implication still assumes
`KotzigProperty` in that encoding. The separate canonical optimizer proves
Kotzig internally. Prefix connectivity, one degree-two suppression,
order refinement, batch cancellation and signed interleaving in the
dossier are local results.

## Predecessor reproduction and checks

Lean 4.35.0, fresh project outputs with the pinned dependency cache.
Use the Lean project in `lean/` and build `MathProofs.URMTreewidth.Recover`
with trust zero. The dossier driver takes the path to that Lean project.
For the local audit the seven files were compiled separately at trust zero
with the same dependency path and the six Python programs were run with
bytecode writes disabled. All comparisons passed.

| Replay | Observations |
|---|---|
| Treewidth | 137 optimum comparisons |
| Kruskal | 4,113 endpoint graphs, 10,000 gluings |
| Boundary | 160 path-order comparisons |
| Signed count | 137 histograms, 113 unrank queries, 32 signed-optimum histograms, 62 optimum unrank queries |
| Signed Euler | 4,241 endpoint graphs, 250 path-order histograms |
| Signed join | 120 two-child histograms, 3,913 compatible merged orders |

All 17 canonical project modules including the umbrella and all seven
dossier modules compiled at trust zero. Both
`leanchecker --fresh MathProofs.URMTreewidth.Recover` and
`leanchecker --fresh MathProofs.URMTreewidth` exited successfully.
The latter replayed the complete import closure after a parallel
per-module attempt failed reading a standard-library file. Each dossier
module passed individual kernel replay from its imports.

The five new public theorem axiom queries and 20 dossier queries use only
subsets of `propext`, `Classical.choice`, `Quot.sound`. The nine proof
files have zero occurrences of `sorry`, `admit`, `native_decide` or
custom axiom declarations. Two cached Tectonic renders produced the same
10-page PDF, SHA-256
`95e4e5407753d8ec05b4a760e1168d7579f8dfa8558e4d2584621a58759917c0`.

## Remaining scope

The lift assumes a recorded sequence. Constructing that sequence from
arbitrary terminal forests, treating isolated components, proving the
size bound and deterministic canonical tie handling, connecting the
certificate to the chosen Kruskal execution, and proving full witness
correspondence for introduce vertex, introduce edge, forget and join
remain open. The canonical DP uses different boundary tables.

The signed cell decomposition, projection and cancellation for the
whole DP, transition compatibility and the exact conditioned count
oracle remain unverified. The bijection does not generate random bits.
Decomposition construction, end-to-end bit costs, linear backtracking
and ETH transfer also remain outside this proof. The external
lower bound and general-graph question are in
[Philip and Vågset, Table 1 and Section 5](https://arxiv.org/html/2603.05406v2#S5).
