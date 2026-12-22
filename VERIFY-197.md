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

## What the proof establishes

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

## Reproduction and checks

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

The explicit compressed-forest lift, deterministic recompression and
correspondence of the four forest transitions to full witnesses remain
written arguments. The canonical DP uses different boundary tables.
No Lean theorem here implements the signed optimum counting filter,
conditioned unranking or sampling. The mask cannot enforce mandatory
edges. Decomposition construction, bit costs, the linear-time backpointer
version and the ETH lower bound remain outside this proof. The external
lower bound and general-graph question are in
[Philip and Vågset, Table 1 and Section 5](https://arxiv.org/html/2603.05406v2#S5).
