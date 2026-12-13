# Exact rooted traces after sparse graph edits

[Paper](../../preprints/sparse-edit-rooted-traces/paper.pdf) · [TeX](../../preprints/sparse-edit-rooted-traces/paper.tex) · [Import](../MathProofs/SparseEditRootedTraces.lean) · [Verification](../../VERIFY-156.md)

All declarations below use the namespace `SparseEdit`. Import `MathProofs.SparseEditRootedTraces` with Lean 4.35.0 and the repository manifest.

## Reading a result

A graph on a finite ordered type `V` is a finite set of increasing pairs. `Simple` enforces the convention. `adj G x` denotes the neighbor list as a set. The label order serves only to represent unordered edges and select representatives. Use any input label `r` as reference. A hypothesis `Transitive B` says that for any two labels a permutation preserving adjacency in the hidden graph carries one to the other. The algorithm never takes such a permutation or `B` as input.

`Result G r H d k M t P L visits bs` packages the following facts about the proposed restoration list `bs` produced from `G`.

* `exactCounts` gives equality of the whole array with `actual G H`. Its second index is `u : Fin H` for positive length `u.val + 1`. The list in `(run G r H bs).2` is the log of observed-graph probes.
* `Result.output` identifies each output with the cardinality of `vertexWords`. By `vertexWords_iff`, a word is an ordinary list of that length beginning at the given vertex. Append its first two symbols cyclically and check adjacency and the exclusion of a reversal on each consecutive triple. No division by a period occurs.
* `candidates`, `edits` and `probes` bound the number of candidates, the symmetric difference of every candidate from `G` and the number of inspected vertices. `cost` and `screen` bound the corresponding arithmetic schedule and front pass. `words` bounds signed proposal magnitudes even on false candidates.
* `bits` bounds the indexed record charge by $n(1+\lfloor\log_2 n\rfloor)^6$ times `rate d k M P t L` when $H\le L(1+\lfloor\log_2 n\rfloor)$. `uniform_gain` proves the uniform little-o statement. Given any integer $A$, one threshold $N$ works simultaneously for all label types, graphs and horizons with these parameter bounds, giving $A\cdot\mathrm{bill}<n^2$ for $n\ge N$.

For mixed edits write $i=|G\setminus B|$ and $j=|B\setminus G|$. `I` and `J` denote upper bounds. The subquadratic conclusion fixes the degree bound, edit bounds, short threshold and `L`. The finite formulas keep the dependence on these parameters.

| Promise | With exact counts | With upper bounds only |
| --- | --- | --- |
| All edits have one sign | `pure_trace` | `pure_fast` also handles unknown sign |
| Both insertion ends differ from the strict majority short profile of the base | `modal_trace`, `modal_fast` | `bounded_modal` |
| Every insertion has a short observed cycle, base girth above threshold | `dependent_trace`, `dependent_fast` | `bounded_dependent` |
| Every insertion has a witness using only retained edges besides itself | `independent_trace`, `independent_fast` | `bounded_independent` |

For the independent row the same base girth promise holds. The dependent method with zero insertions is pure deletion. `bounded_dependent` includes this case directly. Degree, adjacency and all witness tests are evaluated on the input or on a trial graph. The latent facts occur in the hypotheses, never as a supplied shortlist, a correct profile oracle or a cost assumption.

## Proof dependencies

The arrows from the sparse arithmetic and search arguments meet in [Headline](../MathProofs/SparseEditRootedTraces/Headline.lean). [Results](../MathProofs/SparseEditRootedTraces/Results.lean) and [Budgets](../MathProofs/SparseEditRootedTraces/Budgets.lean) give the uniform conclusions.

| Module | What it proves |
| --- | --- |
| [Walks](../MathProofs/SparseEditRootedTraces/Walks.lean), [VertexWords](../MathProofs/SparseEditRootedTraces/VertexWords.lean) | Padding, invariance under relabeling, and the bijection with legal vertex lists |
| [Split](../MathProofs/SparseEditRootedTraces/Split.lean) | Reversal, midpoint contraction and the $D^r$ bound on the number of emitted frontier records |
| [Update](../MathProofs/SparseEditRootedTraces/Update.lean) | A sparse telescoping formula valid for every pair of graphs and exact prediction for a transitive candidate |
| [Tournament](../MathProofs/SparseEditRootedTraces/Tournament.lean) | A correct proposal survives every match, with at most one vertex inspected per match |
| [Recovery](../MathProofs/SparseEditRootedTraces/Recovery.lean), [Mixed](../MathProofs/SparseEditRootedTraces/Mixed.lean) | Coverage by degree completions and propagation of the edit bounds through mixed trials |
| [Modal](../MathProofs/SparseEditRootedTraces/Modal.lean), [Locality](../MathProofs/SparseEditRootedTraces/Locality.lean) | Majority cancellation and a bound on the observable shortlist using balls in the observed graph alone |
| [Balls](../MathProofs/SparseEditRootedTraces/Balls.lean), [Detours](../MathProofs/SparseEditRootedTraces/Detours.lean), [Cycles](../MathProofs/SparseEditRootedTraces/Cycles.lean) | Pruning reversals, meeting of half balls, a recovered hitting set and equivalence to simple path closures |
| [Witness](../MathProofs/SparseEditRootedTraces/Witness.lean), [Independent](../MathProofs/SparseEditRootedTraces/Independent.lean) | Anchored and recursive searches, their sizes and inclusion of the true insertion set |
| [Tables](../MathProofs/SparseEditRootedTraces/Tables.lean), [Schedule](../MathProofs/SparseEditRootedTraces/Schedule.lean), [Lookups](../MathProofs/SparseEditRootedTraces/Lookups.lean) | Actual table domains, agreement with walk powers and bounds for the two tables, slots, scans and queries |
| [Words](../MathProofs/SparseEditRootedTraces/Words.lean), [Screen](../MathProofs/SparseEditRootedTraces/Screen.lean), [Complexity](../MathProofs/SparseEditRootedTraces/Complexity.lean) | Signed magnitudes, visit counts, bit charges and a discrete proof that logarithmic powers are dominated by $n$ |

## Interpreting time

`cells` and `slots` list the rectangular schedule domains. `plan` charges the maximum fan-in of each cell and arithmetic slot. `work` sums over actual proposals and the logged probes. `scan` and `treeVisits` count the reachable vertices at all search levels. `modalVisits` counts frontier occurrences and grouping traversals. `bill` combines these with a setup allowance and a fourth-power bit charge per indexed record. The implementation argument in Section 6 explains the use of sparse dictionaries, sharing and sorted lists.

The formal statements concern this finite schedule. The Lean definitions describe mathematical arrays and finite sets extensionally. Their VM evaluation time would depend on how those objects are represented and shared. No compilation-cost theorem, kernel timing claim, machine benchmark, or spectral family is required for the result.
