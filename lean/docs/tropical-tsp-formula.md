# Directed TSP in fixed min-plus trees

[Preprint](../../preprints/tropical-tsp-formula/paper.pdf) · [Verification](../../VERIFY-180.md) · [Library](../MathProofs/TropicalTSP.lean) · [Audit](../TropicalTSPAudit.lean)

Import `MathProofs.TropicalTSP`. The namespace is `TSP`. A finite vertex type supplies all labels. Each variable reads one ordered pair of distinct labels. The full tree is fixed before seeing the input.

## Public theorems

- `cycle s hd` proves `Exact (tours s) (Fintype.card V)` under $2\le |V|$. Choosing $s$ fixes where a tour is written down.
- `path s t h` proves `Exact (paths s t) (Fintype.card V - 1)` under $s\ne t$. The empty set of internal vertices gives the one-arc base case.
- `growth` gives $H(d)=4^d 2^{(\log_2 d)^2/4+E(d)}$ with $E=O(\log_2 d)$. The explicit `errorTerm` satisfies `log_bound` for every $d>0$.
- `no_subfour` gives a threshold uniform over every instance satisfying `Exact P d`. For any fixed $C$ and $0\le b<4$, all correct trees beyond this threshold have more than $C b^d$ variable occurrences. Supply `cycle` or `path` to specialize it.

The four fields of [`Exact`](../MathProofs/TropicalTSP/Exact.lean) separate the witnesses from the lower bounds. `attain` and `size` exhibit constant-free trees correct for all real weights. `bound` and `minimal` apply to any tree satisfying one of the disjuncts in `Correct`, including trees with arbitrary real constants. `Optimal` asserts that some legal arc multiset has the returned value and every legal multiset costs at least that much. Each variable occurrence counts once even if another occurrence reads the same arc. Lower bounds on internal gates count both types together.

## Proof by section

| Paper | Lean file | Key statements |
|---|---|---|
| 1 | [Formula](../MathProofs/TropicalTSP/Formula.lean) | `Tree`, `Tree.eval`, `Tree.cost`, `Tree.gate_count`, `Tree.live` define binary trees, prices and live supports. |
| 1–2 | [Recurrence](../MathProofs/TropicalTSP/Recurrence.lean) | `split_eq` gives an attaining proper split, `split_le` the bound for every split. `H_split`, `H_le` and `leaf_cost` specialize to the variable objective. The zero index is unused. |
| 2 | [Routes](../MathProofs/TropicalTSP/Routes.lean) | `routes` enumerates permutations, `routes_uniform` proves size and distinctness, and `routes_card` counts them by recovery from outgoing arcs. |
| 2 | [Split](../MathProofs/TropicalTSP/Split.lean) · [Construct](../MathProofs/TropicalTSP/Construct.lean) | `cuts_card` and `decomposition` identify the union over pivots and left sets. `alternatives` builds a binary minimum. `construct` attains the shifted cost. |
| 3 | [Extract](../MathProofs/TropicalTSP/Extract.lean) | `Tree.tangent`, `Tree.unchanged`, `Tree.degree` and `Tree.extract` prove exact support recovery at the uniform middle weight. |
| 3–4 | [Exact](../MathProofs/TropicalTSP/Exact.lean) | `metric_weights` normalizes the diagonal and verifies all triangle inequalities. `Tree.diag` and `test_domain` transfer correctness. `exact_routes` combines the upper and lower bounds. |
| 4 | [Capacity](../MathProofs/TropicalTSP/Capacity.lean) | `pinned` fixes the first symbol in reverse traversal order. `capacity` injects the remaining lists into permutations of a fixed tail using `decode` from Routes. |
| 4 | [Density](../MathProofs/TropicalTSP/Density.lean) | `weighted_product` includes negative offsets. `Tree.subtree` clears factorial denominators in the shifted density induction. `Tree.lower` uses full root density. |
| 5 | [Binomial](../MathProofs/TropicalTSP/Binomial.lean) · [Children](../MathProofs/TropicalTSP/Children.lean) | `J_lower` and `J_upper` yield `large_child` and `balanced_child`. |
| 6 | [Dyadic](../MathProofs/TropicalTSP/Dyadic.lean) · [Growth](../MathProofs/TropicalTSP/Growth.lean) | `dyadic_lower` and `dyadic_upper` give `log_bound`, `growth` and `eventually_four`. The aggregate proves `no_subfour`. |

The original [standalone file](../../research/reports/2026-11-29-tropical-tsp-formula/TropicalTSPFormula.lean) contains six auxiliary results. The library has no dependency on that file or on the numerical replay in the dossier.
