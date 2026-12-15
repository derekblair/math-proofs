# Erdős #151 at H = 13

[Paper](../../preprints/erdos151-h13/paper.pdf) · [Verification](../../VERIFY-179.md) · [Formal statement](../MathProofs/Erdos151/Main.lean)

**Conditional.** Import `MathProofs.Erdos151.Main`. All declarations below are in `Erdos151`. The headline of PR #179 would follow if one could remove the last argument of `conditional_bound`.

## Statement

A finite simple graph on vertex type `V` has order `Fintype.card V`. In [Graph](../MathProofs/Erdos151/Graph.lean), `Forces V k` says that every triangle-free graph on those vertices has an independent set of at least k vertices. Thus `H13 V` is `Forces V 13 ∧ ¬ Forces V 14`. Only the first conjunct is used. This expresses the [pinned convention for H](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/README.md) without requiring a particular numbering of vertices.

A transversal hits every clique of cardinality at least two that admits no additional common neighbor. The extension test in `Transversal` is equivalent to inclusion-maximality because any vertex of a larger clique outside the given one would be such a neighbor. Isolated vertices are allowed. `Lone G x y` always refers to the original host. In particular an edge whose triangles have been removed need not be lone.

## Formal proof map

1. [Graph](../MathProofs/Erdos151/Graph.lean) proves `neighborhood_free`, `transversal_of_free`, `transversal_bound` and `glue`. For disjoint anchors A and residual R, `Legal` checks every retained neighbor, including other anchors. No retained edge at an anchor may be lone and each retained neighborhood must be independent.
2. [Colors](../MathProofs/Erdos151/Colors.lean) represents a good coloring by two triangle-free subgraphs partitioning the host edges on R. In `augment` every original lone edge is added to the chosen color. Theorems `augmented_triangleFree` and `free_of_independent` prove the coloring transfer. For the residual argument, `degree_lower` extends a k-set of nonneighbors by the vertex itself. `combined_degree` proves the exact sum from the union and intersection of the two augmented neighborhoods. These yield `protected_residual`, specialized as `residual48` and `residual34`.
3. [Mixed](../MathProofs/Erdos151/Mixed.lean) computes the deficit D at b as the number of incident core edges of codegree two minus those of codegree four. `deficit_eq` relates D to the directed sum of 3 minus codegree. `charge_conservation` sums the actual routing matrix in both orders. `links_balanced` uses the global mean and local capacity to prove D = 0 everywhere. `no_balanced_high` then uses mark symmetry and the two clauses of `PairingRule` to exclude any high edge.
4. [Main](../MathProofs/Erdos151/Main.lean) proves existence of a minimal core by the well-founded strict order on finite graphs. `route_free` and `plan_free` combine the seven possible residual sizes with gluing. `mixed_impossible` discharges the last order-63 contradiction. `free_thirteen` uses the high-degree and good-coloring branches directly and requests additional data only in the remaining case. `conditional_bound` takes the complement.

The precise gap is `Bounded G → ∀ F, Core G F → Inputs G F` under the headline assumptions. The [field-by-field ledger](../../VERIFY-179.md#remaining-hypotheses) distinguishes the local Ramsey and transfer inputs from the case constructions. No finite checker output is imported by Lean.
