# Local degree spread for the triangle case of Caccetta–Häggkvist

[Paper](../../preprints/caccetta-haggkvist-local/paper.pdf) · [Verification report](../../VERIFY-175.md) · [Entry point](../MathProofs/CHLocal/Main.lean)

The declarations are in `CHLocal.Digraph`. Import `MathProofs.CHLocal.Main` for the entire proof.

## Hypotheses and statistics

A `Digraph V` has an asymmetric arc relation. This excludes loops and opposite arcs, and allows missing pairs. `TriangleFree` excludes cyclic triples. Theorem `counterexample_iff` identifies `Counterexample` with nonemptiness, triangle freedom and $n\le3\delta$. The hypothesis `Smallest` compares the order with **every** finite counterexample. No regularity or saturation property is imposed on the comparison graphs.

| Notation | Lean | Meaning |
| --- | --- | --- |
| $n,M$ | `order`, `arcs` | Number of vertices and sum of outdegrees |
| $a_v,b_v,\delta$ | `outDegree`, `inDegree`, `delta` | The two degrees and the minimum outdegree |
| $c_{vu},m_v$ | `common`, `localMin` | Common successors and the minimum over $u\in N^+(v)$ |
| $R$ | `spread` | Sum of $c_{vu}-m_v$ over arcs |
| $P$ | `singles` | Unordered triples inducing exactly one arc |
| $T$ | `transitive` | Transitive triples ordered by source, middle and sink |
| $B$ | `required` | Right side of inequality (1) |
| $3R-B$ | `slack` | The sum in (4), for directed-triangle-free graphs |

Counts are cast to integers before subtraction. The definition `minimumOn` takes value zero on an empty set. `out_nonempty` ensures that this default is never needed inside a counterexample.

## Proof map

1. [Graph](../MathProofs/CHLocal/Graph.lean) proves `induced_degree` by a vertex bijection. `smaller` uses the missing loop at $v$, and `descend` gives all the counterexample hypotheses for the induced graph when $3m_v\ge a_v$. Hence `local_bound` proves $3m_v\le a_v-1$ in a smallest counterexample.
2. [Triples](../MathProofs/CHLocal/Triples.lean) proves `singles_eq_card`. Forgetting the order of the arc endpoints and isolated vertex is a bijection onto three-element sets containing a unique arc.
3. [Count](../MathProofs/CHLocal/Count.lean) proves `goodman`. On all ordered triples it expands the product of two adjacency indicators. Triangle freedom kills the cyclic product. The other three products are equal after summation by permutation of the variables.
4. [Spread](../MathProofs/CHLocal/Spread.lean) proves `spread_identity` using only triangle freedom. `descent_test` produces a smaller induced counterexample when the bound fails. `minimum_spread` states the full inequality, `spread_pos` gives strict positivity and `nonuniform_internal` gives actual vertices with different internal degrees.
5. [Main](../MathProofs/CHLocal/Main.lean) specializes the bound to constant outdegree $d$. The integer quotient $(d-1)/3$ in `regular_floor` is the floor. If $3\mid d$, this estimate forces $R\ge M$. By `narrow_spread`, all local ranges at most one would imply $R<M$. The theorem `regular_gap_two` extracts a pair witnessing the larger range.

The smallest-order assumption is essential to the argument. All conclusions about a minimum counterexample are implications. No theorem here asserts existence or nonexistence of such a graph.
