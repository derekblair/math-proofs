# One chord defeats the even-cycle strong-clique bound

[Paper](../../preprints/even-cycle-strong-clique/paper.pdf) · [Source](../../preprints/even-cycle-strong-clique/paper.tex) · [Verification](../../VERIFY-171.md) · [Dossier](../../research/dossiers/even-cycle-strong-clique/SINGLE-CHORD.md)

For every integer $k\ge3$, there is a finite simple graph $G$ with maximum degree $d=2k-2$, no cycle of length $2k$, and
$$\omega'_2(G)=|E(G)|=kd-1=(2k-1)(d-k+1)+(k-2).$$
This contradicts [Cames van Batenburg, Kang and Pirot, Conjecture 7](https://arxiv.org/html/1903.06087#S1). The same family attains the proposed expression at $d=2k-1$ and lies below it at $d\ge2k$. These comparisons only describe this construction.

```lean
import MathProofs.EvenCycleStrongClique.Main

#check OneChordFamily.boundary_counterexample
#check OneChordFamily.comparison
#check OneChordFamily.witness10_violates
#print axioms OneChordFamily.boundary_counterexample
```

## Reading the statement

The only parameter hypothesis of `boundary_counterexample` is `3 ≤ k`. It returns a finite vertex type, a Mathlib simple graph with decidable adjacency, and the following facts.

* `G.maxDegree` equals $2k-2$. A vertex on the small side attains the degree cap.
* There is no closed walk satisfying `Walk.IsCycle` and having length $2k$. This excludes ordinary cycles, including those with chords.
* `CCKP43.IsStrongCliqueSet G G.edgeFinset` holds, and `G.lineGraph.edist e f ≤ 2` for every two edges. Since the clique includes every edge, its cardinality equals the strong clique number.
* The theorem gives both exact expressions for `G.edgeFinset.card` and the strict violation. Evaluating the parametric result at $k=5$ yields 39 edges against a proposed cap of 36.

## Proof map

| File | Argument |
| --- | --- |
| [Cycle](../MathProofs/EvenCycleStrongClique/Cycle.lean) | `OneChordCycle.free_of_one_chord` counts cyclic edge positions. At most $2(k-1)$ can touch a set of $k-1$ vertices. A single exceptional edge cannot cover the two remaining positions of a simple cycle. |
| [Construction](../MathProofs/EvenCycleStrongClique/Construction.lean) | `OneChordFamily.graph` uses $K_{d,k-1}$, one edge inside the large side and $d-k$ leaves at each endpoint. `no_cycle_two_mul`, `degree_cap`, `degree_of_B` and `all_edges_strong` check the graph. `labels_injective` and `edge_has_label` give both directions of the edge count in `card_edges`. |
| [Main](../MathProofs/EvenCycleStrongClique/Main.lean) | `strong` and `line_distance` use the existing [strong-clique definitions and metric equivalence](../MathProofs/StrongCliqueMatching/Basic.lean). `boundary_size` and `boundary_counterexample` prove the exact excess. `comparison` expresses the difference as an additive identity in the natural numbers, avoiding truncated subtraction. |

The original dossier records an earlier standalone proof. The repository entry point above uses the current pin and the same family for the general statement and the concrete witness.
