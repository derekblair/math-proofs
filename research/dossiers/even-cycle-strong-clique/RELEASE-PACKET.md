# Strong cliques without a prescribed even cycle

## One boundary family in two coordinate systems

**Count #171 and #185 once.** Here is a written isomorphism at
$d=2k-2$, $k\ge3$, using the actual zero-based indices in
[#171, OneChordFamily.Rel](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L103)
and [#185, STRC6.fkAdjOrd](https://github.com/derekblair/math-proofs/blob/9ab489ab73a57509dbcb0bba3cbeef01f373c80a/research/dossiers/strong-clique-c2k-free-delta-2k-2-Fk/lean/FkDisproof.lean).
The #171 draft head `b0e0d7db0f1429928c78d0f0be23f144e1a0ee4a` has the same
construction files as `d07694461fc06a40e417fdf09cc62a88ad5baa9c`.

| #171 vertex | #185 index | image (inclusive) |
|---|---:|---|
| A(0), A(1) | 0, 1 | W |
| B(j), 0 ≤ j < k−1 | 2+j | A = [2,k] |
| A(i), 2 ≤ i < 2k−2 | k−1+i | X = [k+1,3k−4] |
| L(false,p), 0 ≤ p < k−2 | 3k−3+p | [3k−3,4k−6] |
| L(true,p), 0 ≤ p < k−2 | 4k−5+p | [4k−5,5k−8] |

Each row maps bijectively onto its interval. Together they partition
$[0,5k-8]$. The complete A–B incidence in #171 maps onto precisely the
edges between W ∪ X and A in #185. The sole A–A edge maps to 01 and each
leaf maps to a private neighbor of its own hub. Both predicates reject
every other pair. This proves adjacency equivalence in both directions.
The identification concerns the boundary specialization only. #185 also
excludes all longer cycles there. The #148 family in Result D is a separate
entry and should not be confused with the name of the large side in #171.

## Editorial correction to Result A of #410

Write $B_k(d)=(2k-1)(d-k+1)$ and $f(k)=4k-2$ for $3\le k\le9$,
$\lfloor22k/5\rfloor-4$ for $k\ge10$. Replace “Sharp for every Δ ≥ 2k − 1”
with the following.

> The hairy clique realizes the proposed value for every d ≥ 2k−1.
> The general upper bound proves optimality for d ≥ f(k). For d ≥ f(k)+1
> equality determines the graph of the selected edges on their endpoints,
> up to isomorphism.

In particular, delete the isolates of the selected-edge graph before
asserting uniqueness. The ambient graph may have unused edges and
extraneous components. Even a disjoint extra edge preserves the cap,
cycle exclusion and the selected clique. The exact conclusion in
[KGLow.c2kfree_strongClique_unique_extremal](../strong-clique-c2k-free-general-k-4k-woodall-lean/lean/KGLow/StabilityUnique.lean#L182)
induces on the support **after** forming `fromEdgeSet C`.
