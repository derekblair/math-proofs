# One anchor with five-vertex residual components

**Restricted theorem.** Every finite nonchain poset whose undirected Hasse graph becomes a union of components of order at most five after deleting one vertex has a 1/3–2/3 pair. This is **one branch** of vertex integrity six, with no bound on the total number of vertices. It does not cover all integrity-six splits, or the unrestricted conjecture.

## Structural reductions

Use the component of the Hasse graph containing the anchor. A detached nonchain component has at most five vertices and has a balanced pair by the [finite-order census](https://arxiv.org/abs/2607.23926). Uniform interleaving with independent components does not change the order probability of that pair. If every component is a chain but the whole poset is a nonchain, use [Zaguia's forest theorem](https://arxiv.org/abs/1610.00809).

Every attached component together with the anchor is a rooted poset of at most six vertices. Its induced Hasse arcs reconstruct the original anchor incidence and component arcs. A path between two such vertices cannot leave the local part and later reenter through the same sole anchor. This rules out spurious cover edges under restriction. Repeated rooted types give a component exchange fixing the anchor and hence an exact-half pair.

Generate all rooted types by adding a new last maximal vertex above any ideal of the prior naturally labeled poset. Every poset on at most six labels admits such a labeling and is generated. Compute the Hasse reduction, test each possible anchor, require connected residual vertices and an incidence of the anchor, then canonicalize over permutations fixing the anchor. An independent generator instead exhausts upper-triangular relation masks and tests transitivity. Both agree on the catalogue and audited outcomes (search-order differences can change the order of witness probes only).

Two incomparable local vertices with the same comparability to the anchor remain a very good pair, in Zaguia's sense, if they are already one on the local union: all added components contribute identical outside comparisons to both. The equality between their strict downsets (or upsets in the dual) and the two chain differences are unchanged. This is an existence certificate, not necessarily a claim about the order probability of that exact pair.

## Stronger exact filter: condition on anchor-prefix length

Take one or two of the attached components together with the anchor. For each possible number j of local labels preceding the anchor, let A_j count local linear extensions in that fiber and C_j count those with a particular pair in an indicated order. Suppose A_j ≤ 3C_j ≤ 2A_j for every j. Then that pair remains balanced after any other components are attached, even if it includes the anchor.

To see this, fix an extension on the other components together with the anchor. Every full extension restricting to that order is obtained by separately interleaving the two words before and after the anchor. There are no other cross constraints because any path between distinct components passes through the anchor. If the fixed other order has k labels before the anchor and N−k after, and the local part has M nonanchor labels, then an order in the jth local fiber has exactly
    choose(j+k, j) * choose(M-j+N-k, M-j)
extensions as a shuffle of those two fixed orders. The multiplier depends on j and the fixed exterior order but not on the order within the local fiber. Sum the two inequalities with these nonnegative multipliers. This is purely discrete and applies to any number of fixed anchors by replacing prefix length with the full gap-size vector and fixing an anchor order.

## Exact census and Lean boundary

| Residual size | Rooted types | After stable very-good test | After single-type prefix test |
|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 |
| 2 | 4 | 4 | 4 |
| 3 | 19 | 11 | 11 |
| 4 | 107 | 32 | 32 |
| 5 | 780 | 110 | 104 |

On the remaining 153 types, the stable very-good and local fiber tests exclude 6,357 and another 4,227 pairs respectively. The remaining graph has 1,369 compatible subsets, by sizes 0–4: 1, 153, 1,044, 166, 5. After assembly 1,325 have a global very good pair, 36 are chains, and there are eight terminal exact-count cases of orders 11, 14 and 16. The largest assembled candidate has 21 vertices. In every terminal the witness is the anchor compared with one of the first component's labels.

The JavaScript code checks the eight counts twice: by anchored component convolution and by direct global ideal DP for both numerator and denominator. The Lean module separately enumerates each local order and recomputes the exact anchored shuffles and interval membership for all eight supplied fixtures using kernel reduction. It does not formalize the completeness of the catalogue, the pruning proof, or the whole theorem. The larger one-anchor argument does not change the scope of the main integrity-five proof.

Run node balance-one-anchor-residual-five-replay.js and node direct-enumeration.js. In a Lean 4.34.1/Mathlib workspace, run lake env lean on OneAnchorSixTerminal.lean. The latest indexed check found no matching one-anchor/five-label theorem; direct Google results were unavailable. No priority claim.
