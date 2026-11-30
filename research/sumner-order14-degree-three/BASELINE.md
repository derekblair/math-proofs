# Exact order-14 strict opposite-degree-three census and spine baseline

Define the eligible degree of a leaf-parent choice as the number of neighbors of the parent in the direction opposite to that chosen leaf edge. This packet counts classes for which the **maximum** among all leaf choices is exactly three. Graph classes are oriented isomorphism modulo simultaneous reversal of all arcs. Its numerical unavoidability evidence uses no lower-order Sumner conjecture.

In an eligible representative, reverse the whole orientation when necessary so that the flagged leaf edge points outward. Choose a multiset of exactly three inward rooted oriented branches with total size 13−s and a multiset of outward branches of size s−1 plus the selected outward singleton. The range is 1≤s≤10. A branch has order at most 10 in this generation: on the inward side reserve at least one vertex for each of the other two inward branches, and the residual outward side has size at most nine. This reconstructs every flagged tree; parity need not be checked.

For rooted oriented branches, the signed child multiset is a complete recursive canonical description. A separate exact coefficient recursion counts R_n of them: R_1=1 and R_n is the coefficient of z^(n−1) in the product over k<n of (1−z^k)^(-2R_k), expanding each coefficient as the integer number of size-j multisets of 2R_k child types. This agrees through order 10, where R_10=216,598.

To deduplicate entire trees it suffices to use the center(s) of the undirected tree, computed by iterated removal of all current leaves until one or two vertices remain. An oriented isomorphism leaves the undirected tree centers invariant as a set. At each of those roots the signed multiset recursion is a complete rooted oriented invariant; taking the lexicographic minimum over the centers and both global signs therefore gives a complete unrooted code modulo reversal. A code collision between canonical representatives is an actual rooted isomorphism after at most one reversal; restriction to centers does not create or lose an equivalence. This replaces computing all fourteen rooted signatures without assuming uniqueness of the witness parent. The test excludes any representative that has an eligible degree greater than three elsewhere, and deduplicates only afterward.

There are 1,078,332 raw flagged constructions, of which 46,740 are raw (not canonical) forms excluded for a larger degree. The number of distinct classes is 934,541. The inherited written directed-spine median-order certificate with proven branch bounds and optional finite recursion on smaller components supplies the following exact **upper-bound certificates**:

| Host size | Classes |
|---:|---:|
|18|1|
|19|636|
|20|5390|
|21|31689|
|22|101167|
|23|252377|
|24|279974|
|25|220448|
|26|30752|
|27|8093|
|28|3453|
|29|368|
|30|193|

Thus 891,682 classes have bound ≤25, 922,434 have bound ≤26, and 12,107 fall outside the 26 threshold with this particular method. These residual counts make no assertion of nonembedding or counterexamples. The independent higher-degree packet certifies 269,381 disjoint classes of maximum ≥4 at host size 25; adding is legitimate only when separately identifying which of these strict-three classes meet the particular threshold.

Trusted branch bounds and directed spine logic are the same as the prior exact connected-core lineage. In particular available inputs are Havet–Thomassé's path theorem, Céroi–Havet's three-/four-leaf bounds, [Ai–Lian](https://arxiv.org/html/2608.11667v1) Lemmas 2–3, Theorem 1 and Corollary 13, and [Dross–Havet](https://arxiv.org/html/1812.05167) few-leaf bound. Recursive use of the spine criterion now extends to order 10 but never recurses on a tree of the same order. No Lean claim.

Run `node --max-old-space-size=768 baseline-check.js` and `node rooted-count-check.js`. Node v24.22.3 was used. The former emits progress on stderr; its JSON is stdout. Baseline results are a distinct milestone from later connected-core trials.
