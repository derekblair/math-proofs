# Minimality couples low-degree components to the high-degree skeleton

These two structural arguments concern hypothetical minimal
Erdős–Gyárfás counterexamples. Neither proves that a counterexample
exists or rules out all counterexamples. The general near-density
argument uses the doubled graph of [Ducoffe–Dumitru, Lemma 3.5](https://arxiv.org/html/2609.28594v1).
The girth argument uses only deletions and therefore applies even in
classes that are not closed under the contractions in that paper.

## A multiplicative girth-sensitive bound

Let G be order-minimal and then size-minimal among counterexamples
in a class closed under deleting edges and vertices. Suppose its
girth is at least g≥4. Write L for its set of ℓ degree-three vertices
and H for its set of h vertices of degree at least four. If h=0
the claim is immediate; if h>0, every component C of G[L] has at
least g−1 vertices. Indeed delete C. The remaining graph is
nonempty (H remains), no surviving degree-three vertex loses a
neighbor, and minimality forces some high vertex x to have
remaining degree below three. At least two of its neighbors
were therefore in C. A shortest path in C between any such pair
forms a simple cycle together with the two edges to x; its length
is at least g−2, so it uses at least g−1 vertices of C.

The set H is independent: an edge between two high vertices could
be removed while preserving minimum degree three. For a component
C with cycle rank β_C=|E(C)|−|V(C)|+1, the number of edges from C to H
is exactly |V(C)|+2−2β_C by degree summation. Consequently, writing
c for the number of components and E for the total degree excess
of H above four, we obtain the exact identity and its consequences:
  4h+E = ℓ+2c−2∑β_C ≤ ℓ(1+2/(g−1))−2∑β_C,
  ℓ/(h+ℓ) ≥ 4(g−1)/(5g−3).

A triangle-free minimal counterexample has g≥5 and hence at least
8/11 of its vertices cubic. A minimal bipartite counterexample has
g≥6 and hence at least 20/27 cubic. Minimality in these two
statements is within the indicated class. Equality (when h>0)
requires every high vertex to have degree four and every low
component to be a tree on exactly g−1 vertices. Because each such
component contains the witness path from the proof, it is then
precisely a path. If g≥5, the witness high vertex is unique:
the two path endpoints are the only possible witnessing pair, and
two highs sharing that pair produce a C4.

## Contraction to a quotient with few defect edges

Now let G be a minimal counterexample among all finite simple graphs;
use the doubled graph M on H. Each vertex of L has at most two high
neighbors by vertex minimality (otherwise deleting it preserves
minimum degree). A vertex of type L2 has precisely one low neighbor
and corresponds to one edge of M. Call an edge between two such low
vertices an isolated pair. That pair is a whole component of G[L].
Its degree-four center property is [Bisch, Proposition 4](https://ajbisch.github.io/papers/two_thirds_Erdos.pdf); we recall the argument.
Deleting the pair, just as in the first proof, forces some high
vertex x to lose two neighbors and end up with degree at most two.
It has degree exactly four and is adjacent to both slots of the
pair. This high center is unique by absence of C4.

No center serves two pairs. Otherwise its four adjacent slots
correspond to four different M edges incident with x, with four
distinct other endpoints (two equal endpoints would give a C4).
Delete x and its four slots. Each other high loses at most one
neighbor, all surviving lows retain their neighbors, and at least
the four distinct high endpoints survive. This contradicts
minimality. Thus the centered triangles are vertex-disjoint.

Contract every centered triangle to a tile, keeping incoming port
labels. There are two original external edges at the high center
and one at each low slot. The resulting K is simple with minimum
degree at least three: an edge between distinct highs did not exist,
and each original tile slot could connect externally only to a high.
Two parallel tile-to-high or tile-to-tile edges would then be two M
edges with the same unordered endpoints, impossible by the C4
condition. An ordinary external low can touch at most one vertex of
any triangle, namely its center, so it creates no parallel edge
either. Each tile has degree four and the ordinary degrees are
unchanged. If there is at least one tile, minimality forces a
power-of-two cycle in K.

A quotient cycle of length k that traverses q tiles between
different original vertices of their contracted triangles lifts to
a cycle of **every** length from k+q through k+2q in G. Each of
these q traversals independently adds either one triangle edge or
two; the other traversals use the high center with no internal
edge. Since an input cycle is simple in K and the triangles are
disjoint, all resulting cycles are simple. In particular every
power-of-two cycle in K must have 1≤q<k/2: q=0 leaves length k,
and q≥k/2 gives length 2k.

Call a quotient edge good if it arises from a low slot's sole
external edge (an original slot--high edge);
call all other edges defects. Each tile owns exactly two different
good edges, one per slot, and each good edge has exactly one owner.
If u of the q active tiles in a cycle use just one slot (the other
port is at their high center), the cycle uses exactly 2q−u good
edges. Thus any dyadic cycle in K must use at least u+2 defect edges.

There is also an explicit global defect budget. Write δ=2h−|E(M)|,
s=ℓ−2h, and let ℓ_i count degree-three vertices with i high
neighbors. As in the accompanying density proof,
s=ℓ₀+E+δ and ℓ₁=E+2δ. At most 2ℓ₁+3ℓ₀ vertices of L2
have their one low neighbor outside L2. If P is the number of
centered pairs, then
  2P ≥ ℓ₂−2ℓ₁−3ℓ₀ = 2h−5δ−2E−3ℓ₀.
The number of defect edges in K is m−5P, where m=|E(G)|:
contraction drops three edges per tile and each tile owns two
additional good edges. Since 2m=3ℓ+4h+E, this gives
  m−5P ≤ 14δ+7E+9ℓ₀ ≤ 14s.

This reduces one global bottleneck to the interplay between
dyadic quotient cycles and a small marked defect set whenever
the original cubic count is near 2h. It does not show that a
quotient dyadic cycle avoiding the permitted obstruction exists.
The authored results are structural proofs and small literal
controls, not a Lean formalization or a priority assertion.
