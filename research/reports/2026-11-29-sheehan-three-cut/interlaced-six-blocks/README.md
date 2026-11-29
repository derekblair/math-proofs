# A second Hamilton cycle from interlaced terminal covers

**Computer-assisted structural theorem.** Let a simple 4-regular graph have a red Hamilton cycle and three odd green complementary cycles. Suppose the red color blocks occur in cyclic order A,C,B,A,C,B, each nonempty. For each of the colors A and B, suppose its two red blocks are exactly the two parity classes of some consecutive cyclic numbering of that green cycle. If the two half-lengths m_A=(|A|−1)/2 and m_B=(|B|−1)/2 lie in [2,11], a **single** exposure fiber already has a second Hamilton cycle through a prescribed red crossing chosen below. There is no bound on the length of the third color C.

The local lemma underneath the result is that for m=2,…,11 two disjoint m-vertex paths with an arbitrary perfect matching between them have a second spanning cover by two paths with the same four endpoint vertices. The matching does not have to be planar, monotone or preserve a terminal pairing. The arbitrary-m version is not proved.

## Local exact check

Select a nonempty subset S of the green matching edges. To preserve degree one at the four terminals and degree two everywhere else, the deleted red edges on each rail must form a matching on precisely the active endpoints of S. The induced red subgraph on those endpoints is a disjoint union of intervals. An interval has a perfect matching exactly when its order is even, and the perfect matching of a path is unique (the first vertex forces its only edge). Thus for each S there is at most one candidate. It is a valid cover precisely when it has no closed components, since there are exactly four degree-one vertices.

The C++ census enumerates every matching permutation and all valid active-run masks until it sees a nonreference cover; it checks connectivity by a disjoint-set forest after deletions and insertions. The terminal `path-covers-through11.txt` accounts for 43,954,712 matching permutations over the ten tested rail lengths, without a miss. The independent Python replay enumerates actual complete paths through all bipartitions of the interior vertices rather than green subsets, and agrees on all 152 matchings through m=5. `six-block-census.cpp` also independently tests the interlaced compressed red construction through m_A,m_B≤6.

## Lift to the full red cycle

In each of A and B expose the right endpoint of its longer parity block. In A this endpoint u is followed in the red cycle by a color C vertex v; use crossing uv, and expose v in C. In B write z for the selected endpoint. The green near-perfect matching on either A or B after its exposure pairs the remaining vertices of opposite parity: both classes now have equal cardinality, and the only same-parity edge in the original odd cycle was between two vertices of the larger parity class. Including such an edge would leave impossible unequal counts for the other cross-parity pairs. The two matched red rails in each color therefore have equal length m; the red neighbor edge into the exposed endpoint remains fixed as part of the exterior.

Each color separately changes to a nonreference cover on its two rails. If this alone leaves the entire cyclic traversal connected, it already gives the alternate. Otherwise it has the unique splitting terminal pairing. Apply both changes if both alone split. The abstract outside edges on the four alternating rail blocks pair right-to-next-left. On the resulting eight terminals, with row and column each ordered as original, straight cross, twisted cross, the exact connectivity table is
    [yes yes  no]
    [yes  no yes]
    [no  yes yes]
so two splitting switches together reconnect. The Lean file directly evaluates this table. Every unchanged red segment is still present, guaranteeing exact extension back to the full graph, and every green edge used belongs to the one chosen exposure fiber. In particular the protected red crossing uv is preserved. The third green matching is not needed for the alternate.

## Why fixed-size local switches cannot settle the full lemma

The separate [oscillating family](OSCILLATING-LOWER-BOUND.md) gives exactly two terminal covers at every even rail size m, with its single alternate requiring all m matching edges. This is a written proof not dependent on the finite census: any proper admissible mask seals a wholly nonterminal subtour, and the full mask is an acyclic two-path cover. The independent replay verifies the family through m=20 and illustrates why a parity-only criterion on the three cover counts cannot settle general existence (all eight parity triples already occur at m=7).

Reproduce with `g++ -O3 -std=c++20 two-path-cover-census.cpp -o census && ./census 11`, `python3 independent-path-covers.py`, and `python3 two-rail-signature.py`. Run `lake env lean SixBlockPairings.lean` for the finite terminal table. The structural graph argument and full census have not been formalized in Lean. Interactive Gemini 4 Neon xhigh supplied the initial interlacing direction; the exact local model, mixed sizes and oscillating lower bound were independently established. No priority, arbitrary-m assertion, or unrestricted Sheehan result is claimed.
