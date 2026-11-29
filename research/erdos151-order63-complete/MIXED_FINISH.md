# Finishing proof at order 63: the mixed 2/3/4 case

The companion PROOF.md reduces any hypothetical K4-free counterexample
of order 63 with H(63)=13 to an edge-minimal triangle-Ramsey core F
having **all three** edge codegrees 2,3,4. Ambient F-edge codegrees
are at most four; any ambient-codegree-four edge has both endpoints
ambient degree 12 and F-degree at most 10. F-degree on the support
is at least eight. This supplement closes the remaining mixed case
using an exact finite census of small F-links and a global deficit
argument. As usual, the already-completed H≤12 band is separate;
nothing asserts the precise value of H(63).

## 1. Safe link deletion tests

At root b, the F-link W is triangle-free. At each link vertex x
mark its degree in W, equivalently F-codegree of bx, as low (2),
middle (3), or high (4). A high mark's incident link edges agree
between F and G because edge bx already has four F-common neighbors
and the ambient codegree of F-edge bx is at most four.

Use b and two selected leaves of an ambient-independent subset
J of W as anchors. At a leaf with ambient codegree d relative to
b, keep b and an independent pair from its F-neighbors outside
b and their common ambient neighborhood: at least 7−d≥3
candidates whenever d≤4. The nominal deletion cost is
`37−|J|−(d_1+2)−(d_2+2)`, with the possibility of saving more.
Since 41 remaining suffices for free10 by the H≤12 band and
[Angeltveit's published R(3,10)≤41](https://doi.org/10.37236/12936),
a cost at most 22 is a contradiction. The marks give guaranteed
scores 4,5,6 because F-codegrees are lower bounds for the
ambient ones. Consequently a link appearing in a counterexample
passes both filters:

- No nonadjacent pair of high marks admits a third vertex
  F-nonadjacent to both: the three are ambient independent,
  since each pair touches a high mark, and the high leaves have
  score 6+6, enough with |J|=3.
- No independent four-set with top two scores summing to at
  least 11 is ambient-safe in this sense: each pair is an
  F-nonedge and either touches a high mark or shares an
  F-link neighbor. Such a pair is also an ambient nonedge:
  for the shared-neighbor case, adding the pair gives an
  ambient K4 with that neighbor and b. Hence the four-set
  would be ambient independent and two best leaves suffice.

A separate overlap test is needed only for middle-middle
pairs of common neighbors of a codegree-four F-edge bv.
The four common F-neighbors X are an ambient-independent J
of size four. If two middle marks a,c of W_b in X share some
further F-neighbor z in the F-link at v (other than b),
then we can obtain D≤22. If either wing ba or bc has ambient
codegree four the nominal cost is already at most 22.
Otherwise both ambient wing codegrees are three. Then z
is outside N_G(b): it is outside N_F(b), since z is adjacent
to v and to a,c so cannot lie in independent X. If it were
ambient adjacent to b it would add a fourth ambient common
neighbor of ba, contrary to the current case. Thus z lies
outside the center's deletion block, and both leaf deletion
blocks can include z: each has ≥4 F candidates before
excluding z, and each can keep an independent pair from
the ≥3 remaining candidates. So the nominal cost of 23
drops to 22. **The overlap test is only applied to pairs
of middle marks**, not to high+low pairs.

## 2. Exact local enumeration and the global charge

Every center link with a high mark has order 8, 9, or 10,
because its center belongs to an F-edge of ambient codegree
four. The exact census at those orders runs
`geng -qtd2D4 n` for each n, no restriction on edge counts:
this is the unlabeled triangle-free simple graph generator
of [nauty](https://pallini.di.uniroma1.it/). The parser checks
sizes, degrees and triangle-freeness of every decoded graph;
it excludes graphs only by the two safe local tests above.
Respective generated counts are 71, 305, 1853; surviving
admissible counts are 44, 122, 392.

Let L_b and H_b be the number of low and high marks at b.
Call a link high mark rich if it has at least three low
neighbors in the link. The program verifies the exact facts:
1. Only two admissible link types have negative deficit
   L_b−H_b<0. Both have order nine, no low marks, eight
   middle and one high, and deficit −1.
2. At orders nine and ten every admissible link with any
   rich high mark has deficit L_b−H_b strictly greater
   than its number of rich marks.

Suppose a positive-surplus vertex b of type (1) exists.
Charge one unit to the opposite endpoint v of its unique
high edge. All four common neighbors are middle in b's
link. By the overlap test, their four non-b neighbor sets
in the F-link at v are pairwise disjoint. Each is nonempty
(minimum F-codegree two), and all lie outside the four
common vertices and b. So d_F(v)≥9 and there are at most
d_F(v)−5≤5 slots for four sets. At least three of those
sets must be singletons, meaning original link degree two.
Thus the high mark b in v's link is rich. Each charge to
a vertex uses a distinct rich mark there. By (2), every
receiver's deficit strictly exceeds its incoming charges.
Other nonpositive-surplus vertices contribute nonnegative
deficit, while the transferring vertices contribute −1
each. If any transfer occurs, the summed deficit ∑(L_b−H_b)
is positive, contrary to Seymour's T(F)≥e(F): summing link
marks counts each F-edge twice and the average codegree
is at least three. Thus transfers do not occur. Now every
deficit is nonnegative, so every one is zero by Seymour.

## 3. Exact four-common-vertex coupling and contradiction

The census yields 10 admissible balanced marked objects
(link graph, chosen high mark), counting all high vertices
of each graph6 representative individually. Every one of
these has only middle and low neighbors at its chosen high
mark; this is explicitly asserted before the coupling test.

For each unordered pair of these marked objects, map the
four common vertices at the first endpoint to the four
common vertices at the other endpoint by **all** 24
bijections. For each matching reject only when two common
middle marks at either endpoint have intersecting non-root
neighbor sets in the other endpoint's link. This is exactly
the overlap test above, applied in each direction, with no
prescribed cyclic order or hidden identifications. The
1320 labeled matchings leave three marked-object pairs;
both endpoints always have the same eight-vertex link
graph, graph6 string `` G?rF`w `` (its interior grave accent
is a literal character of the string).
In this graph there are 2 low, 4 middle, and 2 high marks.
The two low marks are nonadjacent. Each high mark has
2 low and 2 middle neighbors, and within its four common
vertices the non-root neighbor sets intersect exactly for
pairs of the same type. These literal facts are checked.

In any surviving matching there is exactly one common
vertex x which is low in both links (also checked, and
follows since either endpoint's two middle marks must
map to one low and one middle). Thus bx and vx are
both F-codegree two. In the F-link at x the low marks b
and v are adjacent, since bv is an F-edge. As its
deficit is zero and it has low marks, x must have some
high mark as well. Applying the verified pairing
classification to any incident high edge at x forces
x's link to be the same eight-vertex graph, where the
two low marks are nonadjacent. Contradiction.

This eliminates every mixed core. Combined with the
companion exact-cubic/≥5 analysis and the standard outer
degree/colorable branches, it proves the K4-free inequality
at order 63 whenever H(63)≤13. It uses published numerical
Ramsey results, the credited Wagner census, and the audited
finite n≤10 link census; it is not end-to-end Lean.

Replay: `python3 certify_mixed.py /path/to/geng | diff -u MIXED.log -`.
The Wagner companion replay is documented in PROOF.md.
