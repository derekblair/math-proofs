# Collective payment for extremal clean annular P1 blocks

Work with the third core of an original simple cubic polyhedral graph
on the projective plane avoiding cycles of lengths 4, 8, 16, 32 and 64.
Use the preceding port intervals, A/B-quad facts and P2--P9 tariff.
This theorem excludes the following controlled subclass:
* There is no P0 pentagon.
* Every connected component of the dual P1 graph is a single marked
  block of size r=2 or r=3, all sharing their unique first-round
  marked vertex. In particular distinct blocks have no P1 adjacency.
* Each block has a clean annular ring: the six faces outside the
  block along its boundary are distinct, meet the block exactly
  along the designated consecutive boundary arcs described below,
  and intersect one another exactly in the consecutive cyclic
  shared edges of the exterior ring. No further overlap is allowed.
* Each ring has exactly r outside faces of core degree at least eight.

Here clean annular is a condition on the ring, not an assumption that
each constituent P1 is clean as a dual vertex. There is no claim for
all P1 blocks, for rings with more high faces, or for general cubic
maps with facial triangles.

## Distinct donors and their exact degrees

A two-face block shares the edge from its mark x to an ordinary
vertex y. Its boundary is an octagon, with x and y opposite. The
outside faces at x and y each meet it along the two consecutive
boundary edges there (double arcs). The four remaining boundary
edges are single arcs. At the x double arc the outside face is not
P1, because the block is maximal. At the y double arc and at each
single arc the adjacency is through ordinary endpoints. The third
face across the two edges at x and the analogous third face at y
are compelled by cubicity. The two local P1s and that third face
also have a simple three-face boundary. Combining these constraints
and the exact pairwise tables, any degree-at-most-seven x donor
is one of O^3 M^3, O^5 M^2, or O^3 M S_long^3, while elsewhere
a low face is A, P1, ordinary6, or ordinary7 (P0 is excluded).
No double-arc A can occur in a clean ring: its two outer shoulders
would coincide, making its two nonconsecutive rim neighbors intersect.

For three P1s around their common mark, their shared mark is
internal and the boundary is an ordinary nonagon. Each of its
three tripod tips is the endpoint of a shared edge from the
mark and lies on a double arc with one outside face. Between them
are three single arcs, one per P1. Every low outside face is then
A/P1/ordinary6/ordinary7 with the same absence of double-arc A.

The verifier builds the compressed core patches explicitly. They
consist of an inner boundary, its shared internal edge (size two)
or marked tripod (size three), a spoke from each unpaired inner
junction to an outer shoulder, and each outer arc. Inner edges
and shoulder spokes have length one. An outside face of degree d
on an inner arc of length h has outer path length d-h-2; all of
its private vertices are on that path and its two shoulder endpoints
have port tags consistent with its neighboring face. Every core
cycle in this graph is obtained from one of 174 (r=2) or 328 (r=3)
simple unweighted templates by substituting the outer path lengths.
Sum the applicable route intervals along that cycle. At a shoulder
using both outer paths, the adjacent rim angles compose (two short
routes compose long; a short and a long compose short), otherwise
use its incident rim face's angle. An omitted exterior face means
discarding just its outer path. This only deletes cycles and is a
sound necessary test even when the true omitted face has unfamiliar
tags. Every cycle found this way lifts in the original, since all
original gadgets are vertex-disjoint.

Enumerating all placements and shoulder-compatible tags gives
no case with fewer than r omitted faces. With exactly r omitted
faces, only the placements omitting the double arcs survive. In the
size-two case all four single arcs then have ordinary 7-faces.
In the size-three case all low single arcs are among the stated
low types, and P1 is excluded here by component isolation.

To bound the degree of one high double-arc donor, keep the other
high arcs omitted and insert the one donor, enumerating all private
port-type multisets through the relevant finite threshold. The
low neighbors specify both endpoint shoulder tags; private vertex
order does not change any path interval because a cycle containing
a compressed outer arc traverses the full path. In size two,
there is no realization of a double donor of degree 8 through 14
at either tip, so both degrees are at least 15. In size three
there is no realization of degree 8 through 12. If its donor
has degree 13, the tested local states force all its vertices
ordinary (the singles are then either three ordinary6 or three
ordinary7). Cyclic rotation permutes the three double arcs, so
one tested choice suffices. These are necessary local bounds,
not global realizability claims.

## Joint transfer and capacity

Pay every P1 one half from each of the double-arc donors adjoining
it. This gives it one unit total, in either size block. Each high
double donor pays one unit total across its two consecutive P1
adjacencies; call this a block pair. Other payments are the prior
ones to B and P2--P9, and initially to clean A only. Recipients
from different P1 blocks cannot be adjacent. Each individual P1
block has distinct ring faces, so it appears at most once at a
given donor and it contributes exactly those two consecutive P1
slots (no third slot at that donor).

For d<=12 no new payment is made; the old exact capacities apply.
For d=13 any block donor is wholly ordinary. Such an ordinary
face cannot be asked by B, P2/P3/P4, P5, or P6--P9: the B and
the last group have at most one ordinary vertex, the special
P2/P3/P4 tariff requires a supermark endpoint, and the P5
tariff requires two marked endpoints. Only A and the block
pairs can be paid. Consecutive paid runs at this donor consist
of a singleton A or one block pair with up to one A on each
side. Two A cannot be consecutive. Two block pairs cannot be
consecutive (distinct P1 components), and an A cannot flank
two block pairs, since their adjacencies to A require 00
and only one edge consecutive to any fixed face edge on A
can be 00. Each run needs a subsequent unoccupied slot.
Using half-units, length-with-gap/cost options are bounded by
(2,2),(3,2),(4,4),(5,6).
Tiny integer packing gives at most 14 half-units in 13 slots.

For general donors d>=14, a paid run without a block pair
has length at most two by the earlier tariff proof. A block
pair can again have at most one consecutive A on each
side, because P1 among paid targets meets only A outside its
block, via 00. Beyond either A, at most one P2 or P5 can
follow, on A's one eligible adjacent 01 edge; the possible
end target then has no further paid neighbor by the same
earlier argument. The result is one run of length up to six.
A second block pair cannot be linked within the same run:
P1 blocks are distinct components, an A has only one
consecutive 00 slot available, and an end P2/P5 cannot
continue the chain. Maximal costs in half-units for runs
of lengths 1 through 6 are bounded by 2,3,4,6,7,8. Include
one empty gap slot per run. Integer packing at d=14 gives
at most 16 half-units. For d>=15 every listed cost per slot
is at most 3/5 in charge units, so total <=3d/5<=d-6.
These arguments do not use cleanliness of the actual donor
or that of its recipient.

After the first transfer every clean vertex of the core dual
has nonpositive charge, with P1 paid and only dirty A unpaid.
An inclusion-minimal contractible nonfacial triangle disk
would have all its interior vertices clean and its raw interior
charge equal to its positive number of boundary-to-interior
edges. All three boundary vertices are dirty, so no outward
payment across that boundary is a unit transfer to clean A.
Every other per-edge transfer, including each half of a block
pair, is at most one half, leaving positive interior charge.
This is a contradiction. Thus all nonfacial dual triangles
are essential, and the preceding essential-chord A lemma
allows every dirty A to use the same donor tariff. Every
charge is now nonpositive, violating the projective Euler
total +6. This proves the controlled subclass result.

The five Python checks cold-replay with sh replay.sh.
Their exact output is EXACT.log.
