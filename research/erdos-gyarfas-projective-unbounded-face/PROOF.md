# A universal facial cap for projective cubic maps avoiding 8, 16 and 32

**Result.** Let a finite connected simple cubic graph be polyhedrally cellularly
embedded in the real projective plane, and assume every face has length at
least 5. If the graph has no simple cycle of length 8, 16 or 32, then every
face has length at most 14. Hence, using the predecessor [bounded facial-length
theorem](../erdos-gyarfas-projective-nineteen-face/PROOF.md), every such map has
a simple cycle of length 4, 8, 16 or 32, with **no upper bound on facial
lengths**. This does not cover maps with facial triangles, nonpolyhedral
embeddings, or the unrestricted Erdős–Gyárfás conjecture.

## Local topology and exact charge

Use the simplicial dual. The **degree** of a dual vertex is its primal face
length. Call a dual vertex *clean* if it lies on no nonfacial dual triangle,
*dirty* otherwise. A center of degree d has cyclically ordered distinct
neighbors a_i, and at a clean center their induced graph is precisely the
cyclic link: an additional neighbor edge would make a nonfacial triangle
through the center.

A nonempty proper consecutive run of these neighboring faces forms a disk
with simple boundary of length 2 + sum(degree(a_i)-2) over that run. Also,
the center together with any subset J of its neighboring faces has a simple
boundary, of length
    d + sum_{i in J}(degree(a_i)-2) - 2*#{i: i,i+1 in J}.
The latter count uses cyclic indices. To see the simplicity, distinct
primal faces in a cubic map cannot meet at a vertex without sharing an edge:
each pair of sectors at a cubic vertex shares one incident edge. Polyhedral
intersection gives exactly one such edge when they meet. For a proper run,
glue its faces in cyclic order along single successive edges; no unintended
face intersections remain, so their union is a disk. With the center
present, each successive face in a run attaches along the center edge and,
after the first face, the edge to its preceding face. These two edges form
one boundary arc, since the corresponding three faces meet at the common
endpoint on the center. Distinct separated runs do not meet. If every rim
face is selected, attach the last face along its center edge and the two
edges to its previous and next neighbors: a single three-edge boundary arc.
Its two outer endpoints cannot coincide, since the previous and next faces
are nonconsecutive on a link of length d>=5 and would then intersect. This
again gives a disk. In all cases each edge shared by two included faces is
removed twice from the sum of face lengths, giving the formulas.

The palette has four types: degrees 5,6,7, and H meaning any degree >=9
(degree 8 is itself a forbidden facial cycle). Put
    T = [[ 0,-34,-24,-54],
         [34,  0, 17,-54],
         [24,-17,  0, 22],
         [54, 54,-22,  0]]
in that order, and let
    phi(v) = 164(6-degree(v)) + sum_{w adjacent v} T[type(v),type(w)].
The matrix is skew, so prices cancel on every internal edge of any vertex
set. In the closed projective triangulation sum phi = 164*6 = 984 by Euler.

To check clean centers of degrees 5,6,7, replace each actual H neighbor by
the formal wildcard length 31. A proper rim interval containing this symbol
has length 31 if it is a singleton and at least 34 if not. A selected
central subset containing it has length at least d+29 when it is a
singleton. For h>=2 selected indices, their induced cyclic graph has at
most h edges, so their offset relative to d is at least
29 + 3(h-1) - 2h = 26+h >= 28, and d>=5 makes the length >32.
Thus replacement creates no forbidden length; if a check does not use a
wildcard it is unchanged. The Python literal verifier tests all 4^5+4^6+4^7
words and every subset / proper interval, in integers without any solver.
It gives maximum phi = -6 for each small clean center (107, 527, 835
labeled words respectively). An H vertex of any degree d, clean or dirty,
has every price at most 54, so phi <= 984-110d <= -6. Therefore all clean
vertices have strictly negative phi. Every price has absolute value at most
164.

## Why every nonfacial triangle is essential

Otherwise take an inclusion-minimal disk bounded by a contractible
nonfacial dual triangle. All its interior vertices are clean: a triangle
through an interior vertex must lie in the disk, since edges cannot cross
the boundary and the unique edges between boundary vertex pairs are its
three boundary edges. Such a nonfacial triangle would bound a strictly
smaller disk. The interior is nonempty, since an empty triangular disk
would itself be facial in a simplicial triangulation. Let B count the
edges from boundary to interior. For a triangulated disk with triangular
boundary, Euler gives sum_{interior v}(6-degree(v))=B: with n interior
vertices the disk has 3n+3 edges, and its boundary vertices have degree sum
6+B within the disk. Summing phi over its interior now gives
sum_{interior-boundary edges vw}(164+T[type(v),type(w)]) >= 0,
contradicting the strict negativity. Also the closed map cannot be entirely
clean, because its charge sum is +984.

## Charge of the neighborhood of an essential triangle

Two adjacent pentagons give a simple 8-cycle by their union along one edge.
Consequently a pentagon has no pentagon neighbor, and no two consecutive
neighbors of any vertex are pentagons. In particular a degree-6 vertex has
at most three pentagon neighbors, irrespective of dirty/clean status.
Using T gives upper bounds 44,153,-4 for dirty degree 5,6,7 respectively:
for 5 use at most -24 on all edges; for 6 take at most three prices 34 and
at most 17 on the rest; for 7 take at most three prices 24 and at most 22
on the rest. For a degree-6 vertex with a prescribed degree-6 neighbor the
bound is 136 (one 0), and with a prescribed H neighbor it is 82 (one -54).
A degree-5 vertex with a prescribed H neighbor has bound 14.

For a directed edge q->w (direction is only notation), the budget
T[type(q),type(w)] + max(0, phi(w)) is at most b(type(q)), where
    b(5)=119, b(6)=136, b(7)=136, b(H)=136.
For q type 5 the maximum comes from q->6 (-34+153); q->5 is impossible.
For q type 6, q->6 uses the fixed 6 mate to get 0+136; q->5 is at most
34+44, and all other endpoints are nonpositive. For q type 7 the largest
bound is -17+153 via degree 6. For q type H, q->6 uses its fixed H mate
to get 54+82, and q->5 gives at most 54+14; the rest are nonpositive.
The verifier independently enumerates the relaxed types at endpoints of
degree 5,6,7 to reproduce the matrix bounds.

All nonfacial dual triangles now known to be essential are pairwise
intersecting. This is because any two noncontractible simple closed curves
in the projective plane meet (their classes have mod-two intersection
number one); embedded graph curves then share a vertex. Suppose some x
belongs to every such triangle. All dirty vertices are then x and its
neighbors; in particular every positive-charge vertex other than x is a
neighbor. Charge x together with positive neighbors by summing the
edge budgets on its d edges. This gives at most
    164(6-d)+d*b(type(x)).
For d=5,6,7 this is at most 759,816,788, respectively; for d>=9 it equals
984-28d. Every bound is smaller than the required Euler total 984, so no
common x exists.

For any high vertex v, choose an essential dual triangle Q avoiding v,
by the absence of a common vertex. Every positive vertex strictly outside
Q is dirty, is on an essential triangle meeting Q, and is thus adjacent
to a member of Q. Assign each such positive vertex to one incident edge
from Q. Sum the charges of Q and all assigned vertices. The prices
internal to Q cancel and each external edge bears at most its budget.
A q in Q has d-2 external edges, so it contributes at most
    164(6-d)+(d-2)*b(type(q)).
At degrees 5,6,7 this is 521,544,516 respectively, and for d>=9 it is
712-28d<=460. Thus Q and all positive outsiders together contribute at
most 3*544=1632. The high vertex v is outside Q, has negative charge,
and has not been assigned. Add its bound 984-110*degree(v) and ignore all
other nonpositive vertices. Euler gives
    984 <= 1632 + 984 - 110*degree(v),
so degree(v) <= 14. This completes the independent reduction.

## Replay and prior work

Run replay.sh via sh with Python 3 and Lean in the repository's Mathlib
environment. Python verifies the complete small integer charge checks.
Lean checks the local linear bounds, independent of the Python enumerations.
Neither the topology nor the predecessor finite atlas is formalized by this
packet. [Heckman–Krakovski, Erdős–Gyárfás Conjecture for Cubic Planar
Graphs, Section 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p7/pdf/)
discussed the projective extension of their planar result and the obstacles
in adapting their noncrossing lemmas. No publication-priority claim is made.

For comparison, [Culus's projective-plane theorem](https://arxiv.org/abs/2610.26403)
assumes face-width at least three and edge-width at least 48, and
guarantees a contractible power-of-two cycle of length at most 128. The
theorem here is differently scoped: no edge-width lower bound is imposed,
facial lengths must be at least five, and the cycle may be noncontractible.
The bounded-face closure uses the published exact cubic census through order
48 of [Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594). We have not
independently rerun their SAT computation.
