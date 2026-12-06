# Exact weighted wheel model after simultaneous facial-triangle contraction

This is a reduction and partial result, not a solution for general projective
cubic polyhedral maps with facial triangles. Assume throughout that the
original map has no C4, since otherwise there is already a power-of-two
cycle. Contract all (necessarily disjoint) facial triangles to marked
vertices. The resulting core is still a simple cubic polyhedral cellular
map; see the [contraction proof](../erdos-gyarfas-projective-facial-triangle-probe/PROBE.md).
If a simple core cycle has length l and k marked vertices, it lifts to
all original cycle lengths l+k through l+2k, inclusive. Select the long
two-edge path inside any desired subset of the k contracted triangles,
and the short one-edge path inside the others. This works independently
because the original triangles are vertex disjoint.

## Exact small-face and fully marked corollaries

Assume also no C8. A core 4-cycle must have exactly one mark: if k=0 it
gives C4, and if k lies in {2,3,4}, the lifting interval contains 8.
A core facial triangle has exactly two marks: one gives C4, three gives
C8, and zero would be an uncontracted original facial triangle. A core
face of length d with k marks is the image of an original nontriangle
face of length d+k; each marked occurrence deletes exactly one edge
from that facial boundary. Thus every core face of length 3 or 4 came
from an original pentagon. No two such small core faces are adjacent,
because neighboring core faces come from original faces sharing the
same surviving edge, and two adjacent original pentagons would give C8.

If every original vertex lies on a facial triangle, the core is fully
marked. It has no triangle, since its interval [6,9] contains 8; it has
no 4-cycle, since the all-short-edge lift of one has length 8. Therefore
all facial lengths of its embedding are at least 5. Apply the
[no upper facial-length result](../erdos-gyarfas-projective-unbounded-face/PROOF.md)
to find a core cycle of length l in {4,8,16,32}. Its all-short-edge
lift has length 2l in {8,16,32,64}. Combined with the initial C4/C8 cases,
this proves that the fully triangularly expanded subclass has a
power-of-two cycle of length at most 64.

A slightly broader sufficient condition is that the core has no facial
triangle and its unmarked vertices form an independent set. A core
facial 4-cycle would have only one mark, which is impossible under
independence of the three unmarked vertices. Thus the face-length>=5
theorem again applies. Every even core cycle of length l then has at
least l/2 marks, so its lift interval contains 2l, and the same upper
bound 64 follows. This condition is only on the contracted core.

## Boundary counts and local marked data

Let S be a set of core faces whose union has simple boundary. Let d(F)
and k(F) count its face length and marked boundary vertices, let E_in
be the edges shared by two of the selected faces, and let m(e) be the
number of marked endpoints of edge e. The simple boundary has
    l = sum_{F in S} d(F) - 2|E_in|,
    k = sum_{F in S} k(F) - sum_{e in E_in} m(e).
At a marked vertex, exactly r chosen faces for r=1,2,3 give r face
incidences and 0,1,3 internal edge incidences respectively. The resulting
coefficients 1,1,0 are exactly the boundary membership. The other formula
is the ordinary edge-incidence count. Thus the precise original cycle
interval associated to that boundary is
    [sum(d(F)+k(F)) - sum_{e in E_in}(2+m(e)),
     sum(d(F)+2k(F)) - sum_{e in E_in}(2+2m(e))].
This applies to every simple boundary of a proper rim run or selected
wheel subunion at a clean core dual center. When that center has degree
3, the three rim faces are pairwise adjacent along the center's link;
their three outside shoulders do not merge into one common vertex,
since that would make the four triangular dual faces of a tetrahedral
sphere a closed component of a connected projective triangulation.
Thus the usual simple-boundary gluing applies also at degrees 3 and 4,
provided a triangular final rim face is not made to attach along its
full boundary. At least one rim face has length >=5: two adjacent
small faces (length 3 or 4) are impossible by the previous corollary.
If necessary choose that larger face as the last attachment.

The exact local state is the ordered word of adjacent types (d_i,k_i),
the center's cyclic vertex marks x_i, and one external shoulder mark
y_i for each consecutive pair of neighbors. The shared edge to the
center has m_i=x_i+x_(i+1), and the shared edge from neighbor i to
neighbor i+1 has m'_i=x_(i+1)+y_i. If a rim face is triangular, its
two shoulder vertices are in fact the same vertex (so require
y_(i-1)=y_i); then its marked count is m_i+y_i. If it has degree at
least 4, the four vertices with marks x_i,x_(i+1),y_(i-1),y_i are
distinct, so its mark count is between their sum and their sum plus
d_i-4. These constraints make the whole radius-one calculation finite
for any bounded palette. They do not certify that an admitted state
extends to a global map. The script checks examples exactly as such
local states.
