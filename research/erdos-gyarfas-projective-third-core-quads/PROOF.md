# Independent quadrilateral faces after the third triangle contraction

Work with the third core from the three triangle contractions, under
absence of cycles 4, 8, 16, 32, and 64 in the original simple cubic
polyhedral projective map. A core cycle lifts to every length in its
own length plus the sum of its internal route intervals; the gadgets
are disjoint. The six possible port types are O=[0,0], M=[1,2],
S_short=[2,6], S_long=[3,6], E_short=[3,14], E_long=[5,14].

No facial triangle remains. Any triangular facial boundary that changed
on the third contraction includes a third mark, so forces 16 or 32.
A triangle not containing a third mark is unchanged from the second core,
but all of its facial triangles were contracted.

Exhausting four port types leaves exactly two quadrilateral families:
A has O,O,O,M, interval [5,6]; B has O,M,M,S_long, interval [9,14].
Their original facial lengths are exactly 5 and 9, respectively. At
a first-round mark M, the original face shares one old triangular edge,
so restoring its actual facial boundary adds exactly that one edge.
At S_long, the two marked ports of the supermark are used. The surviving
face therefore shares the side with the two marked endpoints of the
first-core triangle that was contracted to this supermark. Restoring
the true original facial boundary adds this shared side and one old
triangular edge at each of its two marked endpoints, a total of three
edges. These recover precisely the two minima 5 and 9.

No two quad faces are adjacent. Quads of the same class would come
from adjacent original pentagons or adjacent original 9-gons, whose
union along their single common edge gives C8 or C16. For a mixed
A/B pair, the only possible common edge has one O and one M endpoint:
an A has no supermark and only one M; a B has only one O. Their union
is a disk with simple core boundary of length six, carrying
O,O,O,M,M,S_long. The supermark is not a shared endpoint and uses the
same ports. The aggregate interval [11,16] gives C16.

## B-quad edge constraints

For a neighbor face F of B, the shared endpoints on the B side are
OM, MM, MS_long or OS_long. At a shared supermark, B uses two marked
ports, whereas F uses the shared marked port and the ordinary port.
Their union boundary uses the other marked port and the ordinary
port, so it retains the S_short type from F. If the endpoint is O
or M its type is unchanged. Thus to compute the union's boundary
interval, use F's types and the two B types off the shared edge, with
base length degree(F)+2. Polyhedrality ensures the two faces meet
along exactly that edge and the boundary is simple.

The exact relaxed table checks all port multisets for F containing
the required common endpoint types from F's perspective. Enforce both
the standalone F interval and the union interval. It gives lower
bounds for degree(F):
    OM: 7; MM: 9; MS_long: 9; OS_long: 11.
Survival is not a global realizability claim. Every B quad has all
neighbors of degree at least seven and at least two of degree at least
nine (in a B quad at most two of its edges have tag OM).

At degree seven the only remaining face multisets adjacent to B
are O^5 M S_long and O^3 M^4, both sharing OM. At degree eight the
only one is O^5 M^3, also sharing OM. If such a face had two B
neighbors, these two quads would be vertex-disjoint: in a cubic
map faces sharing a vertex share an edge, and no quads are adjacent.
The two attachment edges are therefore vertex-disjoint, and their
three-face union is a disk with simple boundary. Each B adds two
off-interface types M,S_long and two to the boundary length. The
resulting intervals are [23,35] for the degree-seven patterns,
[23,34] for degree eight; both give C32. Thus degree-seven and
degree-eight faces have at most one B neighbor.

## Isolating B charge

Start with Euler charge 6-d in the third core. Let every B quad
receive 1/2 from each of its four neighbors. Then B becomes neutral.
Degree-seven and degree-eight neighbors pay at most 1/2, keeping
strictly negative charge. A face of degree at least nine has at most
floor(d/2) B neighbors, since consecutive neighbors are adjacent.
It pays at most floor(d/2)/2 < d-6. Degree-six faces pay nothing and
have zero charge. Thus this debt can be met using negative faces.
In particular, if the third core has neither an A quad nor a
pentagon, all final charges are nonpositive, contradicting Euler
total +6. The general class still needs control of A and pentagons.

The finite table is directly replayable with check.py and no external
libraries. No general Erdős–Gyárfás claim is made.
