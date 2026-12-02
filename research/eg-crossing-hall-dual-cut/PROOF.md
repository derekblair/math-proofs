# Uniform density via monochromatic and crossing-edge contact families

Let G be a finite connected simple cubic graph polyhedrally
cellularly embedded in a closed connected surface of Euler
characteristic χ. In the first quotient contracting its
facial triangles, let T count its facial triangles, and b
count its unmarked vertices on none of those triangles.
If G has none of the simple cycle lengths 4, 8, 16, 32,
then
\[
 T\le\frac{74553b-330122\chi}{32059},\qquad
 |V(G_2)|\le\frac{335159212}{88710529}b-\frac{2887364662}{266131587}\chi ,
\]
where \(G_2\) is the second quotient. These bounds impose
no restriction on the degrees, edge-width, or either count.
For example, a projective-plane map with
\(32059T>74553b-330122\) has one of the four short powers.
In terms of u, the number of original vertices outside
facial triangles, \(u=T+b\), and the triangle obstruction
reads \(106612T>74553u-330122\chi\).
This is not an unrestricted solution.

## Incompatible facial families

Use a cap-free homogeneous model: finite face states
through degree 12, [exact bare-star restrictions](STARS.md)
through degree 8, and the [clean-face Hall cuts](HALL.md).
Unbounded face degrees are aggregated in a five-column
tail: face count and the total incidences of U, M, S and
long corners. Its total degree is the sum of its three
vertex-colour incidences, at least thirteen times its face
count, and its long incidences are at most its S incidences.
For each vertex color independently, all finite
faces of degree at least nine and all tail faces contribute
incidences of that color to its wildcard row, equated to
the actual wildcard multiplicities of stars of that center
color. Replay checks every coefficient of all three rows
and synthetic nonzero tail incidences for each. Clean
family tail capacity is half the M plus S incidences,
because its edges have no U endpoints. For general family
cuts tail capacity is half the total degree, allowing U.
Vertex types are U (bare), M (first mark)
and S (second mark), with each S having exactly one long
corner among its three. A facial state is \((d,u,m,s,k)\).
The [two-contraction proof](CONTRACTION.md) establishes the
simple cubic polyhedral second quotient and the interval
\([d+m+2s+k,d+2m+6s]\) of original lengths lifted by a simple
second-core cycle, where k counts its long traversals.

## Exact star palettes for every center color

Fix center color and the ordered colors of its three distinct
neighbors. Enumerate allowed short-face states of length at
most eight for the three cyclic sectors. Each contains its
center and both bounding neighbors, and allocates a long flag
at each S among those three, extending to its total long flags
on other corners. A degree-nine-or-more sector is a wildcard:
its center flag, if the center is S, can still be zero or
one. There is exactly one long center flag around an S center.

The union of any two consecutive sectors is a disk with
simple boundary, since in a polyhedral embedding they meet
on exactly their shared spoke. For all three sectors, pairwise
intersection is exactly the three distinct spokes and the only
triple intersection is the center; the union is a disk whose
outer paths meet only at the three distinct spoke tips. Thus
its boundary too is simple. The pair boundary length subtracts
two from the sum; triple subtracts six. For each cancelled
spoke, subtract one copy of its tip. At an S tip, correct the
sum of long flags by one minus twice the sum of the two old
flags, since the third corner is long iff both old ones are
short. A pair boundary has one copy of the center instead of
two and has that same flag correction at an S center. The
triple boundary omits the center entirely and so subtracts
three copies of its color and all its old flags. Discard each
labeling with a forbidden lifted power on a tested boundary.
Skip a boundary test when any of its sectors is wildcard,
which only enlarges the allowed palette. Forgetting the
labels gives finite star histograms for each center color.

For every finite short-face state and center color, match
the face’s incidence contribution (state count times its
number of vertices of the color) against its number of
occurrences in star sectors of that center color. Use one
aggregate wildcard match per color for the remaining states.
No total count is assumed for M or S stars.

Here extend the face-pair test to **all endpoint colours**:
if two faces share an edge then its endpoints have some
counts \(u_e,m_e,s_e\) summing to two, bounded by their
respective palettes. On its \(s_e\) endpoints of type S,
let a and c count the long flags of the two old faces.
Thus \(a+c\le s_e\), and both flag counts must extend to
their stated k totals away from the shared endpoints.
For actual adjacency the union is a disk with a simple
boundary containing all vertices of its faces (they share
just that edge), of degree \(d_1+d_2-2\). Its U/M/S totals
are the sums minus the shared endpoint counts, and its long
total is \(k_1+k_2+s_e-2(a+c)\): at a shared S the third
corner is long iff both old corners are short.
If no endpoint/flag option avoids all targets on this
boundary, then the two states cannot meet. This is a
necessary compatibility test, not an assumption that any
accepted option is realizable.

Consider states of degree at most eight that cannot meet
themselves (two distinct faces of that same state). Form
a finite simple graph on these states, linking states that
cannot meet one another. Use any clique of that graph
as a facial family; the implementation generates maximal
cliques by deterministic recursion. All faces belonging
to a family are pairwise vertex-disjoint, since in a
cubic polyhedral map faces meeting at a vertex share an
edge. Each family A thus gives two inequalities:

1. Its vertex demand \(\sum_{f\in A}d_fx_f\) is at most
   \(|V(G_2)|\), supplied in the homogeneous matrix by
   one third of the total face degrees.
2. Its edge-contact demand (the same sum) must be met
   by outside states compatible with at least one member
   and the unrestricted tail. Each finite outside face
   contributes at most \(\lfloor d/2\rfloor\) slots, since
   contacts with the disjoint family use disjoint endpoints.
   Unlike a clean family, these contacts may use U. Tail
   capacity is bounded by half its total degree.

These strengthen the prior cuts and require no additional
map census. Checking maximality is not needed for the
inequality's soundness; every used clique's pair constraints
are explicitly computed.

## Edge-colour contact cuts

Fix a colour (i) and classify each boundary edge of a face
as monochromatic (ii), crossing (i\mid\overline{i}), or
neither. These are two separate applications, not disjoint
assumptions across families. A face with counts (d,c_i) has
at least (2c_i-d) monochromatic (ii) edges: all other
edges supply at most one of its (2c_i) endpoint incidences.
It has at most (c_i) such edges, or (c_i-1) if (0<c_i<d)
(by omitting the last vertex of each maximal (i)-block).
A mixed face has at least two crossing edges, since a closed
cyclic word entering the colour class must also leave it.
Its crossing edges number at most (2\min(c_i,d-c_i)) by
charging each crossing to its two endpoints, each counted
at most twice.

Restrict the face-pair compatibility test to candidate
edges of the desired type. For a crossing edge, test both
possible colours for its non-(i) endpoint, allowing all
feasible long allocations; the claimed necessity does not
assume those allocations are jointly realizable. For each
clique of short states with strictly positive demand and
pairwise incompatibility under this restricted test,
including self-incompatibility, every demand edge must go
outside the clique to a compatible face. The dual is
simple, but this particular charge only needs two sides per
edge: every supply slot is a single outside boundary edge
and can be used at most once for the family. Thus sum the
lower demands of member faces against the upper capacities
of compatible outside faces. Outside tail faces may all
be compatible; their combined capacity can be bounded by
their colour (i) incidences for monochromatic cuts and
twice those incidences for crossing cuts. Omitting any
further finite-palette restrictions on the tail is safe.

The only possible second-core facial triangle has state
((3,1,0,2,2)), by the interval and second-contraction
test. Two such triangles cannot meet: in a cubic
polyhedral map a meeting gives a shared edge, which has
an S long on both sides, impossible. At the U of each
triangle, its other two incident faces both contain S
because they share different U–S edges with the triangle.
Thus each triangle removes three available U incidences
from faces with no S, giving
\(\sum_{s_f=0}u_fx_f+3x_{(3,1,0,2,2)}\le3b\).
Omitting the nonnegative contributions of long no-S faces
from this row preserves necessity.

## Certificate replay

The two objectives are negatives of total S incidence and
total degree, respectively (equal to \(-3T\) and
\(-3|V(G_2)|\)). Each supplied rational combination uses
nonpositive multipliers for inequality rows written
left≤right, and arbitrary equality multipliers. Its weighted
coefficient in each nonnegative variable is at most the
objective coefficient. The right-hand sides are those of
the homogeneous model: \(3b\) for bare incidence, \(b\) for
star count, \(6\chi\) for Euler, \(3b\) for the S-free
incidence row, and zero otherwise.
This proves precisely the two displayed inequalities.
The generator leaves Euler's \(6\chi\) on the left as a
column, but the verifier checks all face, star, and tail
columns and retains this Euler parameter on the right
when deriving the result, valid for any χ.

Replay with `python3 verify.py`; it uses only Python
and exact rational arithmetic, no numerical solver.
Topology is written rather than Lean-formalized.
