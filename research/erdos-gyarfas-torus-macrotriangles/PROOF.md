# Fixed-dimensional encoding of the toroidal arm residual

This is a follow-on to the far-flat torus reduction. If an avoiding
toroidal three-port arm exists, take a minimum one and a cellular
orientable torus embedding of its cubic cap H. The previous proof
leaves face defects either (4,8) or (4,4,10), all remaining faces
hexagonal. Every vertex of H is at graph distance at most seven
from a vertex incident to one of those nonhexagonal faces.
We use those exact hypotheses here. There is no completed residual
enumeration or Lean proof.

**Reduction.** Such a residual has at most 252 cap vertices for
defect type (4,8), and at most 378 for type (4,4,10). Its embedded
graph is determined by a gluing of respectively four or six
oriented triangular-lattice macrotriangles, each from an explicit
finite shape list (1,026 shapes, up to orientation-preserving
lattice rotation and cyclic choice of first vertex). The reconstruction
uses at most eighteen directed macro sides, and does not enumerate
general cubic graphs. The macro gluing search is not run or claimed
tractable at its full size.

## 1. An auxiliary dual metric, with exactly two or three cone points

In this proof the metric differs from the regular-primal-polygon
metric used for the far-flat bound. Put a unit equilateral triangle
at every vertex of H, one of its three sides for each incident
edge in its rotation. Glue sides in pairs according to the graph
edges and the oriented embedding. This is the dual cellulation
of the same torus (side-pairing CW cells, not necessarily a
simplicial complex). Each triangle has area sqrt(3)/4. The cone
angle at the dual vertex of a primal face of length l is l*pi/3,
counting boundary occurrences with multiplicity. Precisely the
two or three nonhexagon faces give cone points. Call their set P.

The original triangle centers at graph-adjacent vertices can be
joined along the paired side, at metric cost 1/sqrt(3).
A point in a unit triangle is at distance at most 1/sqrt(3)
from its center. Thus a shortest graph path of length <=7 from
the carrier of any surface point to a triangle meeting P gives
distance at most 9/sqrt(3) to P. We sharpen this using the
following exact local shortcuts. They are valid also if some
developed triangles map to repeated faces: the unfolded abstract
chain maps continuously to the surface, and any path respecting its
side pairings projects with no longer length.

## 2. Exact two- and three-step endpoint shortcuts

Use triangular-lattice coordinates with basis e1,e2 of unit vectors
meeting at 60 degrees; squared norm is Q(x,y)=x^2+xy+y^2.
Take one central triangle ABC with A=(0,0), B=(1,0), C=(0,1).
By symmetry any two consecutive nonbacktracking moves have the
three triangles ABD, ABC, ACE, where D=(1,-1), E=(-1,1).
Their union is a convex trapezoid, with D,A,E collinear.
The first and last centroids are (2/3,-1/3), (-1/3,2/3).
Their chord has length one and crosses AB and AC at
(1/3,0), (0,1/3), respectively. Thus two moves between centers
cost at most one. From an arbitrary point of the initial
triangle, the distance to the final centroid is at most sqrt(7/3),
by convexity and evaluation at A,B,D (squared distances 1/3,4/3,7/3).
The same holds backwards from a centroid to any point in the last
triangle.

A third nonbacktracking move crosses AE or CE. Across AE the
next triangle has vertices A,E,(-1,0). The path through the
common vertex A from any initial point to its final centroid
has length at most 1+1/sqrt(3), which is smaller than sqrt(13/3).
Across CE the next triangle is C,E,F with F=(-1,2).
The four unfolded triangles fill the convex parallelogram
D,B,F,E (A and C lie on its side subdivisions).
The final centroid is (-2/3,4/3). Its squared distances to
A,B,D are 4/3,7/3,13/3 respectively, so convexity gives the
bound sqrt(13/3) from any initial point. In both cases the
stated paths respect the glued faces. These endpoint bounds
also hold reversed.

For a graph path of length five through seven, use the first
three and last two moves as endpoint groups and the at-most-two
remaining middle moves between centers. Any surface point in
the first triangle is therefore within
R0 = sqrt(13/3)+sqrt(7/3)+1 < 461/100
of a cone corner in the last triangle. For a path of length
at most four, the center-by-center bound (l+2)/sqrt(3) is
already smaller. Hence the entire dual torus has distance
less than R=461/100 to P.

## 3. Intrinsic Delaunay triangulation

Apply [Bobenko and Springborn, *A discrete Laplace-Beltrami
operator for simplicial surfaces*, Definitions 2–3,
Proposition 4, Lemma 7, and the Delaunay triangulations
paragraph](https://page.math.tu-berlin.de/~bobenko/papers/2007_Bob_Spr.pdf)
to the compact piecewise flat torus with vertex set exactly P.
Their tessellation and triangular refinements allow self-gluings
and repeated face corners. Every macrotriangle is the image of
a Euclidean triangle inscribed in an immersed empty disk, whose
interior avoids P. The empty disk radius equals the distance
from its image center to the nearest vertex of P. For the
needed upper direction, any shorter path from its image center
to P can be lifted by local inverses as long as the endpoint is
not reached. Its length being less than the radius keeps the
lift away from the Euclidean disk boundary. The lifted endpoint
is interior and maps into P, a contradiction. Thus every
circumradius is less than R.

On a torus with k marked vertices and a triangular cellulation,
Euler and side incidence (3F=2E) give F=2k and E=3k, counting
self-identified sides with multiplicity. The open macrotriangle
interiors cover the surface without overlap and each is
isometric in its developed chart. This yields exactly four
or six macrotriangles for k=2 or 3.

A Euclidean triangle inscribed in a circle of radius r has area
at most 3*sqrt(3)*r^2/4, attained at the equilateral triangle;
this follows from its area expression 2*r^2*sin(a)sin(b)sin(c)
and concavity of log(sin). Units of one original equilateral
triangle thus give an upper bound 3*R^2<64 for each macrotriangle.
Section 4 shows its area in these units is an integer, hence
at most 63. Consequently |V(H)|<=4*63=252 or <=6*63=378.

## 4. Lattice integrality and exact shape options

Develop a macrotriangle with an initial original microtriangle
overlap oriented as part of the ordinary triangular tiling.
Continuing across a micro edge unfolds the neighboring unit
triangle to the unique regular triangle across that lattice
edge. All developed unit vertices are therefore in one
triangular lattice, and in particular its three corner cone
points are lattice points (approach each corner from its
incident open sector). The interior is Euclidean and simply
connected, so continuing charts inside it yields one lattice
chart, not an independent lattice orientation at each corner.
The side-pairing rotations between macro charts preserve this
lattice. Thus they are rotations by multiples of 60 degrees
followed by lattice translations. Bipartition gives a further
optional reduction: orient each macro chart so that up-pointing
unit triangles have the same global color. A 60-degree rotation
swaps the two triangle orientations whereas lattice translations
do not, so with this convention the side rotations use only
multiples of 120 degrees.

Translate the first corner to 0 and call the next two u,v
with d=det(u,v)>0. Put a=Q(u), b=Q(v), c=Q(u-v).
The triangle has area d*sqrt(3)/4 and squared circumradius
a*b*c/(3*d^2). Every side has squared length <4*R^2<86,
so a,b,c<=85. Since Q(x,y)>=3*x^2/4 and similarly for y,
all u,v coordinates lie in [-10,10]. The finite expression
a*b*c*10000 <= 3*d^2*461^2 is a safe closed rational filter.
It gives 312 oriented nonzero side vectors in 52 rotation
orbits. There are 18,000 accepted ordered positive triangles,
or 1,026 shapes after lattice rotations and cyclic first-corner
changes (not allowing reflection). The max determinant is 63.
The accompanying checker also writes every accepted triangle
shape in stable order; the numerical counts are not needed for
the proof of completeness.

The unoriented orbit of a vector under 60-degree rotations is
an edge-type label, and is stricter than its squared length.
Pair a directed side only with a side of the same edge type,
reversing the endpoints. If the coloring convention is enforced,
the permitted match must send the first directed vector to the
negative of the second via a multiple-of-120-degree rotation.
The allowed gluing, if one exists, is then forced. A reused
length alone is not a valid test for a lattice gluing.

## 5. Completeness of the finite encoding

Store four or six positively oriented macrotriangles by their
lattice corner triples and a fixed-point-free matching of
their directed sides. Pairings record specific occurrences of
sides, so also allow a triangle paired to itself along different
sides. There are respectively at most twelve or eighteen side
occurrences, and each pairing uses the lattice isometry
described above. Retain only connected closed oriented
manifolds with the torus Euler characteristic and exactly the
prescribed cone angles, with every macro vertex a cone point.
The Delaunay construction shows every residual cap has such
an encoding. To work under the optional bipartite rotation
convention, include the parity of the original oriented macro
chart before reducing by 60-degree shape rotations, or keep
all 18,000 oriented candidates and test the parity after gluing.
A reduced canonical shape without this parity must not be used
with a fixed up/down convention.

The microtriangle mesh is determined by the encoding, even
when a macro side crosses unit triangles obliquely. In each
macro chart draw the same unit lattice. Across a paired side
the gluing isometry matches the lattices, so adjacent mesh
fragments fit. Equivalently enumerate all unit-triangle
centroids in the closed macrotriangles (identifying parallel
copies lying on matched sides). A centroid is not a lattice
vertex and never a macro corner. Trace the three short
straight segments through its unit-side midpoints to the
neighboring unit centroids, continuing through paired charts
whenever crossing a macro side. Such a segment avoids lattice
vertices and hence cone points. At an aligned seam the
two chart descriptions agree via the pairing. All tests use
rational triangular-lattice coordinates. The resulting dual
graph on centroid classes is H. A candidate must still be
tested for finiteness/reconstruction consistency, simple cubic
bipartite graph, the hub condition, and exact cycles after
deleting its hub. The existing proof ensures some hub choice
is encoded if an avoiding example exists; every vertex can
be tried as a hub. This document does not run that gluing or
residual graph search.

## 6. An equivalent enumeration with only k free lattice vectors

For a fixed oriented topological macro gluing, choose a spanning
tree of the graph dual to the macrotriangles. Rotate the local
lattice frame of each macrotriangle so that along tree edges the
rotational part of the side pairing is the identity. This is
possible by propagation from any root triangle. With the coloring
convention of Section 4, all rotations remain in the subgroup
of order three; this uses the 18,000 oriented shapes if testing
against a literal precomputed shape list.

Each of the E-(F-1)=k+1 non-tree pairs has a designated directed
side vector v_e and a rotation R^{j_e}, where R is lattice
rotation by 60 degrees. The opposite directed side vector is
-R^{j_e} v_e. Every triangle vector sum must vanish. Starting
at leaves of the tree, the vector of its last unknown parent
side is the negative sum of its other two sides; the pairing
assigns its negative to the parent. Therefore given non-tree
vectors all tree vectors are forced. The final root closure
condition is exactly

    sum_e (I-R^{j_e}) v_e = 0.

Indeed all tree pair vectors cancel, and all nonroot triangles
have already been closed. This argument treats self-paired
non-tree sides as distinct side occurrences.

At least one non-tree rotation is nonidentity in any valid
encoding. Otherwise all chart transitions are translations
and parallel transport about every cone point would have
trivial rotational holonomy, contradicting a square cone of
angle 4*pi/3. Hence the matrix I-R^{j_e} of one non-tree pair
is invertible. Enumerate at most k other non-tree lattice
vectors from the finite norm bound, then solve this one vector
by the root equation. Check integrality, norms, positive
orientation, circumradius, and the topology and geometric
conditions of Section 5. For the allowed nonidentity even
powers R^2,R^4 the determinants of I-R^2 and I-R^4 are both
three. No extra graph enumeration is implicit in this linear
elimination; duplications in the remaining topology census
are permitted.

For a fixed marked oriented topology, there are at most nine
rotational assignments after tree normalization. To see this,
the macro dual ribbon graph is a spine of the torus punctured
at its k macro vertices (remove small open vertex disks and
collapse face and edge neighborhoods onto the dual graph).
The flat rotational holonomy is a homomorphism from its
fundamental group to the cyclic order-three rotation group.
Each positively oriented meridian has the fixed rotation
given by its prescribed cone deficit, up to the single choice
of sign convention for transport. The presentation of a
punctured torus has the two handle generators and k meridians
with product of meridians equal to an inverse commutator.
In the abelian order-three group the meridians are therefore
fixed and the two handle choices each have at most three
possibilities. Tree-normalized assignments are determined by
this representation: each non-tree side labels its
corresponding fundamental loop in the spine. One can simply
enumerate all 3^(k+1) rotation choices and check the local
meridians before any lattice vector enumeration, retaining only
the at-most-nine possibilities per specified cone assignment.
This further reduces dimension, not the need to check every
remaining valid complete gluing.
