# A linear orientable-genus cutoff for the three-port obstruction

For an integer g≥2, suppose a finite simple bipartite same-side
three-port arm with cap of orientable genus at most g avoids C4,
C8 and C16. Then some such cap has at most
**630(g−1)+378 vertices** (one fewer in the arm). This is a finite
reduction at each fixed genus, not an exhaustive test up to the
bound, a Lean formalization, or the unrestricted conjecture.

An arm has exactly three degree-two vertices on one side and
otherwise cubic degrees. Adding the hub z adjacent to the three
ports gives a cubic bipartite cap. Minimize the arm order in
the stated genus-at-most-g class. The
[genus-preserving induced small-cut reduction](../erdos-gyarfas-torus-finite-residual/PROOF.md)
contracts a connected discarded complement to the new hub,
making the smaller cap a minor and preserving embeddability in
genus at most g. Thus the minimizing cap is connected and has
no nontrivial cut of size at most three. Planar arms are excluded
by the planar bipartite girth bound, and
[the orientable torus-cap case is resolved](../erdos-gyarfas-toroidal-three-port-complete/PROOF.md).
Take a cellular embedding in minimum orientable genus h,
where 2≤h≤g. All squares of H contain the hub, and there
are at most two by the localized-square reduction.

## A short graph disk is small uniformly in genus

In the unit regular-primal-face cone metric, total positive
curvature is at most 4π/3: only a square corner can contribute
a positive increment relative to three hexagon corners, and
there are at most eight square corners, each worth π/6.
A contractible simple graph cycle of length b≤8 bounds a disk
formed from whole face cells, with boundary length b. By
[the Alexandrov cone-disk inequality as stated by Izmestiev,
§1.3 equation (3)](https://arxiv.org/pdf/1409.7681), its area is
at most 3b²/(4π). This uses only the positive curvature bound,
not the total excess of long faces elsewhere on the surface.

A unit regular 14-gon has area greater than 48/π. Indeed put
x=π/14 and u=x². The bound π<22/7 gives u<121/2401<14/247.
The alternating Taylor bounds imply sin x≤x(1−u/7) and
cos x≥1−u/2, yielding tan(x)/x≤(1−u/7)/(1−u/2)<49/48.
Substituting into (14/4)cot(x) gives the area claim.
The areas of unit regular polygons increase with side count.
Here face lengths are even, at least four, by cyclic
nonbacktracking face walks and bipartiteness. Thus only faces
of lengths 4,6,8,10,12 can lie in the disk.

Let n_l count its faces of length l. By Euler and incidence
counting its number of interior vertices is

```
I = sum_l n_l (l/2−1) + 1 − b/2.
```

There are at most two squares. Rational lower area bounds for
the listed lengths are 1, 1299/500, 1207/250, 769/100, and 1119/100;
these follow from the regular polygon formulas (the replay
checks the square comparisons). Using π>3.1415 and the exact
finite area-budget loop, the bounds for b=4,6,8 are I≤2,4,9
respectively. All five counts are bounded by 15 because every
face has area at least one and the disk area is below 16.
If an interior vertex had graph distance at least four from
the boundary, its radius-three graph ball would be internal.
Bipartiteness puts all edges between successive BFS layers.
Layer one has three vertices, and layers two and three each
have at least three by the incoming and outgoing cuts of size
at least four. This requires at least ten interior vertices,
a contradiction.

## The flat radius-seven covering lemma extends to every genus

Let S consist of all vertices incident with a nonhexagonal face,
and the hub. The [four-hexagon patch and essential C6 wedge
argument](../erdos-gyarfas-torus-finite-residual/PROOF.md) are local
on an oriented surface. At any root of distance greater than
seven from S, assemble the four hexagons of graph radius four.
An injective image of the boundary gives an off-hub C16.
A collision gives a projected walk of length at most eight. If
all its constituent simple cycles are contractible, their disks
avoid S by the distance-three short-disk result above; the
walk's development would then have trivial holonomy, contrary
to distinct planar endpoints. Otherwise an essential constituent
lies away from z. An essential C4 or C8 suffices, while an
essential C6 has the local empty-hexagonal-wedge C8 reroute
from the earlier proof, within graph distance seven of the root.
No genus-one assumption is used here (a simple contractible
curve on this closed oriented surface bounds a disk).
Consequently every cap vertex of an avoiding minimum lies
within graph distance seven of S.

## Count cone points, then area, in the dual metric

Write q and t for the numbers of facial squares and octagons.
Any octagonal facial walk avoiding z is a simple C8, since a
repeat would split it into two closed subwalks each containing
an off-hub cycle of length at least six. Thus each small face
uses a distinct available corner at z: q≤2, q+t≤3. If m is the
number of remaining nonhexagonal faces (length at least ten),
Euler gives

```
sum_faces (length−6) = 12(h−1),
4m ≤ 12(h−1) + 2q − 2t.
```

In particular k=q+t+m≤3(h−1)+floor((3q+t)/2)≤3(h−1)+3.

Use instead the unit equilateral dual metric, with one
microtriangle per primal vertex. Mark the k nonhexagonal cone
points in P. If q=t=0, also mark one lattice corner of the hub's
microtriangle to cover the hub separately (it may already be
marked); in that case |P|≤3(h−1)+1. In all cases
|P|≤3(h−1)+3. Every microtriangle is within seven adjacency
steps of one incident to a point of P. The
[exact two- and three-step endpoint corridor](../erdos-gyarfas-torus-macrotriangles/PROOF.md)
gives metric covering radius less than 4.61. The proof of that
corridor is local and works on this surface as well.

[Bobenko–Springborn's intrinsic Delaunay tessellation](https://page.math.tu-berlin.de/~bobenko/papers/2007_Bob_Spr.pdf)
applies to this piecewise flat surface with vertex set P
containing all cone points (extra regular marked vertices are
allowed). After triangular refinement, Euler and side counting
give 2|P|+4(h−1)≤10(h−1)+6 macrotriangles. Their immersed
empty circumdisks have radii below 4.61 by the covering bound;
the shorter-path lift argument and lattice developments are
the same as in the torus macrotriangle proof. In particular
the corners are integral triangular-lattice points, so the
macrotriangle's area, in units of one microtriangle, is an
integer strictly below 3·4.61²<64. It is at most 63.
These macrotriangles cover the surface with disjoint interiors,
so the number of primal vertices is at most
63[10(h−1)+6]=630(h−1)+378≤630(g−1)+378.

The controls verify the finite rational area and defect counts.
They do not enumerate any of the residual graphs.
