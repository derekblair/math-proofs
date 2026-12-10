# Toroidal caps cannot be counterexamples in the three-port arm family

Let G be a finite simple bipartite graph with exactly three vertices
of degree two on the same bipartition side, and all other vertices
of degree three. Its cap H is obtained by adding a hub z adjacent
to the three degree-two vertices. If H embeds on the orientable
torus, then G contains a cycle of length 4, 8, or 16. This is a result
for this three-port family, not the general Erdős–Gyárfás conjecture
and not an end-to-end Lean proof. Equivalently, for every specified vertex in a finite simple cubic bipartite graph embeddable on the orientable torus, there is a C4, C8 or C16 avoiding it: deleting that vertex gives exactly an arm in the stated model.

## Reduction and torus faces

Suppose otherwise, and choose an avoiding arm of minimum order among
those with torus-embeddable caps. The
[induced small-cut reduction](../erdos-gyarfas-arm-cap-reduction/PROOF.md)
and its [genus-preserving version](../erdos-gyarfas-torus-finite-residual/PROOF.md)
show that H is connected, has no nontrivial edge cut of size at
most three, and has a cellular orientable torus embedding. Indeed
a smaller retained arm is induced, and its cap is a minor obtained
by contracting a connected complement, so it stays embeddable on
the torus. The planar case is impossible by the bipartite girth-six
Euler bound. Also H has at most two squares, both containing z:
this is the localized-square consequence of the small-cut reduction.

All facial boundary walks are cyclically nonbacktracking in a cubic
map. They have even length at least four; those of length four are
simple squares. A particular square cannot occur on both sides as
a facial square: at z its two edges leave just one corner without
the third incident edge. By the torus Euler formula, the average
face length is six. Thus the nonhexagonal face multiset is empty or
one of (4,8), (4,4,8,8), (4,4,10).

- With no facial square, the unit equilateral dual triangles give
  a flat torus, a translational honeycomb quotient. Its coordinate
  shifts are transitive on each bipartition color. A square would
  translate off z (each color has more than two vertices), which
  is impossible. Hence H has girth at least six and the
  [hexagonal torus theorem](../erdos-gyarfas-arm-cap-reduction/torus-all/PROOF.md)
  gives an off-hub C8 or C16. That earlier result includes a small
  exact terminal verification; the present note adds no exhaustive
  residual scan.
- A (4,8) primal face multiset would give a 4,8-triangulation in
  the dual, with face colors coming from the primal bipartition.
  This is impossible by [Izmestiev–Kusner–Rote–Springborn–Sullivan,
  Theorem 4](https://arxiv.org/pdf/1207.3605) (Section 2 explicitly
  allows maps from side-paired polygons, with loops and repeated
  incidences in their embedded graphs). This is a prior result.
- In (4,4,8,8), the two square faces occupy two distinct corners
  at z. At most one of the octagonal faces can use its remaining
  corner. The octagonal facial walk that avoids z is simple:
  splitting at a repeated vertex would give two closed walks with
  no interior backtracking, each containing a simple cycle. As
  H-z has girth at least six, their lengths would sum to at least
  twelve. This would contradict length eight.

It remains to close (4,4,10).

## The two squares and the third corner of the hub

Write the two square face boundaries as
`z,a,x,u,z` and `z,b,y,u,z`. They share the hub edge `zu`,
since the pairs of incident edges at z are distinct and z is cubic.
The opposite vertices x and y are different; equality would give
a third square through z. Bipartition and the absence of further
squares imply these six displayed vertices are all distinct.
The union of the two squares has exterior cycle
`z,a,x,u,y,b,z`, of length six. The third face at z has the wedge
`a,z,b`. It is a hexagon or the unique decagon.

If this face is hexagonal, its other boundary arc is
`a,r,s,t,b`. The facial walk is simple: a repeated vertex would
split a nonbacktracking walk of length six into two closed walks,
each containing a simple cycle of length at least four. The first
vertex r is not x, since at a the square corner between edges
`az` and `ax` is already used, and the third face uses the other
corner along `az`. Nor can r be y, because `z,a,y,b,z` would
then be a third square. Similarly t is neither x nor y. If s=u,
the two length-two paths `a,r,u` and `a,x,u` give an off-hub
C4. These are all possible additional intersections by bipartition.
Consequently the hexagon's other arc and the exterior arc
`a,x,u,y,b` give an off-hub C8. We may assume that the third
face at z is the decagon.

## A half-turn for the dual metric

Use the unit equilateral triangles of the dual. Because the primal
graph is bipartite, choose each oriented developing chart so that
up-pointing unit triangles have one fixed primal color. The rotations
in transitions are then multiples of 120 degrees. The cone curvatures
are +2π/3 at the two square points and −4π/3 at the decagon point q.

The construction in [Izmestiev–Kusner–Rote–Springborn–Sullivan,
Lemma 13 and its proof](https://arxiv.org/pdf/1207.3605) gives the
global meromorphic cubic differential `Q=(dw)^3` from local flat
coordinates w. In a uniformizing coordinate t on the conformal
torus, write `Q=f(t)(dt)^3`. At each square point f has a simple
pole and at q a double zero, with no other zeros or poles. This
sign convention also follows directly from the cone angle
`2π(1−k/3)`: a regular conformal coordinate near the cone has
`w−w0 ∝ t^(1−k/3)`, so the cubic differential has order −k.

Take q as t=0 and let `J(t)=−t` on the conformal torus. The elliptic
function `g=1/f` has just one pole, double at 0. Its residue is
zero. Therefore `g(−t)−g(t)` has no pole, hence is constant,
and being odd it is zero. The two simple zeros of g are exchanged
by J: a zero fixed by t↦−t would have even order in a local centered
coordinate. Thus J interchanges the square cone points, and
`J*Q=−Q`. It preserves the flat metric `|Q|^(2/3)`.

In flat charts this isometry has rotational derivative a with
`a^3=−1`, an odd multiple of 60 degrees. Near the paired square
cone points, center the developed triangular lattices at the cone
vertices. The lattice is preserved by each such rotation, and
the centers map to each other. This identification propagates
along regular charts, whose transitions preserve the triangular
lattice. It therefore acts on the entire dual mesh, swapping the
two primal colors. Since it swaps the two square faces, it
preserves their two-vertex intersection `{z,u}` and swaps z
with u.

The unique decagon is fixed by J. On its ten facial corner
occurrences J acts by a cyclic shift, since it preserves surface
orientation and the decagon face. It takes the occurrence of z
to one of u, so the shift is nontrivial; being an involution, it
is the five-step half-turn. In particular the two boundary
arcs from z to u have length five. At z the decagon uses its
only available corner, between za and zb, and never uses zu
there. At u the corresponding incident decagon edges are ux
and uy.

## The decagon closes the last case

The decagonal boundary is simple. Otherwise split at a repeated
vertex into two closed walks of positive lengths summing to ten,
each nonbacktracking in its interior and so containing a simple
cycle. At least one of the two cycles has length four. But either
square of H uses the edge zu, and the decagon walk does not use zu
(it has only the one stated occurrence at z), a contradiction.

Remove z and u from the boundary order. The two internally disjoint
middle arcs of length three match a,b with x,y. If they match a
with x and b with y, the length-three arc from a to x plus the edge
ax is an off-hub C4. If they match a with y and b with x, the two
length-three arcs together with edges yb and xa form an off-hub
C8. This eliminates the last face multiset. The assumed minimum
avoiding arm does not exist.

The conclusion improves the previous finite torus reductions without
a cutoff search in the localized-square cases. The earlier hexagonal
torus theorem is the only inherited finite terminal component.
No conclusion is made for caps of higher genus or for graphs
outside the stated three-port model.
