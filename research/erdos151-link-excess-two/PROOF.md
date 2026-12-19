# Degree-two path compression and the first nontrivial link excess

Let F be a finite simple K4-free edge-minimal graph with no
red/blue edge-coloring avoiding monochromatic triangles. A vertex
v of positive degree has a triangle-free link L=F[N_F(v)] of
minimum degree at least two, by edge minimality. Fix a good
edge-coloring of F-v, which exists by edge minimality. At each
link vertex x, use a Boolean variable for the color of vx. For
each link edge xy colored c, forbid exactly the terminal pair
(x=c,y=c). This Boolean system is unsatisfiable; otherwise the
fixed coloring extends to F. The local tests below require only
this necessary extension obstruction. Positive local examples
do not construct triangle-Ramsey graphs.

## Path rule and exact classification for excess two

Say a binary constraint is either free or excludes one pair (a,b).
Composition along a shared variable with the next exclusion
(c,d) is free if b=c, and otherwise excludes just (a,d):
for both constraints to disallow all possibilities of the shared
variable, they must exclude its opposite values simultaneously.
Composition with a free relation stays free. A nonempty path of
the original, equal-endpoint exclusions is therefore free unless
the edge labels alternate, in which event it excludes precisely
(first label,last label). The implementation does not treat the
first and last edges of a path as consecutive. Closing a path into
a cycle identifies its terminals: only a linear alternating odd
cycle yields a forbidden unary value. Every disjoint simple cycle
is therefore satisfiable in the link problem. An arbitrary
signed single-exclusion cycle, not necessarily from equal-endpoint
clauses, also has a solution, since after identifying terminals
one pair forbids at most one of the two values.

Let Φ(L)=Σ(deg_L(x)−2). When Φ=0, the link is a union of cycles
and hence cannot obstruct the coloring. When Φ=2, there is just
one component with a branch vertex, because each component has
even nonnegative excess. Suppress its degree-two paths and retain
loops and parallel edges. The kernel has one degree-four vertex
(two loops), or two degree-three vertices (three parallel edges,
or one loop at each plus a bridge). Thus the noncycle component
is:
- A figure-eight (two cycles with just a common vertex): unsatisfiable
  exactly when both cycles yield unary exclusions on that vertex and
  the exclusions differ.
- A theta (three internally disjoint paths with the same two
  endpoints): never unsatisfiable, since the three paths exclude
  at most three of the four endpoint pairs.
- A barbell (two disjoint cycles joined by a nonempty path):
  unsatisfiable precisely when both cycles give unary exclusions
  and the bridge's one forbidden pair is their forced pair.
  If one cycle is free, at least one available terminal pair
  remains after removing at most one pair.

If |V(L)|≤12 and the link is triangle-free, odd cycles have
length at least five. The only unsat-capable figure-eights have
cycle lengths (5,5) or (5,7). For a barbell with cycle lengths p,q
and bridge length k edges the order is p+q+k−1. Hence the choices
are (5,5,k) for k=1,2,3 **and (5,7,1)**. The last one is easily
missed; its bridge has no interior vertex, and the order is
exactly 12. Each listed branch has precisely two (complementary)
unsatisfiable colorings. The independent implication-closure
enumeration in verify.cpp checks all 326448 edge color masks
across 47 theta, 12 figure-eight, 22 barbell, and 9 cycle kernels
through order 12. Supplementary disjoint cycles do not change
satisfiability, by the path result. Lean checks the arbitrary
path relation, signed cycle step, and three-clause theta bound.

## An obstruction on adjacent excess-two vertices

Use the low-dual forest (its vertices are the triangles of F
and each F-edge of codegree two is a dual adjacency). Its
acyclicity and exact signed NAE quotient are the preceding
[math-proofs #179 result](https://github.com/derekblair/math-proofs/pull/179);
the simple cycle recoloring antecedent is credited there to
[Jun Yue, Lemma 2.6](https://arxiv.org/html/2611.07856v1).

At a Φ=2 figure-eight vertex v, its one high edge e=vu of
codegree four has its four triangle incidences paired by the two
cycles in the link. Along either cycle, successive triangles
through v meet on low edges except at the common branch vertex.
Thus the four triangles containing e are endpoints of two
internally disjoint low-dual paths. Both paths have even length
(one less than the corresponding odd cycle length).
If u also had Φ=2, its link with the codegree-four e could only
be a figure-eight and would provide two more paths pairing the
same four terminals. The two sets of path interiors are disjoint:
the first contains v but not u, and the second u but not v.
Their union contains a cycle (it is a subdivision of the union of
two perfect matchings on four vertices, with parallel edges allowed).
This contradicts the low-dual forest. Repeated pairs are included:
two different internally disjoint paths on that pair give a
cycle. Thus no codegree-four edge can join two Φ=2 vertices.

At a Φ=2 barbell vertex, a high edge e has codegree three,
and its link-loop pairs two of the three incidents of e by an
even low-dual path. A figure-eight high edge is consequently
represented in at most two low-dual components, and the same
holds for both barbell high edges. Other codegrees at Φ=2 are
two, and at Φ=0 there is no coloring obstruction at all.

## Global obstruction via signed NAE

**Claim.** If all codegrees of F are at most seven, then some
F-edge belongs to triangles in at least three distinct low-dual
components. In particular, that edge is high and both endpoints
have link excess at least four. The degree bound |V(L)|≤12 is
not needed for this conclusion; the generic Φ=2 classification
above still permits only odd figure-eights/barbells of some lengths.

Treat any low-dual tree with s triangles as its exact signed NAE
clause on its s+2 boundary occurrences (non-low edges). A triangle
appearing in this tree has three graphical edge occurrences,
while its s−1 internal low edges each occur twice. No low edge is
boundary, since its adjacent triangle would be in the same tree.
Distinct boundary variables correspond to distinct original
simple-graph edges; identical signed occurrences can be deleted
and, by the low-dual irredundancy result, there are no opposite
sign repeats in a nontrivial tree. In a one-triangle tree its
three edges are distinct.

Every such clause has at least three distinct variables. Otherwise
there are at most two distinct physical edges on the boundary.
Mod 2, the boundary is the sum of the triangle edge boundaries,
so is an even-degree graph. Since any at-most-two-edge simple
graph is a forest, every boundary edge occurs an even number of
times. With codegree bound seven it can occur at most six times,
so s+2≤12 and s≤10. The union U of these s triangles is then
supported on at most (s−1)+2≤11 distinct graph edges. Yet all its
used edges occur an even positive number of times. At any vertex
of U, its graph of used triangles in the link has positive even
degree at each link vertex (the incidence of the corresponding
radial edge). It has a cycle and is triangle-free, hence at least
four link vertices. Thus U has minimum degree at least four.
K4-freeness implies U has at least six vertices (on at most five
vertices, min degree four would require K5). Therefore U has at
least 12 edges, contradiction.

A signed NAE formula on distinct literals-per-variable within
each clause, every clause having size at least three, is satisfiable
if all variables occur in at most two clauses. Proof: repeatedly
remove a clause with a private variable, remembering to satisfy
it in reverse order later with that variable. At the end any
nonempty remaining components can be viewed as multigraphs on
clauses, each variable an edge incident at its two occurrences,
with fixed signs at the endpoints. There are no loops, but
parallel edges are allowed. Every vertex has degree at least
three. In each connected component choose a cycle and a spanning
unicyclic subgraph containing it (attach a tree forest outward
from the cycle). Assign variables outside the chosen subgraph
arbitrarily. At each off-cycle vertex in leaf-to-root order only
the parent variable is unset; it can be set to satisfy that
clause. Now each cycle clause has two cycle variables unset and
at least one fixed occurrence. If its fixed occurrences disagree,
the clause is already satisfied; otherwise it forbids just one
pair for the two remaining variables, whose signs are arbitrary.
A cycle of such constraints is satisfiable by the signed cycle
lemma. Reinstate removed clauses and choose their private variables.

Apply this to the exact signed quotient of F: it is unsatisfiable,
so some variable occurs in at least three clauses, i.e. different
dual components. An edge incident to a Φ=2 vertex was shown above
to have at most two components containing its incidents; at
Φ=0 the link is trivially extendible and cannot occur in F.
Both endpoints of the identified edge therefore have Φ≥4.

No counterexample realization, whole graph Lean formalization,
or complete order-64 resolution is claimed. The low-excess
link question was prompted by the Gemini/Neon proposed local
classification; the missing C5–C7 barbell is a correction.

Replay:
```sh
c++ -std=c++17 -O2 verify.cpp -o verify && ./verify | diff -u VERIFY.log -
lean LinkPath.lean | diff -u LEAN.log -
```
