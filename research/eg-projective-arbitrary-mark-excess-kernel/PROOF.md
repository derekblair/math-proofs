# Projective Erdős–Gyárfás: a linear excess kernel for arbitrary marks

Let G be a finite simple connected cubic graph, polyhedrally and
cellularly embedded in the projective plane, with N vertices. Mark
any subset of its vertices and replace each marked vertex by a
triangle with the three distinct original attachments. Put

    R = sum (d−6), over core faces of size d≥7.

**Theorem.** If the truncated graph has no simple 8- or 16-cycle, then
`N ≤ 58+7R+Σ_{d≥7}(d+2) ≤ 58+16R`, with the sum counting faces
with multiplicity. In particular for maximum face size 8 this is
`N ≤ 58+16B+24O`, where B,O count heptagons and octagons. This
requires neither a bound on the number of marks, nor a lower bound
on face size beyond simple polyhedrality, nor a bound on edge-width.
It is a finite reduction at each fixed excess, not a verification of
all residual instances and not a resolution of the unrestricted
Erdős–Gyárfás conjecture.

## 1. Hexagonal face states and their restricted adjacency

A simple core cycle of length d with m marked vertices expands
to a simple cycle of each length d+m through d+2m by choosing
independent paths through the replacement triangles. An h-marked
hexagon is therefore possible in avoidance only for h=0,3,4.
For adjacent hexagons with i,j marks and a marked endpoints of their
shared edge, their union is a disk with boundary length 10 and
mark count k=i+j−a. Indeed the shared edge is exactly their
intersection and its endpoints remain on the boundary. For
0≤k≤10 the interval [10+k,10+2k] hits 16 exactly when 3≤k≤6.
This gives the following consequences (the checker enumerates all
the pair endpoint counts explicitly):

* An unmarked hexagon meets no marked hexagon.
* A 3-marked hexagon has no hexagonal neighbor along any edge with
  at least one marked endpoint.
* A 4-marked hexagon has no hexagonal neighbor along a doubly
  marked edge.

On a 6-cycle containing 3 marks there are at least four distinct
edges incident to a mark (the induced graph on marked vertices is
a union of paths, with at most two edges). A 6-cycle with 4 marks
has at least two doubly marked edges (of six edges, at most four
can touch either of the two unmarked vertices). Thus every marked
hexagon has at least two nonhexagonal neighbors. The dual is
simple by polyhedrality, so distinct edges supply distinct
neighbors. Call an unmarked hexagon high if it has at least
five unmarked hexagonal neighbors. An unmarked hexagon that is
not high also has at least two nonhexagonal neighbors, since
it cannot neighbor marked hexagons.

## 2. High hexagons are confined to nine dual vertices

Use the geometric dual triangulation: faces correspond to vertices
and the cubic corners give triangular dual facets with their
actual cyclic incidences. Let v be a high hexagon, and rotate
five consecutive unmarked neighbors into link positions 0…4
of its six-cycle. If a triple of those unmarked neighbors consists
of a consecutive pair and an isolated member (no other
adjacencies between the three), their four faces with v make
a disk. First glue the three faces at the known facial corner,
along a single edge then two consecutive edges; add the fourth
along its sole shared edge with v. By cubicity a common primal
vertex forces a shared edge there; by polyhedrality there are
no additional identifications. Its simple boundary has length
24−8=16 and is entirely unmarked, impossible.

In the dual link, write ij for the chord between the indicated
seats. Applying the preceding exclusion to triples 013, 124,
023, 134 respectively forces

    (03 or 13), (14 or 24), (02 or 03), (13 or 14).

These clauses give two chords whose endpoints alternate in the
cyclic order. If 03 is absent, 02 and 13 alternate. Otherwise
if 14 is absent, 13 and 24 alternate. With both 03 and 14
present those chords alternate. The two triangles consisting
of these chords and their incident edges to v meet only at v,
where the four half-edges alternate; a small local perturbation
makes their mod-2 intersection one. On the projective plane a
contractible closed curve has zero mod-2 intersection with
every closed curve, so both triangles are essential. All three
vertices of each such triangle are unmarked hexagons.

If there are high hexagons, fix one essential triangle C from
the preceding construction. Any such essential triangle through
any high v meets C, because two essential simple closed curves
in the projective plane cannot be disjoint (the complement of
one is an open disk). Since these are embedded dual edges,
meeting implies they share a vertex, so v has graph distance
at most one to C.

The three vertices of C each have degree six. There are
12 incidences of edges from C to vertices outside it. Each
of the three edges of C has two incident triangular facets,
all with third vertex outside C since C is essential. The same third vertex cannot occur on both sides of one edge
of C: two equal facial triangles would require the same pair
to be consecutive on both sides of the six-seat link at an
endpoint of that edge. These six facial incidences force at least six repetitions in the
12 external edge endpoints: a third vertex occurring once
is joined to at least two vertices of C; one occurring twice
is joined to all three. No outside vertex can occur three
times, since triangular facets on the same three cyclic
neighbor pairs would give that vertex a complete degree-three
link and the triangles would fill a disk with boundary C.
Hence each outside vertex occurring t times as a facial third
uses at least t+1 of the 12 edge incidences (and each remaining
outside vertex uses at least one). Thus at most six vertices
are adjacent to C outside C, making |N[C]|≤9. There are at most
nine high hexagons.

## 3. Curvature and size bound

Let T,Q,P,H count core faces of sizes 3,4,5,6; let L count larger
faces and S be their degree sum. Euler and cubicity give

    3T+2Q+P = 6+R,   S = 6L+R,   L ≤ R.

The total available nonhexagon degree is 3T+4Q+5P+S.
Each non-high hexagon consumes at least two such incidences.
Consequently

    2H ≤ 18 + 3T+4Q+5P+S ≤ 48+5R+S.

The count of faces satisfies F=T+Q+P+H+L. Because N=2(F−1),
we obtain

    N ≤ 2(6+R+L−1) + (48+5R+S)
      = 58+7R+2L+S
      = 58+7R+Σ(d+2) ≤ 58+16R.

In the last step d+2≤9(d−6) for every integer d≥7.
If there are no high hexagons the additive 18 can be removed.
For sizes only 7 and 8 in the sum, the exact coefficients are
16 per heptagon and 24 per octagon.

## Scope and comparison

The localized four-hexagon witness and essential-triangle
argument generalize earlier unmarked projective excess work;
the new adjacency/charging step is independent of the number
of marks. The supplied checker verifies only the discrete
hexagon palette, link clauses and constants; graph gluing,
surface localization and incidence proofs are written, not Lean.
See [Culus, 2026](https://arxiv.org/abs/2610.26403) for a separate
large edge-width theorem with a larger permitted cycle length.
The present reduction does not make a priority claim.
