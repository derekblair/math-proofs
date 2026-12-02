# All-hexagon cubic maps on the torus and Klein bottle

Every finite simple connected cubic graph polyhedrally and cellularly
embedded on the torus or Klein bottle with every face a hexagon has the
following property. Replace any subset of vertices by triangles, in
any of the possible attachment orders. The resulting graph contains a
simple cycle of length 8 or 16. In particular there is no restriction
on core order or edge-width and no restriction on the marks.

This is also a consequence of a new all-surfaces incidence reduction
plus an explicit finite check. It does not settle arbitrary toroidal
cubic maps, nor unrestricted Erdős–Gyárfás. No priority claim is made.

## Arbitrary-face arbitrary-mark kernel on all surfaces

Let the Euler genus be a and the positive large-face excess be R.
If 8 and 16 are absent after marking, then

    N ≤ 80−40a + 22a + 7R + Σ(d+2) ≤ 80−18a+16R,

where the sum is over faces with d≥7. For orientable surfaces the
term 22a on the first line can be improved to 11a, giving
`N ≤ 80−29a+16R`. For the projective plane the sharper additive
constant 58 is in PROOF.md. All statements here are for the same
simple connected cubic polyhedral cellular setting as that proof.

The hexagon palette and local crossing argument in PROOF.md apply
unchanged: each hexagon not of high H0 type (unmarked with at least
five unmarked hexagonal neighbors) has at least two nonhexagonal
neighbors. Every high hexagon v yields a bundle of two dual triangles
whose five vertices are all unmarked hexagons; the triangles meet
only at v, with alternating half-edges. Their classes x,y in mod-2
homology have intersection pairing x·y=1, so neither is contractible.
For any such triangle T, `|N[T]|≤9` by the argument in PROOF.md
(which used noncontractibility and degree six, not the specific
surface). The closed neighborhoods of the two triangles in a bundle
both contain the center's closed neighborhood of seven vertices.
Therefore the closed neighborhood of a bundle has at most 11 vertices.

Select a maximal family of vertex-disjoint bundles. For any other
high hexagon its own bundle meets a selected bundle; its center is
within one edge of that intersection. Thus all high hexagons are in
the union of the selected closed neighborhoods. If the chosen bundles
are vertex-disjoint, their homology spans are mutually orthogonal:
disjoint embedded curves have zero intersection. Each bundle reserves
a nondegenerate subspace of dimension at least one. If one of its
two classes has self-intersection 1, its line suffices. Otherwise the
two-dimensional span has intersection matrix [[0,1],[1,0]], is
nondegenerate, and reserves dimension two. On an orientable surface
only this second case occurs. Mutually orthogonal nondegenerate
subspaces form a direct sum (pair a putative linear relation against
each summand). The dimension of H1 over F2 for a closed surface is
a. So there are at most a selected bundles, or a/2 in the orientable
case. In particular at most 11a (orientation-preserving case 11a/2)
hexagons are high.

Let T,Q,P,H count faces of degrees 3,4,5,6, L count larger faces and S
be their degree sum. Euler gives 3T+2Q+P=12−6a+R and N=2(F−2+a),
with F=T+Q+P+H+L. Thus after charging every non-high H at least two
nonhexagonal incidences, and writing h for the number of high H0,

    N ≤ 2(12−6a+R+L−2+a) + 2h + 5(12−6a+R) + S
      = 80−40a+2h+7R+2L+S.

Insert the bounds on h and d+2≤9(d−6) for d≥7. This proves the
claimed reductions.

## No marks in an all-hexagon counterexample

The face/edge palette in PROOF.md says every marked hexagon needs
some nonhexagonal neighbor (in fact H3 needs at least four and H4
two). Thus in the all-hexagon case, marks are impossible under
avoidance. The bounds above with R=0 and a=2 give a torus core of
order at most 22 or a Klein core of order at most 44. The dual has
half as many vertices, since the cubic degree count and Euler
characteristic zero give F=N/2. It is a simple triangulation with
all vertex links cycles of length six.

## Exact coverage of the remaining flat quotients

Give each dual triangle unit equilateral shape. Six angles meet at
each vertex so the metric has no cone singularities. The compact
connected surface is complete and locally Euclidean; its simply
connected complete metric cover is the Euclidean plane (develop
charts by continuation; the complete flat simply connected plane
description is the standard Euclidean covering theorem). Once an
initial triangle is placed, its neighbors must reflect across their
common edges and their developing images tessellate the plane as
the regular triangular lattice. Its vertices are (x,y)∈Z² in a
unit basis meeting at 60°, its step vectors are ±(1,0), ±(0,1),
±(1,−1), and each unit cell consists of the triangles
(0,0),(1,0),(0,1) and (1,1),(1,0),(0,1), translated by (x,y).

On the torus all deck maps preserve orientation. The only
fixed-point-free orientation-preserving Euclidean isometries are
translations, so the deck group is a full-rank sublattice of Z².
Enumerate it in Hermite normal form with generators (a,0),(b,c),
a,c>0, 0≤b<a and ac≤11; this enumerates all sublattices of that
index in the fixed basis, without needing to deduplicate isometric
ones. To enumerate the Klein case, its orientation double cover is
a torus, so enumerate the same translation sublattices with ac≤44
(the original number of dual vertices is ≤22, and doubles).
The remaining deck coset is an orientation-reversing involution
on this torus. Any representative upstairs is an affine Euclidean
lattice symmetry x↦A x+t; its linear part is one of six
reflections on the unit 60° basis, and t is any translation coset.
Enumerate all six using the step vectors and det(A)=-1, and all
ac possibilities for t. Require A to preserve the translation
sublattice (test its basis; inclusion is equality by determinant),
and `(A+I)t` in the sublattice. Reject if any vertex, edge, or
triangle of the finite torus cellulation is preserved setwise.
This is precisely the freeness test: a fixed point lies in a
unique open simplex, and conversely an invariant simplex has
an invariant center.

Each orientation-cover or quotient candidate is tested for
noncollapsed distinct triangles, exactly two distinct occurrences
at each edge, connected six-cycle links, and a simple degree-three
primal dual. All of these are necessary for the actual polyhedral
cubic graph being sought. Triangles in a cover of a simplicial
triangulation are again distinct: the lift vertex and the given
original triangle specify one full lifted triangle, and projected
adjacency cannot create repeated vertices; thus the pre-filter on
the tori cannot discard an actual orientation cover of a legitimate
Klein quotient. Quotient construction uses each triangle orbit
once and identifies precisely the paired vertices. The primal
adjacency graph is built by identifying the two triangles over
each edge. This exhausts all residual maps even though equivalent
representations may occur multiple times in the results.

An exact simple-cycle DFS supplies an 8- or 16-cycle in every
surviving finite row, with a checked closed simple path saved in
WITNESSES.json. The running totals are 24 torus lattice rows
(all have 8), 192 Klein affine rows with 8, and 39 remaining Klein
affine rows with 16. There are no exceptional residuals. The
alternative `PROOF.md` gives the previous projective-specific
kernel and its palette; `check.py` verifies that arithmetic.
No surface argument or enumeration is Lean-certified.

## Prior work and replay

The classification of hexagonal tilings on these surfaces is classical;
see [Garijo, Gitler, Márquez and Revuelta](https://arxiv.org/abs/math/0512332).
In particular, the unmarked honeycomb torus cycle result already appears
in [Gebendorfer's manuscript](https://www.researchgate.net/publication/400024915_A_Mechanism_Dichotomy_for_Power-of-Two_Cycles_in_Honeycomb_Toroidal_Graphs_of_Girth_6).
The work here combines the arbitrary-mark and arbitrary-face incidence
reduction with the explicit quotient checks. The older torus case is
included for completeness, not as a discovery. No literature priority is
asserted for the Klein case.

Run `python3 -B check.py` and then run `python3 -B check_flat.py` in a
separate empty replay directory containing a copy of the checker. Compare
its generated `WITNESSES.json` to `base64 -d WITNESSES.json.gz.b64 | gzip -dc` from
this packet. Rows are lattice/affine descriptions, not isomorphism counts.
