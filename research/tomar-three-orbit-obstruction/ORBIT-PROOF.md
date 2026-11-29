# A two-line obstruction for regular three-orbit resolutions

## Claim and scope

Let a Kirkman triple system on 27 points have its 13 original
parallel classes labelled by the points of PG(2,3). Start with an
orthogonal resolution of one line (L), in the sense of Tomar
[Definition 3.3](https://hexagonmath.org/pdf/2611.00389v1). Label the
nine point positions off (L) and the nine auxiliary classes of
its resolution by the same group (G), where (G=mathbb F_3^2)
or (G=mathbb Z_9). Assume its 27 free-point permutations form
three distinct regular translation-conjugate orbits under
[
 f_{i,t}(p)=f_i(p-t)+t qquad (i=0,1,2, tin G).
]
This is the template used for one example in Proposition 7.8 of
Tomar, [*Subplanes of order 3 and maximal arcs in projective planes
of order 12*](https://hexagonmath.org/2611.00389v1).
If (Gamma_L) is not the union of three nine-vertex complete
components, then **no distinct second line has an orthogonal
resolution compatible with this first resolution**. In particular
the template cannot supply three concurrent pairwise compatible
nonsplit resolutions. We do not assume or classify how the four
triangle factors of (Gamma_L) are chosen.
This claim only covers the explicit three-orbit hypothesis; an
arbitrary KTS(27), much less an order-12 projective plane, is not
known to have it. It is not a resolution of the all-nonsplit
problem or of the order-12 problem.

## Reduction to 118 first-resolution data sets

A free point sends a base-role position (p
otin L) to the index
of the auxiliary class which contains its (p)-block. This is a
permutation: each auxiliary class contains exactly one block
through that point, and this block has a unique base role. Any two
of the 27 permutations agree in at most one position, since they
can belong to at most one common Steiner triple. Each pair
((p,c)) occurs in exactly three permutations—the points of the
unique base block in position (p) in auxiliary class (c).

Write (g_i(p)=f_i(p)-p). Conjugating the representative by a
translation shifts the input of (g_i). Autocorrelation and
cross-correlation reduce to
[
 #{(x,y):g_i(x)=g_j(y), x-y=t} leq 1
]
for all (t) if (i
e j), and for nonzero (t) if (i=j).
For each displacement value (v) its total occurrence count over
the three length-nine words is three. These tests are equivalent
to the pair-agreement and point counts for this template. A word
passing the autocorrelation test has no nonzero period, so every
orbit has nine elements. Representatives come from all (9!)
permutations, normalizing each word to its least translated
input shift, which changes no set of 27 permutations.
Then choose two distinct representatives and get the exact
multiset of the third by subtracting their frequencies from
three in each coordinate. Check all remaining representatives
of that multiset and all cross-correlation constraints.
The C++ source uses only these straightforward finite loops.

If all three displacement words are themselves bijective, no two
distinct maps in the same orbit agree and the nine cross shifts
between each pair of orbits must give one agreement each. Then
the orbit sets are exactly the three components (K_9), so this
case need not be retained. Of the other 9,552 (G=mathbb F_3^2)
triples, 768 still have split graphs, 7,488 have a connected
graph and 1,296 have component orders (9+18). The 4,914 nontrivial
(G=mathbb Z_9) triples all have connected graphs. Thus the total
retained raw nonsplit size is 13,698.

We reduce by simultaneous group automorphism on both position
and auxiliary indices, global displacement translation, independent
input shifts of the three representatives, and reordering the
three different orbit representatives. The automorphism acts
on both positions and auxiliary classes, a global displacement
shift renames only auxiliary classes, and reselecting individual
representatives permutes the points within an orbit. These
symmetries preserve all the packet questions since all possible
off-(L) roles of a second line are tested. The reduction
checks each full enumerated symmetry orbit against the raw data.
It leaves 118 nonsplit representatives (27 elementary, 91 cyclic).
The replay independently builds each incidence table and graph
from the 27 permutations; it validates the pair and cell counts.

## The two-packet clash

For a second line (L') the lines share exactly one base role
in PG(2,3). Hence (L') contains one of the four (L)-roles
and three of the nine off-(L) roles. There are (84) possible
triples of these off-line choices. Any class of a compatible
orthogonal resolution of (L') contains one off-(L) block
from each of the other six off-(L) roles, and three blocks from
roles on (L). The six blocks are disjoint and have distinct
auxiliary indices in the first resolution, by compatibility.
Call those six blocks a packet. Its nine unused vertices must
be tiled by three triangles of (Gamma_L), since every
(L)-role block is a triangle there. This does not depend on
knowing the four original roles' assignment to the triangles.
Using only the edges belonging to at least one graph triangle
in this part of the computation is harmless: that subset
retains every original graph triangle and adds none.

All nine packets of the hypothesized second resolution must
partition the 54 selected off-(L) blocks. The C++ packet
generation tries every choice of one block per selected role,
retaining only disjoint blocks with different first indices
and at least one exact triangle tiling of their residual nine
points. It then checks exact 54-block cover by those packets.
The independent Python replay uses nine sorted role lists
rather than the C++ skip/choose enumeration, and compares
every surviving case. There are 2,757 viable packet occurrences
over all 118×84 representative cases, and 24 masks admit any
projected cover. These masks give exactly 36 projected covers.

For each projected cover, the Python replay finds two of its
packets for which every triangle tiling of the first residual
set shares a graph edge with every tiling of the second.
If they used different Steiner triples on this edge, the
edge's two points would be covered twice, violating the Steiner
property. If the involved triples were actually the same block,
two classes of the same second resolution would repeat that
block, violating its partition requirement. Thus the projected
cover cannot extend. This prunes all 36 covers without a
factorization search on the original graph.

## Verification

The cold script rebuilds the orbit enumerator and the independent
packet search, rechecks all 118×84 projected cases in Python and
regenerates the literal 36 terminal obstructions. `OrbitTileLean.lean`
verifies the mathematically defined residual triangle tilings (in
canonical order) for all 36 terminals, and proves that every such
left/right pair shares an edge. The lemma `OrbitTile.listed`
proves completeness of the local recursive enumeration for its
canonical tiling relation. This computation uses ordinary
Lean kernel `decide`, with axiom audits only `propext` and
`Quot.sound`. The global orbit and projection reduction is a
written finite algorithm with executable replay; it is not an
end-to-end Lean verification of those larger stages. No external
catalogue or solver is needed. The run used Lean 4.27.0 and
Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
