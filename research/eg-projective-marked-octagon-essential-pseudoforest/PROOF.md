# Projective octagon pseudoforests with arbitrary partial truncations

Let G be a finite simple connected cubic graph polyhedrally and
cellularly embedded in the real projective plane, with face sizes
5, 6, 7, 8. Suppose no octagon shares an edge with a heptagon,
and the adjacency graph of octagons is a triangle-free
pseudoforest: each component has at most one simple cycle,
and any such cycle is essential in the given dual embedding.
In particular any octagon forest is allowed. Mark
any subset of core vertices and replace each by a triangle with
three distinct original attachments.

**Theorem.** The resulting graph has a simple cycle of length 8,
16, or 32. No upper order, edge-width, mark-count, octagon-count
or heptagon-adjacency assumption is made.

Write P_i,H_i,B_i,O_i for faces of degrees 5,6,7,8 with i marks.
A simple core cycle of length d with m marks gives all lengths
in [d+m,d+2m], by independent short or long paths through the
replacement triangles. In particular, no occurrence of 8,16,32
forces the palette checked by check.py. For adjacent faces of
degrees d,e with i,j marks and t marked shared-edge endpoints,
their disks share just that edge; the boundary is simple,
of length d+e−2 and with i+j−t marks. This gives all pair
constraints used below. The geometric dual is a simple
triangulation, so the cyclic list of neighbors across each
face's edges has distinct vertices, and consecutive neighbors
are adjacent by the common cubic corner. Conversely any two
primal faces sharing a vertex must share an edge there, since
both use two of the same three incident edges.

## Prior local eliminations under the pseudoforest hypothesis

We use exact previously proved local exclusions, not any
upper-degree hypothesis on unselected faces. The complete
reduction and provenance are in the [isolated-octagon proof](../eg-projective-arbitrary-marks-isolated-octagons/PROOF.md),
`Peter-EG-RP2-Arbitrary-Marks-Isolated-Octagons.tar.gz`,
SHA-256 `e7b65770b04568a053a1e6c4b14823a2d7595e986cfbdfa5c389323afdda8908`.
Here is the full list of checks that its initial elimination
arguments still apply when octagons can share an edge.

* P4/P5 have neighbors only B4 or O3. Since there is no
  octagon–heptagon edge, consecutive ring seats cannot switch
  type. A ring all O3 would be an octagon cycle bounding the disk formed
  by the center's five known triangular facets, contradicting
  essentiality. Hence all seats are B4. P4 would require a double-marked
  edge but only its mixed contacts with B4 are legal. P5 all
  B4 is excluded by the previous wheel lemma.
* An H3 has no permitted double-marked edge, so alternates.
  Its mixed neighbors are P1,B4,O3. An O3 seat would have an
  adjacent seat in the same palette; P1–O3 is forbidden by
  the table and B4–O3 by hypothesis, so both consecutive
  seats on each side of any O3 seat must be O3. The ring would then be an octagon cycle bounding the disk formed
  by the center's six known triangular facets, again impossible. The remaining
  ring is all P1 or all B4 because these cannot meet; either
  is excluded by the corresponding previous H3 wheel lemma.
* A B2 still has no O neighbor at all. Its own pair table,
  its original P1/B4 mixed-neighbor alternatives, and the
  table on any ordinary neighbor across its edge are exactly
  as in the prior proof. For completeness, a B2 cannot have
  consecutive marks, and at each marked corner its pair is
  both P1 or both B4. Distinct pair types are impossible:
  along the shorter arc between the two marks the pairs
  either have directly consecutive P1/B4 seats or have
  one intervening ordinary neighbor. That neighbor is not
  octagonal and its ordinary contact with P1 places it in
  P0,P1,H0,B0, none of which touches B4. Uniform B4 pairs
  are excluded by the old B2 lemma. For uniform P1 pairs,
  the same ordinary contact condition makes each neighbor
  at the side of a mixed edge P0,P1,H0 (B0 cannot meet B2).
  If there is a remaining middle seat in the three-edge
  ordinary run, its neighbor touches these low neighbors
  and is not O, so it also is low by the pair table. The
  old B2 all-P1 exclusion applies.

The B4/P1 wheel and collar lemmas in that companion use only
the indicated selected face patches (or the lower bound five
on external dual degrees), so their scope is unchanged.
Both pentagon types P0 and P1 and unmarked H0 are low.
The sole surviving nonoct type that can be adjacent to an
octagon and is not low is H4, which we call high. By the
pair table a low face never shares an edge with H4. There
is no O–B edge by hypothesis, B0 sees only low and B0,
and all B3/B4 neighbors are among H4,B3,B4.

## A two-color transition invariant on octagon edges

The octagon graph is triangle-free by hypothesis.
Thus no two consecutive seats of an octagon's cyclic link
can both be octagons. Every octagon has nonoctagonal seats,
and every O–O edge has nonoctagonal third faces at both
endpoints. Those third faces are distinct by polyhedrality:
if they were the same face, it would share two different
edges with each octagon at the two endpoints. More
explicitly, the two edges used with a given octagon are
different edges immediately preceding and succeeding the
shared edge in its simple length-eight boundary.

Label a nonoctagonal seat L or H according as the neighbor
is low or H4. Consider the reduced cyclic list after
deleting the octagonal seats. If a successive pair (in the
reduced list) was adjacent in the full list, it cannot
switch color because its two faces meet. Otherwise exactly
one deleted seat intervenes. Its O–O edge has the two
flanking seats precisely as the third faces at its two
endpoints, so that reduced-list step switches color iff that
edge has one L and one H third. Call these edges transition
edges. At each octagon the number of incident transition edges
is the number of color switches in its reduced cyclic list,
which is even. In a finite tree no nonempty edge subgraph
is even, and in a finite unicyclic component the only nonempty
even subgraph is its unique cycle (all tree edges are bridges,
which cannot lie in an even subgraph). Suppose therefore that
one octagonal component has its entire unique cycle C made of
transition edges.

At a vertex of C the two incident transition edges split
the cyclic link into two arcs. As one follows either arc,
between any consecutive retained nonoctagonal seats there
is no transition, so that arc has a single color. There is
at least one nonoctagonal seat on each arc: the two incident
octagon seats cannot be consecutive, by triangle-freeness.
The two arcs have opposite colors because the cycle edges
are transitions. Choose a small disk at each vertex and a
thin strip along each cycle edge in the dual embedding.
The two color sectors of each disk are separated by the
cycle arcs. For a cycle edge uv, its two incident triangular
dual facets have nonoctagonal third vertices; one low and
one high. The sides of the strip are correspondingly labeled
by their incident facets. The same triangular facet abuts
the matching sector at both u and v, because it gives the
first flank along that edge in each vertex's rotation.
Consequently the strip labels attach to the same color
at both ends, and this holds along the entire cycle. The
regular neighborhood of C thus has two distinct boundary
components, one of each color. Equivalently C is two-sided.
But any essential simple loop in RP² is one-sided, whereas
C is assumed essential. This contradiction excludes every
transition edge.

It follows that at each octagon all nonoct neighbors have
one color. The color agrees at both ends of any O–O edge,
since each endpoint of that primal edge supplies a third
face common to the two octagons. Hence an entire octagonal
component is uniform L or uniform H.

## There is no low octagonal component

O3 cannot be low: once P4/P5 and H3 are removed, its only
possible nonoct neighbor is H4, and there is at least one
such nonoct seat.

If a low O2 exists, its two marks must be nonconsecutive:
none of P0,P1,H0,O1,O2 permits a double-marked shared edge
with it. Thus exactly four of its edges are ordinary (have
no marked endpoint). The only possible low ordinary contact
of O2 is P0. Yet it can have at most one P0 neighbor. Indeed,
P0 faces are independent: two meeting P0 disks give an
unmarked 8-cycle by their shared-edge boundary. Any two
P0 neighbors would therefore give an induced dual path
P0–O2–P0. The two leaf disks share no vertex, since in a
cubic map a shared vertex would force a common edge. They
glue one at a time along their respective single shared
edges with O2, making a disk with simple boundary of
length 5+8+5−4=14 and exactly two marks. Both shared edges
are ordinary and there is no triple-corner intersection;
the two marks of O2 stay on the boundary. The interval
[16,18] contradicts avoidance. Consequently at least three
of the four ordinary edges go to octagons, and every low
O2 has degree at least three in its octagon component.

A low O1 has a marked corner with P1 neighbors a,b: O1–O2
cannot be mixed, O1–O1 is forbidden, O3 is not present in its
component, and its only low mixed contact is P1. The a,b
are distinct and adjacent at the marked corner. For any
other low pentagonal neighbor c, c must meet both a and b.
If c were nonadjacent to one of a,b, the induced three-face
path through O1 makes a disk along two edges, of length 14
and with one or two marks (the P1 in the pair shares
the O1 mark; c adds at most one); this lifts 16.
Every H0 neighbor other than a,b must meet at least one
of a,b, for otherwise add it as a leaf to the facial
O1ab triple. The triple is a disk obtained by first
gluing along a single edge, then along two consecutive
edges at the marked corner. Adding its hexagon leaf
is along a single edge. Cubicity and polyhedrality exclude
extra face contacts. Its resulting boundary has length
8+5+5+6−8=16 and zero marks, since the O1ab corner is
interior. Thus each extra P consumes two distinct adjacency
slots among a,b, each H0 at least one, while a,b have
precisely six slots in total beyond each other and O1.

If O1 has octagonal degree zero, its six extra neighbors
are low; any extra P overfills the slots. Otherwise all
six H0 would have exactly one slot each, exhausting them.
But the opposite corner of the a–b edge has a distinct
third face touching both a,b, impossible.

If O1 has degree one, its octagon partner must be O2.
This shared edge is ordinary and has two distinct third
faces at its endpoints. Both are low pentagons, since
O2 cannot touch H0. Neither third face can be a nor b:
O2–P1 requires a mixed edge whose marked endpoint would
be that P1's unique mark, the same vertex as the O1 mark.
Then the three faces O1,P1,O2 would share that marked
corner and the O1–O2 edge would have a marked endpoint.
A second O1–O2 edge at that mark cannot exist by
polyhedrality, so this contradicts its ordinary contact.
The additional five nonoctagonal neighbors besides a,b
therefore include at least two extra pentagons, using at
least seven slots among a,b; impossible.

We have shown every low O1 has octagonal degree at least two,
and every low O2 at least three. A finite nonempty
pseudoforest component of minimum degree two must be a
cycle: its mean degree is at most two and any connected
graph all of whose vertices have degree two is a cycle.
It then contains only O1, since O2 needs at least three
neighbors and O3 cannot be low. But O1–O1 is forbidden
by the pair table. Thus there is no low octagonal
component.

The widening is topological: noncontractible octagon-only
cycles, including with arbitrary trees attached, are now
allowed. No case with a contractible octagon adjacency cycle
or octagon–heptagon contact is asserted.

## Finish

All remaining octagons have only high nonoctagonal neighbors
and are in components of that type. H4,B3,B4 cannot meet
P0,P1,H0,B0, and neither can those octagonal components.
Euler gives P=6+B+2O>0, hence the low/complement class
is nonempty. The dual is connected and cannot split into
these two classes, so all octagons are absent in avoidance.
The [arbitrary-mark 5/6/7 theorem](../eg-projective-all-567-partial-truncations/PROOF.md)
(`Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA-256
`02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`)
finishes.

The checker verifies the finite local tables and intervals; the
topology and parity reductions are written, not Lean. This does
not settle the full projective 5–8 case or unrestricted Erdős–Gyárfás.
