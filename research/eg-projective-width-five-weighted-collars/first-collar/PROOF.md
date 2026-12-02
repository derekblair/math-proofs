# Edge-width five: the pentagram switch and its weighted collar

Let G be finite simple cubic and 3-connected with a cellular
embedding in the real projective plane, face-width at least
three, and edge-width exactly five. By the cubic polyhedral
embedding criterion (see Culus §2, citing Mohar–Vodopivec),
this embedding is polyhedral. Let C be a shortest essential
cycle. This packet proves an exact cut/port reduction and a
new local scope: if the five original faces incident with C
have length at most nine, G contains a cycle of power-of-two
length, unless all five are hexagons and the five faces adjacent
to the inner collar from its disc side have lengths at least
fourteen. With a local bound ten in the first collar, exactly
five weighted-rim orbits are not eliminated by the small ring.
All residuals are necessary local data only, not realized
whole counterexamples. Full edge-width five remains open here.

Primary references:
- Culus, *Power-of-two cycles in projective cubic graphs of large
  edge-width*: https://arxiv.org/abs/2610.26403 .
- Heckman–Krakovski, *Erdős–Gyárfás Conjecture for Cubic Planar
  Graphs*, Result 1.2:
  https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i2p7 .

## The signed cut and actual face-width

In the spherical orientation double cover the lift of C is a
single 2e-cycle, e=|C|, with deck action a shift by e and an
exchange of its two disc sides. It is isometric: a shortcut
of length less than the shorter boundary distance r≤e between
two lifted boundary vertices, followed by the arc of length
e−r to the first vertex's deck twin, gives an essential closed
walk of length less than e. Such a walk contains an essential
simple cycle by splitting at repeated vertices. This rules
out shortcuts and in particular boundary chords.

Each seam lift vertex has one spoke off the seam. Fix a lift
indexing 0..2e−1. In a chosen disc exactly one of the two
vertices i and i+e carries its spoke into the disc (by the
deck exchange and cubicity); call it an active port. Write
the bit s_i for the side of the spoke at representative i.
A collar noose can travel once longitudinally around C with
side b_i in the arc approaching vertex i and b_{i+1} on exit,
using b_e=1−b_0 because of the Möbius twist. At vertex i it can
avoid graph intersection if both side bits agree and that
side is opposite the spoke, and otherwise use at most one
intersection: change sides through the vertex, or stay on
the spoke side while crossing that single spoke. Small
disjoint vertex neighborhoods and narrow edge strips realize
these local arcs as a simple essential curve; its projection
travels once around the Möbius collar and only the chosen
vertices or spoke branches are touched. Thus
sum_i [b_i != b_(i+1) or b_i=s_i] bounds face-width above.
In general choosing one switch and the better constant side
elsewhere gives fw≤ceil(e/2), so e=3,4 cannot occur in a
polyhedral cubic projective map.

At e=5, enumerate 32 signed masks and test the 32 noose side
masks for each. The only signs whose minimum cost is at least
three are the two alternating signs. The active lift positions
then alternate with inactive ones around the 10-cycle. Their
projections in signed cyclic order form the pentagram,
the complement of base C5. This finite test requires no
presumption about the action of signed rotations.

## A true three-connected planar comparison graph

In either disc suppress the five inactive boundary vertices
to obtain a simple cubic plane graph P on the same interior
and five boundary ports. The five new outer edges join the
signed pentagram order; their original lift path lengths
are two, not one. Suppression creates no multiple edge:
an off-seam chord between two ports is forbidden by the
isometry. The interior of the cut disc maps bijectively
on G minus C and is connected. Indeed, any component
would have at least three C neighbors by 3-connectivity,
and the five distinct port stubs cannot attach to two such
components. The same property yields 3-connectivity of P:
if two removed vertices are ports, the intact interior
connects every surviving port by its stub. If at most one
removed vertex is a port, the remaining outer ring is
connected, and an interior component with no surviving
attachment would also separate original G under those
at most two vertex deletions. All faces of this cubic
3-connected plane graph are therefore polyhedral.

Internally disjoint non-boundary paths of P map injectively
into G; the outer unit edges of P are not claimed to map.
Any cycle other than the outer pentagon uses 0,2 or4 port
stubs. Zero gives an interior cycle of unchanged length.
For four ports, their interior matching is noncrossing in
signed order. Relabel the base order to 0,1,2,3,4 and the
unused port to 4. Signed order is 0,2,4,1,3. On the four
used ports, the two possible interior pairings are
C'=02|13 and B=12|30. For B the completing seam
matching in P is C', length 2; in G choose 01|23,
also length 2. For C', the completing P matching is B,
length 3; in G choose B, also length 3. In each case
the two arc paths in G are disjoint and the different
matchings form one simple cycle. The unused port can be
an internal seam vertex and has no used stub, so creates
no collision. Thus all four-port cycles transfer length.

The two-port case does not transfer automatically:
for signed-adjacent endpoints the possible outer lengths
in P are 1 or 4 versus 2 or 3 in G; for signed-nonadjacent
endpoints the lists reverse. The pentagonal prism P with
one outer square and the Petersen switch gives an explicit
shift of a planar 4-cycle to lengths 5/6 on this same
interior route. It is not a counterexample to the target.
In any width-five counterexample, every Heckman–Krakovski
power witness in P must be a two-port cycle of this type.

Under avoidance no two ports share an interior neighbor:
a length-two path would violate the signed seam isometry
at a signed-nonadjacent pair, or give a 4-cycle with a
base 2-arc at a signed-adjacent pair. Likewise a length-four
interior path between signed-nonadjacent ports gives an
8-cycle with the base long 4-arc. Thus interior distances
are at least 3 for signed neighbors and 5 otherwise.
Every 4-cycle of P would be a single signed edge with
interior route length3. Two such routes on disjoint pairs
are disjoint (their two inner vertices are their distinct
port neighbors) and give a base 8 via the four-port rule.
On consecutive pairs they concatenate at the shared port's
neighbor into a length-four route between nonadjacent
signed ports, also giving base 8. Thus P has at most one
4-cycle; if present it is a facial quad at the outer edge.
Its bounded side can attach to the rest of P only through
the two nonouter vertices, so a nonempty interior would
contradict 3-connectivity.

## The weighted Petersen collar

In P the five faces incident with the outer pentagon each
touch that pentagon in exactly one edge. In the disc before
suppression each therefore uses one 2-edge seam arc. After
quotient those five arcs are the five consecutive length-two
arcs of base C, each corresponding to a signed adjacent
pair of ports. Two nonconsecutive faces in the signed rim
share one base seam edge after quotient. By original
polyhedrality they cannot already share an interior edge
or vertex (which would be an additional intersection).
Consecutive signed faces share exactly their common port
stub in P, by cubicity and P polyhedrality. Consequently
remove the port stubs from the inner sides of these faces:
one obtains a simple interior cycle R through the five
distinct port neighbors u_i, with five path segments of
positive integer lengths l_i. This has no unintended
coincidences between segments. The original face size of
each seam-incident face is l_i+4.

The selected subgraph of G is a Petersen graph with its
inner 5-cycle edges subdivided to lengths l_i, and all
rungs and outer pentagram edges of unit length. Each simple
cycle in the underlying graph lifts to one actual simple
cycle with the corresponding integer sum. The exact check
finds 57 different linear forms, with all-unit cycle counts
5:12, 6:10, 8:15, 9:20. Among all l_i in [1,5], only
(2,2,2,2,2) avoids every power length in that ring. Among
l_i in [1,6], the 22 raw misses have exactly five dihedral
orbits:
(1,2,6,6,5), (2,2,2,2,2), (2,6,6,6,6),
(5,6,6,6,6), (6,6,6,6,6).
This is a necessary local arithmetic obstruction, not
assertion that any such tuple is globally realizable.

For the special all-hex interval l_i=2, each midpoint w_i
of an R segment has exactly one inward edge; every other
R vertex has its outgoing port stub, so no inward edge.
In the 15-vertex exterior cap the exact path length sets
between inward ports of distance one and two in their
cyclic order are {2,5,6,...,13} and {4,5,...,14}. Any simple
path strictly interior to R apart from endpoints can be
joined to any one such cap path with no other intersection,
so avoidance forces respective interior lengths at least
12 or 13. The strict interior of R is connected: any
component attaches to at least three of the five inward
ports by original 3-connectivity. The same cut argument
used above shows that suppressing the five nonport boundary
vertices of this inner disc gives a simple 3-connected
plane graph with outer pentagon; there is no direct inner
port edge by the distance guard. Hence each adjacent inner
face in the original map has one 2-edge R arc and an inner
connector of length at least12, for face length at least14.
This proves the stated second-collar scope. No general
elimination of the surviving unbounded inside patch is
claimed, and neither the main conjecture nor Lean proof.

The entire exact arithmetic and ring replay is a short,
standalone Python check (no external solver).
