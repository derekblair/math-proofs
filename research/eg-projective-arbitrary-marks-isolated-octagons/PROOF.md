# Partial triangle truncations of projective 5/6/7/8 maps with isolated octagons

Let G be a finite simple connected cubic graph, polyhedrally and cellularly
embedded in the real projective plane, whose faces have sizes 5 through 8.
Assume no octagon shares an edge with any octagon or heptagon. Replace
an arbitrary subset of vertices by triangles with distinct attachments
for the three original incident edges.

**Theorem.** The resulting cubic graph contains a simple cycle of length
8, 16, or 32. There is no restriction on core order, edge-width, numbers of
marks, pentagons/heptagons/octagons, or heptagon or pentagon adjacency.
The restriction on octagon adjacency is essential to this argument.

Write P,H,B,O for primal faces of degree 5,6,7,8 and add a subscript for
the number of marked vertices. The geometric dual is a simple
triangulation by the cubic polyhedral hypotheses. Along any face, all
cyclic edge neighbors are distinct; consecutive neighbors share an
edge, and their two faces and the center make an actual facial dual
triangle at the corresponding cubic primal corner.

A simple length d core cycle with m marks lifts to every integer length
in [d+m,d+2m]; use independently either the short or long path in each
marked triangle. An adjacent pair of face disks makes a disk with simple
boundary of length d+e−2 and mark count i+j−t, where i,j are the face
marks and t is the number of marked shared-edge endpoints. Run the
checker for the exact resulting face and pair palettes in absence of
8,16,32. The original 5/6/7 entries are unchanged; all O contacts are
listed in the replay. Octagons have only O1,O2,O3 in avoidance.

## Local lemmas used (and why they still apply)

We import the following previously proved local exclusions; the
expected hashes pin their exact geometry and enumerations.

* A P5 with five cyclic B4 neighbors is impossible:
  `Peter-EG-RP2-Partial-Truncations-Isolated-Pentagons.tar.gz`,
  SHA-256 `01cb1f81098c3814ca19ce18b8b60ab6fba41698f89a7160d85495be4d388ab8`.
  The proof takes a disk patch or an embedded saturated six-face wheel,
  checking only these selected faces and their own marks.
* H3 with six cyclic B4 neighbors, or B2 with four mixed edges to B4,
  is impossible:
  `Peter-EG-RP2-Partial-Truncations-No-Pentagon-Marks.tar.gz`,
  SHA-256 `266104671906977cb1970a2ef365a1f43b51730791cf546229c370076ef4fb51`.
  The H3 proof uses just the four-face patch and the graph induced by its
  six specified neighbors and itself. The B2 proof uses just its four
  B4 contacts, and in its contractible collar case only the selected
  degree-seven triangle, the lower bound five on every interior dual
  degree and the constraints on marks from its selected faces.
* H3 with six cyclic P1 neighbors, or B2 with four mixed edges to P1
  and all ordinary neighbors in P0,P1,H0, is impossible:
  `Peter-EG-RP2-Partial-Truncations-No-Pentagon-Triple-Marks.tar.gz`,
  SHA-256 `ad5aef1d325a57ce0362d0873dac306a5784ba07f0e464066b55cf2105a0a3b4`.
  The H3 proof uses the selected seven faces only; the B2 proof first
  uses the specified ordinary-neighbor types and min dual degree five,
  then checks the selected B2 and its four distinct P1 only.

In these conditions “mixed” means exactly one marked endpoint.
None of these local statements requires a degree-seven upper bound on
an external, unselected face, and the ambient lower bound remains five.

## Eliminate intermediate types

**P4/P5.** All their neighbors are B4 or O3 by the pair table. If any
is O3, the cyclic neighbor ring must consist entirely of O3 (no
B4–O3 edge by hypothesis), which is also impossible (no O3–O3).
Therefore all these neighbors are B4. A P4 has a doubly marked edge
but can only meet B4 along mixed edges. A P5 is excluded by its
five-B4 lemma.

**H3.** No neighbor is permitted at a doubly marked edge, by the old
table and the new O rows, so its marks alternate. The six mixed
edge neighbors can only be P1, B4 or O3. If one is O3, its neighboring
seat is another one of these types, none of which can meet O3:
P1 is forbidden by the table and B4/O3 by octagon isolation. So there
is no O3. P1 and B4 cannot meet one another, hence the cyclic ring
is uniform. Both uniform cases are excluded by the local lemmas.

**B2.** This face has no O neighbor by hypothesis and the old table
precludes any doubly marked edge. At each of its two marked corners
its two mixed neighbors are either both P1 or both B4, since P1–B4
is forbidden. If the two marked corners have different pair types,
choose their shorter arc around B2 (length two or three).
For distance two their nearer mixed edges are consecutive, so the
P1 and B4 would be adjacent. For distance three the nearer mixed
edges are separated by one ordinary edge whose neighbor W meets
both nearer neighbors. Its edge to P1 is ordinary, since on that P1
the shared edge with W extends away from the unique mark. W is not
an O, by octagon isolation and W–B2, so the P1 ordinary-contact row
forces W in P0,P1,H0,B0, none of which meets B4. Thus the two pair
types coincide. The all-B4 case is already excluded. In the all-P1
case, the same argument for every ordinary edge of B2 consecutive
to a mixed edge forces its neighbor W in P0,P1,H0,B0; B0 cannot
meet B2. If the shorter mark distance is two, the middle ordinary
edge of the three-edge ordinary run is the lone exception to that
argument. Its neighbor meets the low-type neighbors of the two
outer ordinary edges. It cannot be H4,B3,B4, since none meets
P0,P1,H0, nor can it be O by hypothesis. The B2 contact table
excludes any other type besides P0,P1,H0. Thus the all-P1 local
lemma applies and B2 is impossible.

## Eliminate octagons

The small surviving types are P0,P1,H0,H4. Among these, the low types
P0,P1,H0 never neighbor H4. The surviving B0 has no high or O contact,
and B3/B4 have no contact with a low face or octagon.

**O1.** Its two mixed edges meet distinct P1 faces a,b, adjacent at
its marked corner. An O1 sees no B or O, and its cyclic neighbor ring
cannot switch between low and H4 (no such edges), so all neighbors
are low. Any other pentagonal neighbor c must meet both a and b:
otherwise use the induced three-face path c–O1–a (or b). Its primal
disk boundary has length 5+8+5−4=14 and 1 or 2 marks; the mark
on a is the same as on O1 and c has at most one other mark.
The interval includes 16. Every H0 neighbor c must meet at least
one of a,b: otherwise the facial dual triangle O1ab plus leaf c
makes a primal disk of length 8+5+5+6−8=16 with zero boundary marks
(the unique marked corner belongs to all three center faces,
and is interior). Disk gluing is along a single edge or the two
consecutive edges at the known facial corner; cubicity and
polyhedrality ensure no additional intersections.

Hence the six neighbors of O1 beyond a,b all consume at least one
adjacency slot at a or b, and each pentagonal one consumes two.
But each of the two pentagons a,b has exactly three slots after O1
and the other pentagon. Therefore all six other neighbors must
be H0, touching exactly one of a,b, consuming every slot. The
third face at the opposite endpoint of the edge shared by a,b
must nevertheless touch both a,b. It is distinct from O1 by
polyhedrality; whether among the six neighbors or not it cannot
fit the saturated slots. This excludes O1.

**O2.** Its ring consists either entirely of H4, or entirely of
low faces, since its possible neighbors are among P0,P1,H4
and low cannot touch H4. In the low case no doubly marked
contact is allowed, so the two marks are nonconsecutive. This
gives exactly four mixed edges, paired consecutively at the
marks. Those four neighbors have to be P1 and the four ordinary
neighbors P0. But P0 faces form an independent set by the
pair table, so the four P0 in a cyclic ring of eight force
alternation, contradicting the two consecutive P1 at each
marked corner. Therefore every surviving O2 sees only H4.

**O3.** Its only remaining possible neighbor type is H4,
directly from its row of the pair table.

The set of high types H4,B3,B4,O2,O3 is now isolated from the
complement (P0,P1,H0,B0). Curvature gives P=6+B+2O>0, so the
complement is nonempty. Dual connectedness excludes the high
types. Thus no octagon remains in avoidance. The already verified
all-mark 5/6/7 theorem now closes the proof:
`Peter-EG-RP2-All-Partial-Truncations-567.tar.gz`, SHA-256
`02481e0e0e328acf933f54822dc689b5f8a9d97b40e527c5f9d0ff6037f5d7fd`.

## Verification scope

The standalone Python checker reproduces the exact face/pair
palette and the few new witness intervals. The surface geometry
and local-to-global combination are written arguments, not Lean.
This extends a restricted 5/6/7 result to an unbounded 5/6/7/8
class and does not settle unrestricted Erdős–Gyárfás. We make no
priority claim. [Culus (2026)](https://arxiv.org/abs/2610.26403)
gives a different projective theorem with no face-palette restriction
at high edge-width.
