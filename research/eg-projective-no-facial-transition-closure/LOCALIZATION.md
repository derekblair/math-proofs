# Projective 5–8 cores: actual octagon triples off the low-octagon region

Let G be a finite simple connected cubic core with a polyhedral cellular
embedding in the real projective plane and face sizes 5,6,7,8. Mark any
subset of its vertices and replace each by a triangle with distinct
attachments for the original edges. Call a nonoctagonal face low if it
is a pentagon with zero or one mark, or an unmarked hexagon or heptagon.
Let J be the induced dual adjacency graph of octagons with a low
nonoctagonal neighbor.

**Theorem.** If no core corner is incident to three octagons of J,
the resulting graph contains a simple 8-, 16-, or 32-cycle. Actual
three-octagon corners may involve one or two octagons of J; the other
octagon has no low contact. There is no requirement on other facial or
nonfacial octagon triangles, the high octagon region, octagon–heptagon
contacts, number or placements of marks, edge-width, or order. The
condition on J is relative to the given actual marks; this is not yet
the unrestricted projective max-8 or unrestricted Erdős–Gyárfás claim.

This is a localization of the previous fully checked no-facial-all-O
proof, [complete no-facial result](closure/PROOF.md), `Peter-EG-RP2-No-Facial-Octagon-Transitions-Closed.tar.gz`,
SHA256 `6ef02f475fa0aac70f2e232b999392b63669fa6cc2117bb1b447639851f6e092`.
That packet links and pins the exact uniform-low O1/O2 patch arguments,
transition topology, no-facial marked palette and contractible ear
controls, and the final exact no-transition checks. We justify that
each step is valid when confined to J; no finite rerun on a larger
selected pattern is needed.

## High proxy colors

In avoidance of 8,16,32 the unrestricted exact pair palette leaves
only P0,P1,H0,H4,B0,B3,B4,O1,O2,O3. Among the nonoctagons, low
types are exactly P0,P1,H0,B0; H4,B3,B4 are high. In the complement
of J assign every octagon the proxy color high as well. Such an
octagon has no low nonoctagonal contact by the definition of J.
The exact pair table forbids low–high nonoctagonal contacts.
Thus **there is no low–high edge in the complement of J**.
Also O3 cannot touch low by the pair table, so J consists only of
O1 and O2, with the same pair palette as before (O1–O1 forbidden,
O1–O2 ordinary, O2–O2 at most mixed).

Around a J octagon its neighboring J seats are never consecutive:
those neighbors and the center would give a facial triple from J.
Their cyclic positions number at most four and are all distinct
by polyhedrality. Every J–J shared primal edge has a third face
outside J at both ends; the face may be a nonoctagon of either
color or another octagon of proxy color high. Both third faces
are distinct by polyhedrality, since the same face at both ends
would share two distinct edges with one of the octagons.

In the reduced cyclic link omitting J seats, any two originally
consecutive complement neighbors touch each other and cannot
have opposite colors. Each remaining successive pair crossing a
deleted J seat has colors given by the two third faces of its
shared edge. Therefore the opposite-color J–J edges are counted
exactly by cyclic color switches, with even degree at each
J octagon. No need to omit or forbid consecutive **outside-J**
octagon seats; each of these is simply high. Propagation along
the two sides of a transition cycle still uses the same actual
dual triangular facets: if one of their third faces is a
proxy-high octagon, it is the same high face for both ends.
Thus transition cycles are two-sided and contractible as before.

## Transfer of all local witnesses

Every selected octagon in the previous star/path, triangle+leaf,
degree-four bowtie, and final ear-cycle patches is now selected
from J. Their pair contacts are unchanged and no three selected
faces share a corner, by the theorem's actual-triple hypothesis
on J. This is exactly the geometric requirement for their
positive primal gap cover. Any optional outside octagon is
unselected; touching two selected J faces at a corner merely
gives the ordinary endpoint of their shared primal edge, not a
triple-selected corner. The star, mark-bit and induced-small-
cycle arithmetic is unaffected. The proof that four J rungs
are alternating still holds since no two J seats are consecutive;
they cover all eight perimeter vertices. Therefore the same
bounded-degree, unique contractible triangle at a degree-three
O2, disjoint-triangle and transition-ear controls hold within
this J. All disk Euler applications use a lower degree bound
of five on *every* full dual interior vertex; complement octagons
have degree eight, so they do not spoil any such application.

For an entirely low rim of a selected induced contractible
triangle/square of J, every nonselected complement contact
(including all proxy colors) is low along that rim. Any extra
octagonal neighbor there must be in J (if outside J it would
be high), and can only occupy an interior seat of the arc,
never next to a selected J rung in the full link. This is
exactly the enlarged three-/four-octagon collar assumption
used to exclude low short chords and length-3/4 transitions.
The same finite low flank and pentagon-detour tests apply.
The tests do not require any high-side contacts to be
nonoctagonal or any exterior face to be selected. In the
C5 theta patch each sector between selected J edges is
monochromatic in the new complement colors (no extra
transitions at an octagon already on its transition cycle).
A proxy-high octagon is allowed in the high portions, whose
beyond-rim marks are not tested. Thus the final color filter
and exact patch witness apply without modification.

For clarity, the uniformly low octagon exclusions likewise
transfer. By "uniformly low" now mean that all its outside-J
neighbors have low complement color; then they are exactly
nonoctagonal low types, with no proxy-high octagon. A low O2
has at most one P0 neighbor (two P0 with it give a length-14
disk with two marks). Its two marks cannot be consecutive
(no low, O1 or O2 contact accepts a double-marked edge), so
at least three of its four ordinary shared edges are into J.
The earlier induced triangle+leaf ledger forces its uniform-
low triangle ear, excluded by the enlarged low C3 collar;
every nonoctagonal flank there stays low and any extra octagon
on the chosen side is a J contact. A uniformly low O1 has
its marked P1 pair as before, and at most two O2 partners
in J in nonconsecutive seats within 4…7. The exact zero/one
O2 ring check and the two-neighbor slot argument depend
only on those selected ring faces and their labels, not
on the partner's color. The remaining complement neighbors
are the same P0/P1/H0/B0 as before. Thus no uniformly
low octagon remains.

## Conclusion

Repeating the no-facial proof with the localized J and
proxy-high class eliminates all transition cycles. Its
last five-/six-ear checks are invoked on the same selected
patterns, with no patch change. Every J octagon then has a
monochromatic complement link; it must be low because it
has a low nonoctagonal neighbor by definition. The uniform-
low exclusions force J empty. All surviving octagons are
therefore proxy high. They cannot meet the low faces, nor
can any high nonoctagon. Euler gives pentagons in the low
class, so dual connectedness excludes all octagons from an
avoiding graph. The pinned arbitrary-mark 5/6/7 theorem
supplies the final cycle.

The exact finite checks are those of the pinned no-facial
packet and dependencies; extract with a fresh manifest
audit and use their documented `bash check.sh` entrypoints.
The color-localization and geometric proofs are written,
not Lean-certified; no priority is asserted.
