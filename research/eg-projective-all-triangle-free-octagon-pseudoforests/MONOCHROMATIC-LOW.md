# Monochromatic low octagon components cannot occur

Use the simple connected cubic, polyhedral cellular projective-plane
core setting, arbitrary partial triangle truncation, and face sizes
5 through 8. In hypothetical avoidance of 8,16,32 the pinned palette
leaves only P0,P1,H0,H4,B0,B3,B4,O1,O2,O3, where P/H/B/O are
faces of degrees 5/6/7/8 and subscripts count marks. The low
nonoctagonal types are P0,P1,H0,B0; the others, H4,B3,B4, are high.

**Proposition.** Suppose a connected octagon adjacency component
is triangle-free and every one of its nonoctagonal neighbors is
low. Then 8,16,32 cannot all be avoided. This imposes no acyclicity,
marking restriction, or bound on the component size. It does not
exclude a component with both low and high flanks.

The [local prerequisites and exact checks](PROOF.md) are pinned in
`Peter-EG-RP2-All-Octagon-Pseudoforests.tar.gz`, SHA256
`1d6754626933cc3f1780b0383eb28e23e8d21320b235248e7fb9bbe02b9a7a9c`.
In that packet, the low-sided contractible four-octagon collar
exclusion needs only an induced O1/O2 square with one rim having
nonoctagonal low flanks; it imposes **no condition on the types
on the other rim**. Its `python3 check.py` cold replay exhausts
the finite band and flank cover. For the low O1 degree-zero/one
exclusions, use that packet's [pinned C++17 predecessor](../eg-projective-octagon-pseudoforest-all-marks/PROOF.md)
`Peter-EG-RP2-Octagon-Pseudoforest-All-Marks.tar.gz`, SHA256
`cd03809fae793b820391c5240f31c2e85d91de0e9dbfe48eb6161ac7249ee4ba`
and run `bash check.sh`. The local lemmas do not assume the whole
octagon adjacency graph is a pseudoforest.

## Minimum degree in the monochromatic component

Every octagon has a nonoctagonal neighbor because triangle-freeness
prevents consecutive octagon seats in its cyclic 8-link. O3 has
no permitted low adjacency, so the component contains only O1/O2.
A low O2 has at least three octagon neighbors by the earlier local
argument (four ordinary contacts, at most one P0; no other low
ordinary type). Low O1 degree zero and one are excluded by the
earlier exact full-ring analysis, even with B0 contacts.

Suppose instead a low O1 has exactly two octagon neighbors. They
must be O2 (O1–O1 is forbidden). Use seats 1,2 for its marked
P1 pair a,b, seats 1…8 in cyclic order. A neighboring O2 cannot
touch a or b: O2 with P1 would require that P1's unique mark,
which is the O1 mark, but then by cubicity O1 with O2 would
share that marked corner and a mixed edge, forbidden by the
pair palette and polyhedral edge uniqueness. Thus the two O2
are in positions 4…7 (positions 3 and 8 are consecutive to
one of the marked P1 pair). They are nonconsecutive, since
the component is triangle-free.

Each neighboring O2's two immediate flank seats are extra
pentagons (O2 has only P0/P1 as low nonoctagonal contacts).
On the O1 ring all distinct seats are distinct faces, so the
two pairs of flanks either give four extra pentagons or three
if there is exactly one common intervening seat. Two common
seats would require a four-ring, not the eight-ring here.
Each extra pentagon uses two slots in the remaining adjacencies
of a,b: a missing adjacency would give the induced dual path
P–O1–P1, with simple disk boundary length 14 and one or two
marks, lifting 16. The two P1 have only six slots in total
beyond the O1 and each other. Four extra pentagons overfill
the slots. With only three, the sole remaining nonoctagonal
seat must therefore be B0: any additional pentagon needs two
slots, and H0 needs one or else the facial marked O1ab triple
plus H0 leaf gives an entirely unmarked simple 16-boundary.
But the pair of O2 seats with a common flank can only be
(4,6) or (5,7); in either case the remaining nonoctagonal
seat is respectively 8 or 3. Neither immediate flank can
be B0, since the actual facial triple B0–O1–P1 there has
a simple disk boundary length 14 marked once, lifting 16.
This excludes degree-two O1. Thus the component has minimum
degree at least three.

## A facial square with a wholly low flank

The component is bipartite: any shortest odd cycle is
induced; triangles are forbidden by hypothesis and every
induced O1/O2 cycle of length at least five is excluded
by the four-window rule in the pinned pseudoforest packet.
That rule uses only induced adjacency of the particular
cycle, not global pseudoforest membership.

Take a regular neighborhood of the embedded component and
cap its boundary circles. It becomes a cellular embedded
graph on a sphere or projective plane by Euler additivity
with the complement. Write V,E,F for its counts there,
and chi≥1. A boundary walk is nonbacktracking because
minimum degree is at least three. Its even length is at
least four; if there is no length four, then all lengths
are at least six. In that case
`2E ≥ 6F = 6(E−V+chi)` yields `2E ≤ 3(V−chi) < 3V`,
contrary to minimum degree at least three. Hence there is
a facial walk of length four.

A nonbacktracking length-four closed walk in a simple
graph is a simple square: any coincidence between
nonconsecutive vertices would reverse an edge at one
intermediate step. The square is induced (bipartite
triangle-free graph). Its sides along the chosen facial
walk in the regular neighborhood give a coherent
side of this simple square in the original projective
embedding. Thus it is two-sided, hence contractible.
On the chosen side, consecutive square edges are
consecutive in the component's original cyclic rotation
at their vertex: this is exactly the facial-walk rule.
It follows that no octagon neighbor lies in the intervening
link segment on this side. Any such neighbor would be
in the same component and give an intervening component
edge. Hence this primal rim has only nonoctagonal
low flanks. This is precisely the exact local four-octagon
collar exclusion from the pinned packet, contradiction.

## Corollary

For any triangle-free octagon adjacency graph, if every
O–O edge has same-color nonoctagonal third faces at its
two ends, then there is a lifted 8,16,32 cycle. Indeed
the reduced-link color transition argument makes every
octagon component monochromatic. The proposition excludes
every low one. High components and high nonoctagonal
faces cannot touch the low faces, which include the
pentagons (Euler). Dual connectedness then excludes all
octagons in avoidance, and the pinned 5/6/7 theorem
concludes. Equivalently the same conclusion follows if
the edge subgraph of opposite-color O–O contacts is
acyclic; its degrees are even, hence it is empty.

This statement does not prove that arbitrary triangle-free
octagon graphs must have no opposite-color contacts. Its
proof is written, using previously exact checked local
finite enumerations; it is not Lean and makes no claim
of unrestricted Erdős–Gyárfás or priority.
