# Projective max-nine, at most three larger neighbors: full closure

**Theorem.** Let a finite simple connected cubic core have a
polyhedral cellular embedding in the projective plane with face
sizes 5–9. After arbitrary partial vertex-to-triangle truncation,
the resulting graph has an 8-, 16-, or 32-cycle if every nonagon
has at most three neighbors of size at least seven. There is
no restriction on the three neighbor types or their positions.
This is not the full max-nine theorem or the unrestricted
Erdős–Gyárfás conjecture. The finite kernels are exact Python,
not Lean-formalized.

## Antecedents and gluing

A core simple cycle of length d with m marked vertices lifts
to every integer length in [d+m,d+2m]. Polyhedrality and cubicity
give unique shared facial edges; any common corner of two faces
lies on that edge. Thus perimeter counts and selective
patches are exact. Use the prior unconditional exclusion of
P4/P5/H3/B2 and N8/N9. Smaller neighbors (degrees 5/6) are low
P0/P1/H0 or high H4; heptagons low B0 or high B3/B4.
Opposite-color smaller and heptagonal types do not touch.
Assume no target lift throughout.

For reference, the imported packets are:
- full quota two:
  c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed;
- full quota three when all larger neighbors are B/O:
  142b28db5c07cbcdfd0a4315ba52690daaf8eace16cb4cb59c7a39d9d896f;
- three larger neighbors including a heptagon plus homogeneous
  low-N obstruction and isolated nontransition N eliminations:
  3e471fcd3e1e915abc953e09c9a598f607c4186e3866651be39588ac210ac227;
- the exact H4–P4/C4 cone covers (zero, one, or two octagonal
  endpoints), inside full quota-two proof, are also in the
  two-nonagon-pairs/isolated-mixed packet
  b11d77db8c839b2ccc43d2374f2cb96a30b174a55f29719b1842d4170f9e7654.

A nonagon has mixed color if both colors occur among its
smaller/B link seats. Old quota-two mixed Ns have two
separated larger O/N neighbors, each with two actual
smaller flanks of opposite colors (a B would bridge colors,
making them equal). The prior quota-three heptagon local
proofs show every remaining mixed N with a B has precisely
two exceptional O/N seats of this same kind, with its
one high B strictly interior to its high run. All
other mixed cases with a B already yield a target.
These local claims do not need any assumption about
mixed components outside the selected patches.

Exact patch reconstruction steps used here are those of the
antecedents. Inside a chosen actual primal three-face corner
its three shared edges meet, with no additional intersections.
The remaining external segment of each of the three faces is
then determined by its size. At an extension to a new actual
neighbor along a simple nonagon link, the two existing outward
edges at the next corner fix the mandatory contacts. All
old optional contacts are encoded by choosing a single
singly-owned edge from each optional old face (or none).
Every cyclic order and direction of selected edges, and every
positive gap length except for actual shared-corner zero
gaps, is checked. Any common old vertex necessarily belongs
to a selected shared edge by cubicity. Next named link seats
are distinct, so a prior face at the prescribed new corner
would make the row impossible, not a new face identification.
As in previous exact covers, overcounted rows are permitted,
but any actual configuration is included. Every tested mask
has its assigned facial mark counts and all simple core
cycles up to length 32 are tested.

## Eliminate adjacent-pair mixed spacing

Consider a quota-three nonagon with no B among its three
larger neighbors and with smaller neighbors of both colors.
It is N0/N1 since N2/N3 cannot meet a smaller low face.
If all three larger seats are consecutive, there is only
one smaller run and no mixture. If exactly two are
consecutive, the third is separate, and the two
smaller runs have opposite colors. Orient the consecutive
pair from the low side to the high side, giving the
known link prefix L,A,B,H4, with L=P0/P1/H0.
The isolated larger seat (either O or N) separates
the two colors at the other end.

The initial selected actual triangle N,L,A fixes its
shared edges and positive surplus gaps. Choose all
consistent facial marks; append B at its known far
N–A corner and then H4, with all optional shared edges.
If A is a nonagon, its low smaller flank forces
A=N0/N1; if B is a nonagon, its H4 high flank permits
N0..N3. If A is O then it is O1/O2, and if B is O then
it can be O1/O2/O3. All these choices are used.

For the pair O–O, the prior quota-three B/O-only
proof found exactly three marked patches, all type
N1/P0/O1/O3/H4, and handled isolated O. With isolated
N, extend at the far N1–P0 corner by either the next P1
(if the smaller run is longer), or that isolated N
of type N0/N1 (if singleton). H0 at the next
smaller seat would give d14,m1 on N1/P0/H0, and
P0 adjacent to P0 is impossible. The exact
new branch is 6,423 masks, zero. (The replay would
also extend the actual farther H4 if a case survived,
but none does.) For the ordered pair N–O or O–N,
the second-stage H4 patches yield 2,004 or 3,103
masks respectively, zero.

For the pair N–N exactly five initial masks remain:
central N1, A=N0, and (L,B) equal (P0,N1),
(P0,N2), or (H0,N1), with multiplicities 1,3,1.
At the far N1–L corner, the next face is the
isolated O/N if the low run is singleton; it
is O1/O2 or N0/N1 from its actual smaller low
flank. Otherwise it can only be P1 if L=P0,
and no smaller continuation is permitted if
L=H0 (the actual three-face cycle gives
d14 or15,m1). Allow every above next type in
the exact replay, even P1 when L=H0; this is
a harmless overcover. The three residual
ledgers are 2,352/0, 12,432/0, 106/0.
Consequently no adjacent-pair mixed spacing
remains under quota three.

## True transition edges and triangles with chords

Every remaining mixed N has exactly two true transition
O/N edges, defined by their actual flanks being smaller of
opposite colors. Indeed this is already established for
old quota-two and heptagon-containing cases, and for
a quota-three mixed nonagon without B all three larger
seats are now pairwise separated. Its three nonempty
smaller runs are monochromatic and exactly two neighboring
interfaces change color. The third is not a transition.
Both true edges are nonconsecutive slots. A true N–N edge
also certifies the other endpoint mixed, with the shared
flanks witnessing its true edge. All active mixed Ns are
N0/N1; a true O partner is O1/O2 since it has a low
smaller flank.

**No triangle contains two true edges at a common mixed N if
one of those edges is N–N.** To see this, label the common
N by A, its true N partner B, and its other true partner C
(an N or an O). Suppose B–C is present. The two selected
larger seats at A are separated, so they do not have an
actual triple corner. The three pairwise shared edges
have disjoint endpoint sets: any endpoint shared by
two of them would be an actual triple corner of A,B,C.
The selected patch is therefore a three-strip band,
each face connected to its two neighbors by disjoint
rungs. At each face the two positive arc lengths
between the rungs sum to seven for N or six for O.

Mark the high and low ends of A–B and A–C according
to the actual common flanks H4 and smaller low.
Along A the two high ends connect by the same arc:
its two true transitions are separated by monochromatic
high and low arcs (possibly with a nontransition seat
inside one). Label the endpoints of the third rung
B–C so B's two arcs run without switch; there is no
color assumption on this third edge. After this
normalization, C's two arcs either connect matching
labels (untwisted annular band) or switch them
(one-sided Möbius band). This covers every local
edge gluing, without assuming the shape is
contractible or the third edge has either color.

Enumerate the full positive arc splits and face marks
on the six rung endpoints and their arc interiors,
with consistency on shared vertices. On the two true
rungs filter by the exact previous mixed-flank
signatures, independently replayed in this packet:
a true N–N or N–O edge has a selected two-facet
diamond on its smaller low and H4 flanks, and the
ledger records the two types, rung endpoint mark
count, and the two low and two high outgoing-edge
mark counts. For the band those counts are computed
from the actual marked directed starts of its arcs.
The previous signature computation uses only this
selected diamond, not a quota or its missing
external faces. The low/high flanks are
nonadjacent by their colors.

Test every simple cycle in the marked band. Then
extend only the known high H4 flanks of A–B and
A–C, one at each named high corner, by the full
edge-gap cover, including an optional extra
contact to the other selected face. If the first
added H4 already occupies the second named
corner, it is the same H4 and is reused (cubicity
fixes that third face). This replay **stops after
the second named corner**, including reuse,
without assuming anything about the flanks of
B–C. Both twisted choices give zero. Exact
tested/surviving numbers (base, first, second):
- N,N,O annulus: 5477/144, 112/20, 20/0.
- N,N,O Möbius: 5364/112, 105/0 (second not reached).
- N,N,N annulus: 3450/170, 137/27, 18/0.
- N,N,N Möbius: 3423/188, 165/1, 1/0.

## A single-edge cone excludes every true N–N edge

Fix a true N–N edge A–B and its actual high flank
H4, denoted X. Let U and V be the other true
partners of A and B, respectively. They are each
O or N; if N they also are mixed. U cannot touch B,
and V cannot touch A, by the preceding triangle
lemma (both incident true edges at A or B).
Also U and V are distinct, else that same triangle
would be present. Their mutual edge remains arbitrary.

Suppose U misses X. The actual triangle A/B/X
then has U as an induced leaf on its edge to A,
and its simple disk perimeter has length 24
if U is O, or 25 if U is N. An analogous
witness applies if V misses X. In either case
the patch intersects the new leaf exactly along
its unique shared edge; no extra common corner
occurs, by cubicity. If A or B is N0, their
common actual corner is unmarked and at
least all four X marks stay on that perimeter.
At most 8 marks for an octagonal leaf or
7 for a nonagonal leaf are possible
(X has four, the two Ns at most one each,
and the leaf at most two or one respectively).
Each allowable count gives 32:
d24 with m=4..8, or d25 with m=4..7.
Thus X must see U,V as well as A,B.
This gives four distinct non-double spokes
on X: O1/O2 and N0/N1 never have a
double contact to H4, by the pair palette.
A hexagon with four marks has at most
four not-double edges, and exactly four
only if its two blanks are nonadjacent;
then all four such edges are mixed.
Hence these four spokes must be mixed,
impossible when A or B is N0.

We have thus excluded N0 from **every true N–N
edge**, independently of other edges in the
graph. Now on any prospective true N–N
edge A,B are N1, and any nonagon
true leaf U/V is also N1 (it itself
participates in a true N–N edge).
If the known A/B/X corner is unmarked,
the same previous witness holds. If marked,
the other three X marks stay on the
perimeter, and the isolated opposite
leaf has at least one distinct mark: it
does not touch X, and it cannot share the
only N1 mark on its attachment face,
which already lies in the actual A/B/X
triple. Hence again at least four marks,
so X must see both true partners.

Consequently U,A,B,V form induced P4 or
C4 depending on the optional U–V edge,
and all four contact X via mixed spokes.
Every nonagon rim is N1. Every octagon
rim is O2, since H4–O1 cannot be mixed.
The actual H4/A/B facet is known.
The exact earlier H4 cone covers enumerate
these same selected skeletons with every
legal outside rotation, optional corner,
primal gap and marked graph, for zero,
one or two octagon ends. All are excluded.
Thus no true N–N edge exists, without
needing to classify entire mixed components
or forbid unused long nontransition chords.

## Completing full quota three

Now a mixed N has both true partners O.
If there is no third larger seat, the
prior isolated mixed O/O proof applies.
With a third B, it is strictly inside
the high arc by the earlier local B
reductions, and does not affect that proof
(selected lower prefixes and actual
H4 flanks unchanged). With a third O,
the full three-O proof applies. With a
third N, the seats are all separated
and N is a nontransition; the exact
earlier quota-three heptagon/homogeneous
packet's local N0/N1 extra-N reductions
exclude this (324/0 and 404/0 for N0
with the N on the lower arc, 323/0 for
N1; upper-arc N never selected by the
old isolated mixed O/O proof). No
remaining mixed N is possible.

All Ns are now homogeneous. N1 low is
impossible given the six or more smaller
neighbors: at most one P0, two P1 and at
most two singleton H0 runs if any P is
present (at most three H0 otherwise),
by the earlier actual three-face tests.
N2/N3 cannot meet a smaller low
neighbor. Thus all low N are N0.
On an N–N edge any common smaller
face forces homogeneous color
agreement, which prohibits a low
endpoint since N0–N0 gives 16.
A low quota-three N0 can therefore
only meet an N partner whose link
seat at N0 has both larger flanks,
so lies at the unique interior of
three consecutive larger seats.
If one of those other seats is a
heptagon, its color is common and
agrees with both Ns via its flank
and small-link rules, as established
in the preceding heptagon proof.
The only other candidate is consecutive
O–N–O; its exact low N0 fan in the
preceding homogeneous-obstruction
packet excludes all partner labels
N1/N2/N3 and outer smaller P0/P1.
There are no other low N–N contacts.
The no-B all-O low case and the
B/O low case were separately
excluded by preceding exact checking,
and the quota-two low cases by their
antecedent. So all low N are isolated
from larger faces; all high N are
proxy-high in the unchanged max-eight
octagon localization and the prior
isolated-nonagon closure applies.
This proves the theorem.
