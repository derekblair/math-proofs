# Projective max-nine cores: arbitrary larger-neighbor count when heptagons dominate

**Theorem.** Let a finite simple connected cubic core have a polyhedral
cellular embedding in the projective plane with facial sizes 5–9.
Replace an arbitrary subset of vertices by truncation triangles.
The resulting graph has an 8-, 16-, or 32-cycle if at each nonagon,
independently, either:
* it has at most two neighbors of size at least seven, with no
  restrictions on those neighbors; or
* among its neighbors of size at least seven, at most one is
  not a heptagon.

There is no quota on the latter nonagons (up to all nine seats).
This strictly extends the previous scope admitting at most three
larger neighbors when at least two are heptagons. The full unrestricted
max-nine theorem is not asserted. This proof uses exact bounded
Python checks and earlier packets; it is not Lean-formalized.

## Palette and color

Assume there is no target cycle. A core simple cycle of length d
and m marked vertices (truncated vertices) lifts to every length
in [d+m,d+2m]. Adjacent selected faces share a unique edge and
otherwise are disjoint, so the pair perimeter is d+e−2 and
m+n−t marks, where t is the edge mark count. The exact palettes
and earlier unconditional N8/N9 exclusion are replayed/quoted here.
Use the unconditional max-nine reductions P4/P5/H3/B2 from:

* Peter-EG-Max9-Unrestricted-Pentagon-Palette, SHA256
  eaf1a344d9fe18a06817a756573eec529368d10d75f66d6500550fd30fdb6603;
* Peter-EG-Max9-Unrestricted-H3, SHA256
  68f8d9075b78622283544bcedf64f1d4d20f74bbb97a701f501468a4128c3ff0;
* Peter-EG-Max9-Unrestricted-B2, SHA256
  bf35046d13423a70f5f5bb71af823438a4349f28a0ec19b99e342c469f4178ad.

Small means sizes five or six; the larger neighbors have sizes
seven through nine. Low smaller types are P0/P1/H0, high H4.
A heptagon is low B0 or high B3/B4. None of these lower/high
types touches the opposite class. At a nonagon with at least
three larger neighbors, delete its at-most-one nonheptagonal
larger seat. The remainder is a cycle or a continuous path
of smaller faces and heptagons. Actual consecutive neighbors
around the nonagon are adjacent, so this entire remainder has
one color. If there are no smaller seats, use the color of
the heptagons (at least eight). Call an N mixed if it has at
least one smaller neighbor of each color. Every mixed N then
has quota at most two. If it has an N partner, the two actual
third faces along their shared edge are smaller, one of each
color, because the two mixed N's larger seats are separated.
These same two neighbors make the partner mixed, too.
Thus the previous full at-most-two mixed elimination applies:
it needs the quota only at mixed Ns and at their N partners
(which are again mixed), not at any external homogeneous
face. With these gone, every N has one color.

For any N–N edge, if there is a smaller actual third face at
one of its primal endpoints, it is common and gives equal
colors. Otherwise both actual flanks are larger and distinct;
then both N endpoints have at least three larger neighbors.
Each uses its at-most-one nonheptagonal seat for its N
partner, so both shared flanks are Bs. Either one gives N–N
color agreement. Any N–B edge also has agreement: for
heptagon-dominated Ns by the uniform remainder and for
quota-two Ns by a shared smaller flank.

A low quota-two N can only be N0. In fact N2/N3 cannot
meet a smaller low neighbor, and N1 cannot have at least
seven smaller low neighbors: at most one P0 (otherwise
induced two-leaf d15,m1), at most two P1 (only two marked
edge seats), and H0 cannot be consecutive around N1 with
P0 or P1 (d14,m1), nor with H0 (d15,m1). An H0 would
therefore occupy a singleton smaller run, at most two
such runs. At any low N of quota at least three in the
present theorem, both N1 and N2 cannot meet its B0
neighbors; if it has smaller seats N3 cannot meet them;
if it has none, N3 cannot place even one mark because
a marked vertex would have to belong to both distinct
neighbors at its adjacent seats, neither of them B0,
and at most one such seat exists. Thus all low N are N0.
By equal colors and impossible N0–N0 pair (perimeter
d16,m0), low N has no nonagon contact.

## Low N0 seated between heptagons

It remains to forbid low N0 with heptagon-dominated large
neighbors from touching any of them. Any smaller flank of
N0–B0 is P0: the actual three-face disk with H0 or P1
would have d16,m0 or d15,m1. An isolated B0 seat between
two smaller seats would therefore have two P0 flanks.
They are distinct by simple duality (an actual edge's
two triangles have distinct third vertices), nonadjacent
because P0–P0 pair gives 8, and the actual two-facet
diamond with N0/B0/P0/P0 has perimeter 16 unmarked.
Hence a B0 seat cannot be isolated between smaller
neighbors. A single nonheptagonal larger seat, if
present at low N0, must be O2/O3 after N–N exclusion.
Neither O2 nor O3 can touch B0, hence an O seat is
never consecutive with B0 and any B0 run has length
at least two (as with the pure heptagon case). An
adjacent pair H0 and P1 around N0 is forbidden by
its actual triangular patch d14,m1, and two P0
neighbors cannot be consecutive.

The exact fan checker proves the following forbidden
consecutive neighbor words around N0, in either
orientation. Here B=B0, P=P0, H=H0 and Q=P1.

1. Six consecutive Bs.
2. P B^r P H or P B^r P Q for r=2,3,4,5.
3. PBBPBBPBB, PBBPBBBBB, PBBBPBBBB.

For any of these words the first two neighbor seats,
together with N0, form one actual dual triangle. Their
selected primal patch is uniquely determined by the
three face sizes and the one actual center corner:
each selected face has two shared edges at that corner
and one outside gap of length its size minus two.
The first two neighbor faces are always unmarked. No
other actual triangle can occur in the selected
three-face patch, because the selected face degrees
all exceed two and the opposite corner of each
shared edge cannot have all three same incident faces.

To extend the fan, the next neighbor of N0 along the
chosen direction is the actual third face at the
far endpoint of the edge N0–last, opposite the
known prev/N0/last corner. This next face is distinct
from all previously selected faces: the specified
word has at most nine seats in the simple link
of the nine-valent N0, and its seats are distinct dual
vertices, regardless of whether their type symbols
repeat. The center itself is not in its own link.
This also covers the length-nine words: no tenth
seat is added, and any chord to the initial face is
allowed as an optional shared edge. If the pivot
far endpoint is already in a prior third selected
face, adding the required distinct face would be
a fourth at a cubic vertex, so that row cannot
represent the designated slot sequence.

The two existing outward edges specify the new
face's contacts to the center and last face.
Every extra contact to a previous face chooses a
single still-singly-owned old edge, or no contact.
In a true cubic polyhedral setting any shared vertex
with an old face belongs to its unique shared edge.
The new face thus has no additional identifications
with old vertices. Arrange and orient every chosen
shared edge on its cyclic face perimeter. Gap lengths
between positive-separation endpoints must be
positive; adjacent shared edges at the same endpoint
correspond to a zero gap. Every common endpoint
must be consecutive in this cyclic perimeter.
The sum of gap lengths is the new face size minus
the number of shared edges. Their interiors are
new distinct vertices. Reversing the entire new
perimeter has no effect on the patch, so fix the
direction of its first reported shared edge. This
enumerates all realizations, with overcount permitted.
Every retained mark placement has the desired local
face totals; every simple cycle of length at most
32 is tested. In exact replay each word has zero
final survivors. The first forbidden word has
307 last-stage masks; the eight run words use
25,35,45,55 final masks for H respectively, and
two each for Q; the split words use 43,331,331
(last detected blocked stages) and have none left.

Now consider the cyclic words of a low N0 under
the theorem. With only B larger neighbors, if
there are no smaller seats (all nine B0), there
are six consecutive Bs and the first forbidden
word applies. If there are smaller seats, any
B run has length between two and five. If a
smaller run has length at least two, choose
an adjoining B run bounded by two distinct
smaller flanks (distinct since there are at
least two smaller seats). Both are P0, and the
next smaller after its terminal P0 is H0 or P1.
This gives a forbidden word of type 2. Thus all
smaller runs must be singleton P0. If there are
k such runs then there are k B runs of lengths
2–5 adding to 9−k, so the only possibilities
are lengths 2+5, 3+4, or 2+2+2, up to cyclic
rotation/reversal. They give the three type-3
words. This excludes all pure-B larger links.

If the one exceptional larger seat is an O,
it must have two smaller flanks (B–O adjacency
is forbidden). Every B run is bounded by two
smaller P0 seats. Every smaller run is adjacent
to a B run on at least one end (there is only
one exceptional O seat), so the same type-2
exclusion makes all smaller runs singleton
P0. In particular the O seat has two distinct
P0 flanks and is O2 (O3 cannot touch P0).
That exact induced diamond N0/O2/P0/P0, with both
actual central-edge corners known, is excluded by
six candidate mark masks, independently replayed
here. A residual exceptional N seat was already
eliminated by same-color N0–N0. The slot checker
independently enumerates all labeled nine-seat
words over B/P/H/Q with at most one O or N.
Under just the above immediate necessary local
checks it finds no pure-B survivors, and confirms
that every leftover O word has its two P0 flanks.
It explicitly labels each N residual as requiring
the global same-color pair exclusion.

## Finish

No low N with at least three larger neighbors survives.
All quota-two homogeneous-low N0 larger contacts
are excluded by the earlier proof: N–N by equal colors
and N0–N0, N–O by the homogeneous-low octagon check,
N–B by the short fan/degree lemma. Thus every low N
is isolated among larger faces. High N have no
complementary low adjacency and can be treated as
proxy-high in the unchanged max-eight local octagon
localization; then the previous isolated-nonagon
finish applies. The complete quota-two package and
its antecedents are Peter-EG-Max9-All-At-Most-Two-Large
(SHA256 c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed).
