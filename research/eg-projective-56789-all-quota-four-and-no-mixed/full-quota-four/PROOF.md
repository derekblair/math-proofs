# Projective max-nine: full quota-four closure

A finite simple connected cubic core, polyhedrally and cellularly
embedded in the projective plane with all faces of size 5–9, has
an 8-, 16-, or 32-cycle after any partial vertex-to-triangle
truncation when every nonagon has at most four neighbors of
size at least seven. No larger-neighbor type or cyclic spacing
restriction. Not the unrestricted max-nine result or Lean.

Antecedents: unconditional P4/P5/H3/B2 and N8/N9 reductions;
full quota three edbbfa7df39dfe1560a7a499444433397c799ddd814dddc0a01f43da69a96e94;
quota four separated 29213f0b3b9adbba9ea0d4cd9548c2527f2f574a9b1aa1055fb174a782af2a93;
three-neighbor heptagon/homogeneous checks
3e471fcd3e1e915abc953e09c9a598f607c4186e3866651be39588ac210ac227;
heptagon-dominated N0 fans
9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95;
contiguous O N0 fans
5e318a801e47bc70aeb0671af6392494918d4c25ed45dcc5922228f23f73a5d6;
low-O mark variants
7785ed0e900e0cc83bc2e18ee758dcd2d1b24b8c7e860140f16fa9af913f7cac;
H4 cone source within
b11d77db8c839b2ccc43d2374f2cb96a30b174a55f29719b1842d4170f9e7654.

Assume no target. Larger means size ≥7, smaller size 5/6.
Low smaller P0/P1/H0 and high H4 cannot touch each other.
B0 is opposite to H4 and high B3/B4 opposite to low smaller.
A pair of adjacent faces of sizes d,e, marks a,b, t shared
endpoint marks has simple perimeter d+e−2 with a+b−t marks.
A cycle of core length d and m marks lifts through [d+m,d+2m].
Every actual pair intersection is its unique edge by cubicity
and polyhedrality. A selected actual three-face corner fixes
the three shared edges and each remaining positive gap.
We use exact face mark assignments and all simple core cycles.

For all incremental fan covers below, when selecting prescribed
consecutive link slots of a nonagon, the next actual neighbor
is the third face at the far corner opposite the previous
known corner on the last selected center edge. Slots are
distinct dual vertices in the simple nine-link. The new face
is therefore distinct from all selected; if a former third
face occupies its pivot corner the row cannot realize this
word. Its two known shared outward edges meet there; one
optional shared boundary edge or none is tried for every
other old face. All edge orders, directions, positive gaps
and zero gaps exactly where adjacent common endpoints require
them are allowed. No other old vertex identification can
occur by cubicity. Reversing an entire new perimeter is
pure relabeling and may fix the direction of its first
edge. Exact mark recursion and cycle search certify every
stated candidate row. Overcounting is harmless.

## Mixed smaller colors: no switching block of length two or three

Each maximal run of smaller seats is one color. If both
colors occur then N is N0/N1, and each change between
adjacent smaller runs is across a larger block. Under
quota four such a switching block has length 1, 2 or 3;
a single length-four block leaves only one smaller run.

A switching block of length two is impossible, even
without a quota bound. Orient its actual local word
from smaller low to H4. If both larger slots are O/N,
the previous quota-three adjacent-pair proof depends
only on this word and its possible outward low-side
next neighbor, not on other counts. O/N or N/O
already dies on the appended H4. O/O or N/N residual
rows are N1 with P0 or H0 smaller flank; the low-side
next smaller must P1 (and none if H0), or the next
larger O1/O2 or N0/N1. A B cannot be that next
larger, since B0–N1 is forbidden and high B cannot
see the selected smaller low. The prior checkers
tested all those next types and cut before selecting
any farther high flank, so transfer exactly.

If the low-side end of the two-block is B0, the
center N must be N0, the next bigger face must N3
(N0 cannot O1; B0 cannot O2/O3/N1/N2, a second
B cannot see H4, and N0–N0 is forbidden). The
actual two-facet N0/N3/B0/H4 diamond already
closes. If the high-side end is B3/B4, the other
end is O/N, and the previously checked mixed
diamond N/O-or-N/low/Bhigh then next H4 applies
(1,472/0 or 1,016/0). If both were Bs they would
be opposite colors and could not touch. This
exhausts the two-block.

For a switching length-three block the oriented
word is L,A,B,C,H4, where L is P0/P1/H0; center
N0/N1. The three larger labels range over
B0/B3/B4/O1/O2/O3/N0/N1/N2/N3. Use all labels
consistent with the exact pair palette, and the
actual initial N,H4,C triangle in reverse order, then
add B,A,L at the next prescribed corners. All optional
old contacts are included. The complete reverse fan
ledger has 16 starting type groups, with no survivor.
In fact none reaches the final low L: it already suffices
to require that the last larger label can meet some
smaller low type. The quick replay prunes exact pair
perimeters before combining optional edges and first
tests cycles of the singly owned outer edges; it then
tests every simple patch cycle when the quick test misses.
Both shortcuts can only identify actual target cycles.

## Singleton transitions and global cone

Consequently each mixed N has an even positive count
of color changes across singleton larger slots
(2 or 4), each with actual smaller flanks of opposite
colors. Those singleton true edges go to N/O, since
B cannot see opposite colors. A true N–N edge is true
at both endpoints and both are N0/N1. True O partners
are O1/O2 by smaller low flank. For a true A–B N–N
edge take at each end the other true partner on the
**same high arc**, i.e. the first true transition
encountered continuing through the actual high
smaller runs (any intervening larger block doesn't
switch color). This choice makes the two high
rung ends connect along one arc at the center,
as required by the preceding two-true-edge NNO/NNN
annulus/Möbius exclusions. Both true singleton
slots are nonconsecutive. Thus each of those other
partners misses the opposite N and the partners
are distinct. The actual high H4 flank of A–B
must see each partner by the earlier d24/d25
triangle-and-leaf perimeter: first remove N0 on
any true N–N using the unmarked corner, then both
ends and any N leaves are N1, and at a marked
corner the leaf gives a distinct fourth mark.
This forces four mixed spokes and exact H4
cone on induced P4/C4 of N1/O2s, excluded by
the prior zero/one/two-octagon cone checks.
Thus there is no true N–N edge.

All true transitions now O. The local O-only
mixed finish from the quota-four separated
packet uses the selected true lower flank and
next neighbor on that lower arc, so still
works with adjacent nontransition blocks.
Here are the only extra details. For N0 next
after a P0/P1 true low flank if O, it is O2
(sees that lower), and the earlier singleton
P0/P1 two-O fan only needs the first O's H4,
not the second O's farther flange. If next N
it is N1 (sees lower and N0–N0 absent), already
excluded at the previous 324/0 next-N check.
If next B0 then P1 case gives actual d15,m1,
and P0 case is the new 4/0 extension of
N0/O2/P0/H4 by B0 at the required corner.
Bhigh cannot see that lower face. If next
smaller, the earlier 66/8 forces P0,H0;
third smaller already excluded. O cannot
follow H0 at N0, B0 would give actual d16
and N1 was already checked 404/0.
For N1, P1 low flank from a true O2
fixes N1 mark at its outer corner:
next smaller only P0 possible and old
14/0 extension excludes it; next larger
O1/O2 or N0/N1 covered by previous
97/323 low-slot tests. For H0 low flank
no smaller next, and O1 or N0/N1 are
covered by same exact tests. B cannot
be next at these N1 lower patches:
B0 forbidden and B3/B4 opposite color.
Thus every true low flank P0, at most one
on N1, so two true Os bracket singleton
P0, prior exact patch excludes. Nothing
in this logic uses the number or spacing
of other nontransition neighbors. No
mixed smaller colors remain.

## Homogeneous low N1 ruled out at any quota below five

Suppose N1 sees only smaller low types.
There are at most one P0 and two P1.
Any H0–smaller consecutive pair gives
d14/15,m1 on the actual local patch,
and P0–P0 is impossible. If there are two P1 at all, their
N1 spokes meet at the sole marked
central corner and they are
consecutive. At least one external
side of the pair is larger, since
two P1 and at most one P0 exhaust
the possible smaller runs (H0
cannot neighbor P1). Orient toward
that side. Such larger neighbor
can O1 or N0/N1 (O2 needs a mixed
P1 contact, whose sole mark already
belongs to the N1/P1/P1 actual
corner, not the new contact).
This exact next-face fan has 40
masks all hit.

To eliminate
P0,P1 consecutive, orient toward
P1. The sole N1 mark is at the far
endpoint of its P1 edge (P0 unmarked),
so the next neighbor is larger and
mixed to both N1/P1. It must O2 or N1
(pair palette: B0/O1/N0 cannot supply
the N1 mark; O3/N2/N3 cannot meet P1;
high B cannot meet P1). The actual
initial marked N1/P0/P1 plus that
next face, all optional edges, gives
40 masks all hit. Thus all smaller
runs singleton. With quota at most
four this cannot accommodate at
least five smaller neighbors. N2/N3
cannot meet smaller low, so all
lower Ns are N0.

## Upper N cannot have hidden low heptagons

We have homogeneous smaller colors
for every N. If high, all smaller
are H4. Any incident B0 could not
be a larger-block endpoint,
because adjacent H4 would then
touch it. An interior B0 in a
block of length at most four has
an adjacent block end E; E is
adjacent to H4. It cannot be B0
or high B, and its compatibility
with B0 leaves O1/N0/N3. N1/N2
cannot touch B0 at all. If the
center is N0, E must N3 (O1
and N0 not permitted N0 neighbors);
actual N0/N3/B0/H4 two-facet
diamond already excludes it.
If the center is N3 and B0 is a singleton
in its B0 run, its two immediate larger
neighbors are each O1/N0/N3 (all
touch B0), with an actual H4 flank
on the exterior side of at least one
of them (B0 is interior of length at
most four, so at least one of its two
neighbors is an actual block end).
Then the prior exact N3/B0/exceptional-pair
double-facet check plus the known H4
on one side gives the target. Those
checks require no other larger-neighbor
count or absent outside adjacency:
the N-involved case is 152/0 and the
all-O case 16/0. If B0 has a B0 neighbor
then these occupy both interior seats of
a length-four block, so the forward word
H4,E,B0,B0 is known. Start the actual
N3/H4/E corner with E=O1/N0/N3 and all
compatible marks. Incrementally choose
the first actual B0 (when E=O1 or N0 it
already cuts at 40 or 10 masks). For
E=N3, first attachment 375/75, then the
second distinct B0 is prescribed; all
924 new masks hit. No further outward
partner assumption is used.
Hence every high N is proxy-high
relative to its smaller/heptagon
neighbors.

## Homogeneous low N0

A low N0 cannot have an isolated
larger contact. Isolated B is
B0, both actual smaller flanks
P0 and the unmarked 16 diamond.
Isolated O2 sees two P0/P1
and is excluded by the existing
three exact flank-pair proofs.
Isolated N has common smaller
low flank and would have to be
low N0 after the previous
marked exclusions; that pair
gives 16. More generally any
N partner at an end of a larger
block shares a smaller low flank
and is impossible. Under quota
four, the only new larger-block
partitions are therefore [2,2]
and [4] (no isolated blocks).

If [2,2], both blocks' faces
are endpoints, so each is
B0/O2. There is no B0–O2 pair,
so each block uniform. If one
is B0,B0, both smaller runs are
adjacent to it. Their first
neighbor is P0 on both sides;
if either smaller run extended
to a second smaller, the previous
P0/B0/B0/P0/(H0|P1) fan hits
(P0 followed by P0 impossible).
So both runs singleton, not five
smaller faces. Thus both blocks
are O2,O2. Enumerate the
five smaller labels P0/P1/H0
in two positive runs of lengths
1+4 or 2+3, identifying cyclic
rotation/reversal. A P0 sees
every non-P0 smaller neighbor
(otherwise P0–N0–P1/H0 induced
gives d15,m1 or d16,m0), so
if sole P0 were adjacent to O,
its five smaller-side/center
neighbors and O would exceed
degree five. Impose this
necessary condition and the
pair constraints P0–P0,
P1/H0 actual N0 triangular
forbidden, and O2–H0 absent.
The exact list is 21 words.
Start from an actual N0/P0-or-P1/O2
corner, place the known O2
marks (P1 mark if present is
at its mixed O2 endpoint),
and walk prescribed slots,
enforcing the required P0
to other-smaller adjacency
as these are selected. Full
link is at most nine distinct
slots; the walks may hit the
target earlier and never
assert nonexistent tenth
slots. All 21 words replay
without survivors.

If [4], the two larger end
seats are B0/O2 by the shared
smaller low. The two interior
labels may be B0/B3/B4/O2/O3/
N1/N2/N3 (no N0–N0 or N0–O1).
In particular the exact check
includes hidden high heptagons
even though ends are low-sided.
Orient the label block to the
lexicographically first of
its two orientations. Both
outside smallers are P0/P1,
with B0 ends forcing P0.
Prescribe the word
lower, four larger, lower,
next smaller. The extra
smaller exists (five total
in one run) and may be
P0/P1/H0 with the known pair
constraints. All 262 compatible label
words are covered by low_four_all.py,
with optional contacts and
the same required smaller
adjacencies, and yields a
target.

Thus no low quota-four N touches
a larger face. For a low older
N partner of a new N, a common
smaller flank forces low on
the other side, and in the
exceptional old O–N–O case
the local old fan already
handles arbitrary N partner
labels. Other old low
checks work unchanged.
Therefore all lower Ns are
isolated from larger faces,
upper Ns proxy-high without
hidden low B, and the
unchanged old max-eight
octagon localization and
isolated-N finish prove
the conclusion.


## Necessary features beyond quota four

The exact exclusions of switching blocks of length two
and three use just their selected local words and not
a quota. If there were no switching block of length at
least four anywhere, the same true-edge/cone proof and
the O-only true-edge local finish would eliminate every
mixed configuration of smaller colors (irrespective of
extra nontransition slots). Thus any max-nine
counterexample with mixed smaller colors somewhere
must have at least one block with at least four larger
consecutive seats separating opposite smaller colors.
Without mixed smaller colors, this packet proves that
at least one nonagon must exceed quota four, and a low
N1 has only singleton smaller runs. At an N with at least one smaller neighbor, all of those H4, touching
B0, neither the B0 nor its immediately preceding/following
positions can be a larger-block end: a B0 at such an end
could touch H4, and at distance one from an end the same
singleton/pair hidden-B0 tests already apply. So any
hidden opposite B0 would require a larger run of at
least five. These are further necessary restrictions,
not a closure of arbitrary larger quotas.
