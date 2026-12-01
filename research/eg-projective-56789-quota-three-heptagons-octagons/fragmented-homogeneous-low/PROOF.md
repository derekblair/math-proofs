# Local reduction: fragmented octagon runs at homogeneous-low nonagons

Under the established max-nine projective marked palette, suppose
that all smaller and heptagonal neighbors of a nonagon are low
(P0/P1/H0/B0), at least one is B0, and its larger neighbors are all
heptagons or octagons (no nonagon contacts). Then some core cycle
lifts to 8, 16 or 32. This holds with completely arbitrary octagon
slot positions. This is **only a local homogeneous-neighborhood
lemma**; it does not show a nonagon with fragmented octagon runs
must have homogeneous color, and is not a global family closure.

The antecedents are the heptagon-dominated fan packet SHA256
9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95
and the contiguous-octagon packet SHA256
5e318a801e47bc70aeb0671af6392494918d4c25ed45dcc5922228f23f73a5d6.

N1/N2 cannot meet B0; N3 cannot meet a smaller low face.
We handle N0 and N3 without smaller faces separately.

## N0

When no neighboring octagon is present, use the earlier pure-B
fan closure. Otherwise only O2/O3 are possible, and neither
can touch B0. Each B0 run thus has a smaller flank on both
ends; each flank is P0 by the actual N0/B0/smaller 16-lift
test, and no B0 run is singleton (the N0/B0/P0/P0 diamond).
If any B0 run has at least six seats the prior fan suffices;
otherwise its length is two through five. A smaller run
adjacent to a B0 run is singleton: two successive smaller
faces would give a prior P0–B0^r–P0–(H0/P1) forbidden fan.
When both B and O runs occur, there is a B run and O run
with only smaller faces between them around the link:
delete all smaller seats and choose a B/O change. These
intervening smaller faces must then be a singleton P0,
and the O face on that edge is O2.

This O run's other exterior endpoint must also be smaller
(no B0–O2/O3 adjacency). It is necessarily P0 or P1
(neither O2 nor O3 can meet H0), so its end octagon is
O2 too. If the run has at least three seats, the preceding
short fan P0/O2/(O2|O3)/(O2|O3) starting from the
B side forces a cycle. For one or two O seats, traverse
the selected fan toward the B side: the rim prefix is
(P0|P1), O2, [optional O2], P0, B0, B0.
The P0-start cases are already tested in the two-P0
diamond or contiguous-octagon proof. For the two new
P1-start cases, the first three selected faces N0/O2/P1
form an actual corner. Their common vertex has no mark,
and the P1 mark must be on the far end of P1–O2 by
its mixed pair contact. The second O2 mark can be any
other eligible boundary vertex outside N0/P1. Check all
such assignments and use the same exact selected-face
fan as before: every optional old contact chooses an old
boundary edge, all actual zero gaps and positive gaps
are considered, and all simple cycle lengths and mark
counts are tested. All next seats are distinct by the
simple nonagon link. For the one-seat run the extension
is blocked at 12 marks; for the two-seat run it is
45/45 then 180/0. No actual extension survives.

## N3 with no smaller faces

All neighboring larger types besides B0 are octagons.
A mark on the N3 perimeter must lie at a corner between
two octagonal neighbor seats, since B0 has no marks.
Each O run's endpoint is O1 because it touches B0 at
its external actual corner (no O2/O3–B0 pair).
An O run cannot have size two (O1–O1 pair forbidden).
If all O seats form one contiguous block, the prior
N3 block verifier applies. Otherwise choose a run
containing at least two of the three center marks.
Such a run exists: each run with any mark has length
at least three (not two), so three mark-bearing runs
would already use nine O seats plus the B seats.

Enumerate all labeled cyclic B/O words with at least
two O runs, no length-two run, and each 3-subset of
their internal O-run corner positions. Normalize the
chosen run to start at slot 0 preceded by B0 at slot 8.
Its length k and three absolute mark positions on
the given N3 circle (including marks in other runs)
are all that the selected fan uses.
There are 24 such pairs: 3,7,4,10 for k=3,4,5,6.
Start the actual N3/O1/B0 corner at the beginning
of this run, set the complete three center marks,
and enumerate the unique O1 mark if not already
supplied by the first center contact. Extend O
faces along that run with arbitrary O1/O2/O3
until its far end (required O1), then if still
needed extend its first B0. That new B0 at the
far end is distinct from the initial B0 because
there are at least two O runs. Every future
neighbor is a distinct link seat, and all
possible extra shared edges/marks are allowed
by the prior exact fan. For all four run sizes
the checker finds no survivor. At k=3 the
first prescribed far B0 is needed; larger
k are cut earlier. This completes the local lemma.
