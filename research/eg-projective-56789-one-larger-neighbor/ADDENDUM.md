# Projective 5–9 cores: one larger neighbor permitted at every nonagon

Let G be a finite simple connected cubic graph with a polyhedral
cellular embedding in the real projective plane. All face sizes are
5 through 9, and any subset of core vertices may be marked and
replaced by triangles at distinct original attachments.

**Theorem.** Suppose each nonagon has at most one neighbor of size
at least seven. Then the resulting graph has a simple cycle of length
8, 16 or 32. The one larger neighbor may be a heptagon, octagon or
another nonagon; all other adjacencies and the markings are arbitrary.
In particular the nonagon graph may be a matching. This is not the
arbitrary 5–9 case, where a nonagon can have two or more larger neighbors.

The pinned isolated-nonagon result to which the proof reduces is
`Peter-EG-Max9-Isolated-Nonagons-Checkpoint.tar.gz`, SHA256
`4e3ac4f63ccea79e6227b668d42e7baac145fcecd66f2a6060037268ab2b9a31`.
It supplies the exact max9 palette and proof eliminating N8 and
N9 without any adjacency restriction, plus the marked theorem
when every nonagon touches only P/H. Run its `bash check.sh`
after extracting and verifying its manifest. The older exact
max8 local packets are linked through that checkpoint.

## Local palette reductions (allowing even N–O for these steps)

Write P/H/B/O/N for sizes 5 through 9, subscripted by the mark
count. Each simple core cycle with length d and m marks
gives every length in [d+m,d+2m] by independent paths through
the triangles. When two faces meet, their union has a simple
boundary d+e−2 marked i+j−t times, where t is the number
of marked endpoints on the shared edge. Cubicity ensures
that any common vertex of a pair of faces lies on a
common edge, so polyhedrality rules out extra contacts at
potential vertices of disk patches. Consecutive cyclic
neighbor seats are adjacent at their known primal corner,
and all seats are distinct by polyhedrality.

Assume avoidance. N8/N9 are already excluded. Under the at-most-
one larger neighbor constraint at N, the old high-P, H3 and B2
local reductions transfer, as follows.

* P4 has three consecutive double-marked edges, since its
  only unmarked vertex is single. All their neighbors would
  be N3. The middle one touches both other distinct N3,
  impossible. A P5 neighbor could only be B4/O3/N2/N3.
  Any N neighbor would touch its two adjacent seats on
  that ring, both larger faces, impossible. Thus all P5
  neighbors are B4/O3, eliminated by the earlier quantifiably
  exact selected six-face wheel.
* H3 can have a double edge only to N3. At each endpoint
  of that edge another marked H3 contact occurs, with
  neighbor in P1,B4,O3,N2,N3. At this stage these are all
  possible marked contacts (the same list for mixed
  contacts includes N3, the only double). N3 cannot
  meet P1; thus it would meet two distinct large flanks,
  impossible. H3 has no doubled edge and its marks
  alternate. A mixed N2/N3 seat likewise cannot meet
  P1, forcing its two distinct flanks both large,
  impossible. The old local H3 wheel proof with only
  P1/B4/O3 mixed neighbors now applies.
* A B2 double edge would meet N3. A B2 mixed edge
  to N2/N3, or a double edge to N3, puts that nonagon
  next to B2 and the third face at a marked endpoint.
  That face must be P1,B4,O3,N2,N3 by the B2 row, and
  P1 cannot contact N2/N3. This gives the nonagon a
  second larger face alongside B2, impossible. Thus
  old B2 mixed sectors still have exactly their old
  choices P1/B4/O3 and are isolated marks on B2.
  In the prior B2 same-pair reduction, an ordinary
  intervening face W between a mixed P1 contact and
  another type must have ordinary contact with both
  B2 and P1; the exact intersection of their unmarked
  endpoint rows is {P0,H0}, unchanged. This rules out
  mixed pair types across the short arc. The earlier
  all-P1 B2 exclusion uses only such W when the mark
  distance is three, or just the forced cross contact
  when the distance is two. Its dense selected patches
  have only B2 and its four mixed P1 neighbors. The
  same applies to the exact high-only B4/O3 patch,
  whose initial cross-contact argument uses the four
  selected mixed contacts and whose finite check uses
  only those selected faces. All ambient disk-width
  bounds used there assume only min degree five.
  Thus B2 is excluded.

These are the max8 local prerequisites pinned in the
isolated-N checkpoint; each transfer uses only the listed
neighbor choices or unchanged selected topology. Run
`python3 check.py` for the exact pair-row intersections.

## Uniform coloring at N and elimination of low N1

Among the remaining smaller faces call P0,P1,H0,B0 low,
and H4,B3,B4 high. Any two low/high nonoctagonal types of
these sizes cannot meet by the exact pair table.

Every nonagon has at least eight small neighbors, all
P0/P1/H0 or H4. Removing the possible sole large
neighbor leaves a connected cyclic ring or path of
small neighbors; consecutive neighbors meet, and no
small low face can meet H4. Thus those small seats
are uniformly low or uniformly H4. Color the nonagon
accordingly. N2 and N3 only admit H4 among those
small states, so are always high. If two nonagons touch,
both have the other as sole large neighbor. An actual
facial third of their edge, seen by both, is small;
hence they have the same color. If an N meets B, each
facial third of their edge is likewise a small face
of the N's color. B0 cannot meet H4; neither B3 nor
B4 can meet any small low face. Thus N–B contacts
never bridge the two colors.

A low N1 is impossible even if its sole large neighbor
is an octagon. Its two edge seats carrying its only mark
are consecutive in its nine-seat link. Each small seat
at this corner must be P1 (the only low small mixed
contact), and conversely every P1 adjacent to N1 takes
one of these two seats, since N1–P1 is mixed only.
If the optional large seat is at this marked corner,
the two mark seats are that large face and one P1.
All the other seven seats form one consecutive P0/H0
run attached to that P1 at its other end, away from
the marked corner. If there is no large seat, both mark
seats are P1 and the other seven are one run attaching
to both. If a large seat exists but is not a mark seat,
there are two consecutive P1 mark seats and six other
small seats of types P0/H0, in at most two runs split
by the sole large seat. Every nonempty run has an end
touching a P1 seat (removing the consecutive P1 pair
cuts the circle just once, and removing the sole
other large seat cuts this remaining path at most
once). Each such adjacency is at an unmarked N1 corner:
the marked corner is the one **between** its two mark
seats, never inside a run or at its edge to P1.

Such a run must begin with P0. A consecutive P1/H0
pair at its end makes the actual facial disk
N1/P1/H0 of length 9+5+6−6=14 and with one mark
(the P1's mark is the same as N1's, not the triple
corner). It lifts to16. A consecutive P0/H0 pair
inside a run gives the same d14,m1 facial witness.
Thus the run is all P0, and length at most one
since two P0 sharing an edge give an unmarked 8.
At most two runs of length one cannot fill six or
seven seats. This also supplies the finite seat
tests in the replay, which allow the large seat
at any position even if its particular marking
might not be physically compatible.

## No low N0 with any B or N neighbor

Suppose low N0 meets a heptagon. It must be B0 by
the color rule. Both third faces on the shared edge
are small and low. H0 would create an actual facial
N0/B0/H0 disk of length 9+7+6−6=16, unmarked;
P1 would create an actual facial N0/B0/P1 disk of
length 15 with its P1 mark on the boundary (the
other two faces unmarked), lifting16. Hence both
thirds are P0. They are the two end seats of the
eight-seat small path around N0 aside from its
B0 neighbor.

If p of those eight are P0, any such P0 flank c
must touch all 8−p non-P0 small neighbors of N0:
an absent contact with H0 would give an induced
three-face path of length16 unmarked, and an absent
contact with P1 gives length15 with one mark.
That path is a disk, because the leaves share no
edge and therefore no vertex, and glue to the
center each along their sole shared edge. The
flanking P0 c already sees N0 and B0, so degree
five implies 2+8−p≤5 and p≥5. But independent P0
can fill at most four seats of the eight-path,
contradiction. Thus low N0 never meets B. Nor does
it meet another N: N–N colors agree, low N1/N2/N3
are eliminated, and N0–N0 gives d16 unmarked.

## No low N0–O2

The only remaining candidate for a low larger
contact is N0–O2: O1
is forbidden by the pair table and O3 cannot touch
a low small third face. This edge is ordinary.

If any of its eight small seats were P0, each
such c would see all 8−p remaining non-P0 small
seats, by the same length-16/15 induced path
witness. Its degree implies p≥4. P0 independent
in the eight-seat path implies p≤4, so every
P0 has its complete neighbor list accounted for
by N0 and those four non-P0 small faces. Therefore
none can touch O2. Both end seats of the small
path must touch O2 by actual primal corners,
so all P0 would be in the six interior positions
where independence permits at most three.
Thus no P0 occurs. Consecutive P1/H0 is excluded
by the facial d14,m1 witness with N0, and the two
end seats meet O2, which cannot touch H0. Hence
**all eight small neighbors are P1**. The two
flanking P1s meet O2 on mixed edges, and since
the common N0–O2 edge is ordinary, their marks
are exactly the two distinct outer endpoints
of the O2 flank edges. The mark-to-mark arc across
the ordinary N0 edge on O2 has length three.

Further, the two flanking P1s must be adjacent:
if not, they are the leaves of an induced path
P1–O2–P1 whose d14 boundary carries the two O2
marks, lifting16. Their adjacency is ordinary
because they have distinct sole marks. This
gives a selected K4 on N0, O2, and the two
flanks, with the two known actual triangular
facets along N0–O2.

In this selected K4 let a,b be the two distinct
endpoints of N0–O2, with L at a and R at b for
the P1 faces. Let x,y be the marked far endpoints
of O2–L,O2–R. The remaining dual triples N0LR
and O2LR cannot be actual facets. At N0 the three
selected neighbor seats O2,L,R are already
consecutive in the two pairs O2L and O2R
(the known facets). If LR were also consecutive
there, the three would form the whole cyclic
link, contradicting degree nine. The same
argument at O2 uses degree eight.

In the facial pentagon L its two selected edge
contacts to N0 and O2 meet at a. The L–R edge
is disjoint from both these edges inside L:
otherwise N0LR or O2LR would also have an
actual corner. There are just two remaining
perimeter edges of L (five total minus the
three selected shared edges). They separate the
ends of L–R from the two ends of the two-edge
path formed by L–N0 and L–O2. Both gaps must
have positive length, hence each is one edge.
In particular x is joined by a single edge to
one endpoint z of L–R; R gives the analogous
edge y–z′. None of the L–R endpoints can be a,b,
x or y (that would give one of the forbidden
additional actual corners). Also x and y are
distinct by their distinct O2 boundary positions.
Consequently the sequence
a,b,y,z′,(z if z≠z′),x,a is a simple cycle of
length five or six, traversing L–R exactly when
z≠z′. Its only marks are x,y: a,b lie on unmarked
N0 and z,z′ lie on L/R with their unique marks
elsewhere. Both length-five and length-six
cycles with two marks lift to eight. This
excludes the last low N–O contact. The independent
check `k4.py` reconstructs the two possible
selected primal patches and checks the lengths.

## Finish with the same local octagon reductions

Every low nonagon consequently meets only P/H.
Colored high nonagons cannot meet any low
nonoctagonal face: small neighbors of high N are
H4, high N–B contacts have high B by the facial
third rule, and N–N partners have the same color.
They may meet octagons, including octagons that
also see low contacts elsewhere. This is harmless.
In the proof of
`Peter-EG-RP2-Facial-Octagon-High-Localization.tar.gz`
(SHA256
`a9a069ca0f25a4c5fe126d17a46764d254f2fc8b738e243b53ea97a385dc038e`),
J is the induced graph of low-touching octagons,
and complement-side colors can have proxy high
faces. The same separation between low and high
in the complement of J holds here: a high N
cannot see a low nonoctagon, and cannot see
an octagon designated low in the complement
(all outside-J octagons are high by definition).
Low N never touches O, so it cannot enter a low
flank or alter any of the actual low P0/P1/H0/B0
neighbor choices in the finite octagon checks.

Every exact primal patch chosen in the max8
octagon reductions uses only the selected
octagons (and any specified low small flanks),
never any of the high-side neighbor faces.
High-side colors follow the actual common
facial thirds and the lack of complement
low–high adjacencies, not their size. Unselected
vertices in disk-width/separator arguments need
only have degree ≥5; the new high nonagons
have degree nine. Thus the local elimination
of facial J triples, and then the no-facial
transition proof, transfer entirely. In
particular they eliminate J as in the isolated
nonagon checkpoint. Connectedness, together
with the existence of low pentagons by Euler,
then rules out the separated high faces,
including all high N and all O. Any remaining
nonagons are unmarked and only meet P/H, so the
pinned isolated-nonagon theorem completes the
contradiction.

For reproducibility, the earlier local forced
facial-J and no-facial transition arguments
are pinned through
`Peter-EG-RP2-All-Partial-Truncations-5678.tar.gz`,
SHA256
`4dcd7ff35e15e1e662249035cc40e5fadcc3161a60e5d1a06a6095b319461f1f`.
Only those local arguments and their audited
high/low separation are transferred, not
the terminal fact about max8 face sizes.

An avoiding map in the unresolved arbitrary
5–9 case must therefore have a nonagon adjacent
to at least two faces of sizes 7–9.

## Replay

Verify the manifest and run `bash check.sh`.
The checks are exact integer palette/seat tests;
the transfers and topology are written, not Lean.
No publication or priority claim is made.
