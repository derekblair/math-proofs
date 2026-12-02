# Unrestricted max-nine: smaller-neighbor color is globally homogeneous

In a finite simple connected cubic core with a polyhedral cellular
projective embedding and facial sizes 5–9, mark any vertices for
partial triangle truncation. If its truncation has no 8-, 16-, or
32-cycle, every nonagon's smaller neighbors (sizes 5/6) all have the
same color: lower P0/P1/H0, or upper H4. This holds **without any
larger-neighbor quota**, including nonagons with no smaller neighbor
(the claim is then vacuous). It does not settle the full max-nine
or Erdős–Gyárfás conjecture. Exact kernels, not Lean.

The proof uses the unconditional P4/P5/H3/B2 and N8/N9 exclusion.
The full quota-three result and its mixed-flank tables as local
selected diamonds are in edbbfa7df39dfe1560a7a499444433397c799ddd814dddc0a01f43da69a96e94.
The full quota-four packet b2b48eb939cb62544e11d195b2f1bbdd6ae50b801cd217436075c9d37eb2ff14
provides quota-independent switching length-two/three local
exclusions, the additional true-O low B0 extension, and
nonconsecutive lower smaller runs at N1.
The q3 extra-N fan outputs 324/0 and404/0 used below are
in 3e471fcd3e1e915abc953e09c9a598f607c4186e3866651be39588ac210ac227.
The true-O singleton tests, P0/H0 prefixes and append checks
are in the earlier full quota-two packet
c5c55fbaea683380d0a0928a2a6e141c1c246c2ece0d47e28a7a137671db1eed.

A selected core simple cycle of length d with m marks lifts to
all lengths in [d+m,d+2m]. Any actual adjacent facial pair
has a unique shared edge; by cubicity a common vertex is on
that edge. Thus both the pair perimeter arithmetic and the
actual-corner fan attachment recipes of the cited packets work
with arbitrary unknown outside faces. At each new slot the
new face is distinct from those already selected because the
nonagon's link is simple and selected slots are distinct.
The two outward edges at the known pivot fix two shared
contacts; select every optional extra prior shared edge,
every edge ordering and positive or genuine zero gap
composition, and each compatible mark mask. The replay
checks all simple cycles up to length 32. No other prior
face intersection can occur.

## No mixed N1

Call a nonagon mixed if it has at least one smaller face
of each color. Each consecutive smaller run is one color
because opposite colors cannot be adjacent. Any mixed
nonagon is N0/N1 (N2/N3 cannot see smaller low).
There is an even positive number of color switches
through larger runs. A switch through length two or
three is impossible by the cited local quota-four
tests (these need only that local run and its actual
flanks, no quota). There cannot be two switching
runs of length at least four in the nine-link:
those use at least eight larger seats, plus at least
two distinct smaller seats. Thus every mixed
nonagon has a singleton switching larger slot,
called a true transition. Its actual flanks are
a smaller low face and H4. A true partner has type
O1/O2 or N0/N1 (sees low smaller); a B cannot
be adjacent to both colors.

At N1 all low smaller runs are singleton, even if
higher smaller faces occur elsewhere. Here is why
the preceding local tests apply: H0 next to any
lower smaller gives the actual d14/15,m1 triangle,
and P0–P0 is already forbidden. There are at most
one P0 and two P1. Two P1 would be consecutive and
share the N1 sole mark at their actual common
corner. At least one side of the P1/P1 run is
adjacent to a larger neighbor (only one P0
possible, and H4/H0 cannot be their smaller
neighbor at either unblocked side). This is
exactly the previous local P1/P1 test (40/0).
Now a consecutive P0,P1 has a marked far
P1 corner toward a larger type O2/N1; the
same previous local extension is 40/0. None
of these checks used any distant higher
smaller faces.

At a prospective mixed N1, select a true edge, its
lower flank L=P0/P1/H0 and actual high H4. Both
flanks' true triangular facets are known;
they cannot touch by their colors, so the
selected dual diamond and its marks are exact.
Since L is singleton, its next far N1–L
corner has a larger face A, distinct from
the known true partner; A is O1/O2/N0/N1
since it sees smaller low L and cannot be B0
(N1 pair) or Bhigh (L pair).
The exact next-face check gives 23,447 masks
and only one survivor: type ordered
N1,true N1,P0,H4, added N0. There are still
more slots on the N1 link, all distinct.
Extend the next face beyond this N0. It may
be any larger palette label; if smaller it
is P1/H0/H4 (there is at most one P0 at
N1 and one is already selected). The code
checks all these choices and optional shared
edges. Final totals 2,381 masks, zero; the
separate larger/smaller buckets are 2,362+19.
The row identity is asserted before excluding
a second P0. No outside slot colors are imposed.
So no N1 can be mixed.

## No mixed N0

The short exact N0/H4/A/B fan, with H4 then any
two consecutive larger slots A,B, closes without
any other neighbor requirement. Start from the
actual N0/H4/A triangle and all compatible marks;
add the next larger B (all ten larger palette
labels). The seven possible initial types A
yield 999,547,1011,1784,226,1237,2805 extension
masks respectively, none survives. This is the
unrestricted short prefix portion of the reverse
block checker, and does not impose any label on
the following neighbor. Consequently a larger
run adjacent to H4 at any N0 is a singleton.
All color switches at mixed N0 are true singleton
slots.

A true NN at N0 would make its N partner mixed
through the two actual smaller flanks, hence
N0 (mixed N1 excluded); N0–N0 gives 16 unmarked.
So a mixed N0 has a true O, necessarily O2,
with actual smaller low P0/P1 and high H4.
The low-side continuation of the checked
local fan eliminates it, independent of quota.
After that P0/P1, if next O it is O2 (sees
this lower), and the existing singleton smaller
two-O fan only needs the known high H4 on the
first O; no assumption on the second O's
farther flank is used. If next N, it is N1
and the 324/0 extra-N extension suffices.
If next B0, the P1 case is actual d15,m1,
and the P0 case is the verified 4/0 B0
extension; no Bhigh can follow the lower face.
If next smaller, exact checking forces P0,H0.
Beyond the H0 a smaller is already excluded
(another exact fan or P1/H0 actual d14,m1);
an O cannot meet that H0 in the N0 palette;
a B0 gives actual d16 and Bhigh cannot see H0;
and the N1 extra-N case has 404/0. All next
slots are covered. Thus mixed N0 too is absent,
proving the claimed global homogeneity.

## Consequence: three mechanisms remain beyond quota four

Any counterexample in the unrestricted max-nine scope must
have at least one of these local features:

1. A homogeneous-lower N0/N1 with at least five larger neighbors.
2. A nonagon with smaller upper H4 neighbors and a hidden B0
   heptagon neighbor; it must be N3, and B0 occurs at
   least two slots in from both ends of its larger run.
3. A nonagon without any smaller neighbors (all nine larger).

Indeed, if (3) absent, every N has a nonempty smaller color.
A high N1/N2 cannot see B0, and a high N0 cannot hide B0
since every larger run adjacent to its H4 is singleton
(short prefix above). This is incompatibility with B0
at any such actual smaller flank. A high N3 cannot
place B0 at a larger-run end; if at distance one from
an end the older hidden-B0 singleton or B0-pair exact
patches already exclude it, independently of run length.
Thus absence of (2) leaves no high-to-low B incidence.
If (1) absent, each lower N has quota at most four.
The homogeneous-low N1 proof excludes it in that range.
At a lower N0, common smaller flanks preclude upper
N neighbors at large-block ends. The existing homogeneous
quota-four local tests (partitions [4]/[2,2] and smaller
quota) already exclude any larger contacts; their
replay allows other N labels without imposing their own
larger quotas, so this remains valid with upper
higher-quota vertices. Then all low N are isolated
among larger faces, upper N can be proxy-high in the
same max-eight octagon localization, and the old
isolated-N finish gives a cycle. This proves the
trichotomy, not elimination of all its alternatives.
