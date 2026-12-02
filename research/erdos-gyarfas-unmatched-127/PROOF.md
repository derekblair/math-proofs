# Order 125 excluded in the unmatched disconnected exterior

Use the minimum-order unmatched disconnected exterior reduction
in the [order-125 lower-bound predecessor](../erdos-gyarfas-unmatched-125/PROOF.md) and [ring repair note](../erdos-gyarfas-ring-phase/PROOF.md).
Each true pole is simple with exact portal degree two and all
other degrees at least three. Pole orders are n,m and the whole
graph has order N=2(n+m)+13. The generic pole floor 25 and prior
complete exclusion when both orders are at most 30 reduce N=125
to (n,m)=(25,31). This note excludes **all** such spectrum pairs,
not just the earlier abstract pair or exactly-five spectra.

The old individual shifted hits are 0,1,2,4; forbidden shifts
are 3,5,6,8. The old joint shifted hits are 0,1,2,3,4,5,7;
forbidden shifts are 6,8,9. The ring lemma adds a mandatory
dyadic hit for rS_X+sS_Y+j whenever k=r+s≥2, 0≤j≤k and
M−k+j<N, where M=rn+sm. It also adds j=k+1 when 2M+1<N
after one subdivision and doubling at the sole defect.
All repeated-copy sums are Minkowski sums. These are necessary
conditions on actual terminal paths. The replay enforces the
strict comparisons: in particular 2 copies of order 31 at
the doubled +3 offset have order exactly 125 and are not
used, while 5 copies of order 25 with a fusion are used.

## Capped maximal worlds

Fix any cap for Y. Remove all individually forbidden lengths
on each side. Define two lengths compatible unless their sum
plus one of 6,8,9 is dyadic. For any actual candidate X, replace
Y by **all** compatible lengths under the cap, obtainable as
an intersection of neighbor sets of X lengths. Then replace
X by all compatible lengths for this enlarged Y. Original
lengths remain present, so every required hit remains true:
only cross-incompatible lengths are rejected. Enumerating all
possible intersections (including the unrestricted set before
intersecting) and enforcing the exact mandatory hits therefore
covers every actual spectrum pair under the cap. Saturated
profiles need not be realizable. The independent replay also
scans every small-side subset and saturates directly, giving
the same sets of maximal pairs.

The 31-pole can only have possible paths of length ≤25, 28
or 30; 26,27,29 are respectively excluded by old +6,+5,+3.
For a largest actual path 30, there are seven compatible
maximal Y profiles. Fix each actual Hamilton path 30 and
test only the route chords: 5,7,10,10,13,11,12 chord states
respectively, all close. For largest actual length 28, use
the cap 28. Four maximal profiles remain. Fix path 28 with
exactly two outsiders; their only induced graph possibilities
are the empty graph and single edge. The four profiles give
0,88,112,172 complete outsider attachment seeds respectively,
all failing the subsequent degree/chord search. For the last
branch Y has neither 28 nor 30. Cap 25 leaves the single
maximal pair
    X = {4,6,15,16,17,18,19,20,21,22,23},
    Y = {12,14,15,16,21,23,25}.
The old role A (8-cap) must have a length-four path, so it
cannot be the 31-pole in this branch. More directly the old
+7 hit on the compatible pair can only be 4+21+7=32, since
the only pair summing to 25 is (4,21), and other powers are
outside the range of the shifted sums. Thus the 31-pole has
an actual path of length 21 and the role disjunction is not
silently relabelled. Fix that route. Among all 1,121
C4/C8-free canonical graphs on its nine outsiders the
attachment recursion visits 195,438 states and finds no
complete seed. Hence the remaining branch closes.

## Route-fixed validation

The inherited route checker retains all vertices, fixes an
actual route as a backbone, and enumerates every induced
outsider graph up to isomorphism (trivial for 0,1,2; for nine,
hereditary generation of C4/C8-free graphs with complete
individualization/refinement canonical form). It considers
every attachment set meeting outsider degree and exact portal
caps, retaining only edges consistent with the prescribed
portal-length superset. Any pair of two attachments at
spacing d on the route yields a cycle d+2 and terminal
shortcut length L+2−d, so failing either necessary test is
safe. Incremental checks exclude every literal newly created
C4,C8,C16 and every forbidden actual simple portal path.
An optional path chord at span d similarly gives d+1
and L+1−d. Fill degree deficiencies recursively, choosing
one vertex and branching on every permissible chord
incident with it. An actual completion contains a choice at
every visited deficiency. Ignoring surplus chords cannot
create a forbidden cycle or path. The next dyadic after 16
is 32, too many vertices for either side. Thus a zero
completion result rules out the graph with that actual route.

For the requested explicit-five diagnostic, independently
enumerate every exactly-five subset of each side, saturate
the partner, and recompute all hits. At (25,31) exactly two
small-side five spectra remain: (4,6,15,16,23) and
(4,14,15,16,23); their actual path 23 leaves one outsider
and closes after 10 and 6 completed attachment seeds.
At (31,25) exactly two large-side five spectra remain:
(15,16,19,28,30), (15,16,21,28,30); fix actual path 30 and
each closes in three Hamilton chord states. The separately
named old five-length abstract model is also impossible on
its exact large side independently (seven Hamilton states).
This diagnostic is strictly weaker than the full cap proof.

All N≤125 are now excluded in the specified unmatched
disconnected exterior branch, so its lower bound is **127**.
This is a computer-assisted finite exclusion, not a Lean
formalization or a proof of Erdős–Gyárfás. The all-order
route obstruction for five lengths is in STRUCTURE.md.
