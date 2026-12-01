# Natural original maximum facial size ten in the real projective plane

**Theorem.** Every finite simple connected cubic graph having a
polyhedral cellular embedding in the real projective plane with
all facial lengths at most ten contains a simple cycle of length
4, 8, 16, or 32. No restriction on the placement of original
triangles or decagons is imposed. This is an analytic proof with
exact finite checks; it is not a Lean formalization or the full
Erdős–Gyárfás conjecture. It does not cover arbitrary marking of a
max-ten core whose expanded facial lengths might exceed ten.

## Inputs and exact natural palette

Assume no target cycle. Simultaneous contraction of all original
facial triangles marks their centers. The core remains simple,
cubic, connected, projective, cellular and polyhedral; each
remaining original face has length d+m, where d is its core
size and m its number of marks. The input inequality is **d+m≤10**.
This follows from the facial triangle transfer
`4e232d556560f8382651960572f66919fe0e7abcdc02a43e29bdd60c91c11e74`.
Use the guard packet
`bc3741d40f1048f1fa72d1adf19be8327d1d1c2c2abd777d372c6b07915b1136`
for eliminating 3-/4-sided core faces and the remaining exotic
P/H/B mark states. It leaves only sizes 5–10 and labels
P0/P1,H0/H4,B0/B3,O1/O2,N0/N1,X0 (size 5 through 10 and mark count).
In particular every core decagon X0 is unmarked.

Let q denote the number of a chosen X0's larger neighbors of
sizes 7–10, not the number of X0s. The quota-six packet
`8e916ee778e19021c64e5c64f968afe8e6a714dbe87a8f9fa287dbeb37a6583d`
gives q≥7, using its previously sealed q4/q5 dependencies, and no
H4 contact by the guard. There are at most seven X0 neighbors
and not seven consecutive, by
`3454457abc061d20915448f1397cedba5f8942785b97eb95207d9531b9235a9e`
and `cb7a7231e35b17fe53be1cd3c1b67dcee953802baa6e82cbbac4b427637915f8`.
There is at most one P0 anywhere in the rim. The high priority
and no-unmarked-rim reductions
`ca9b2153ddcb7dc9db078c2c9327d1950a24f85337cd7289e0883ce210fba8a7`
and `2bb5af62fb5faa0e0a9705954825cd8709cd78df59036bab95bcc43df28ab2d5`
exclude B3/O2 contacts, and ensure that every X0 has at least
one N1 or O1 neighbor. In shorthand throughout the remaining
steps, H denotes H0, M denotes N1, J denotes O1, and other
letters P,Q,B,N,X denote P0,P1,B0,N0,X0 respectively.

## H0 flanks for the highest marked larger type

On the ten-link choose highest marked larger type M if present,
otherwise J. Root at any occurrence of the chosen type and read
the rim in either direction. Its next face can have any
permissible label unless excluded by the following exact checks.
For M, all immediate successors B,J,N,M,X are excluded by the
dynamic-prefix actual-incidence check; its combined last tested
depth 5 is 3,118,888/0. If the next face is P or Q, equivalently
require consecutive M and P0/P1 somewhere in the rim. Root at
the necessary five-window centered on that lower face, requiring
one of its immediate flanks to be M. Its allowed window types
are precisely the previously exact five-window overapproximations,
with reflection allowed. The last tested depth 5 counts are
354,443/0 and 164,915/0. Thus both actual flanks of every M
in an M-present rim are H0. **No such inference about J's
flanks is made on an M-present rim.**

If there is no M but at least one J, all immediate successors
B,J,N,X,P,Q are excluded by the analogous exact dynamic-prefix
check (last tested depth 6 is 65,153/0). For this check and for
the final residue it is valid to allow at most two J anywhere:
any two O1 are nonadjacent by the pair boundary test, and the
induced three-leaf star X0 with three O1 has simple perimeter
d=28,m=3, lifting32. If two J appear, every N0/X0 rim face
must touch one of them; otherwise those three leaves give
d=29/30,m=2 around X0, also lifting32. In J mode the two actual
flanks of each J are therefore H0.

The prefix routines start from the actual center/first-two
facial triangle, and choose every compatible subsequent
typed slot and geometrical appendix. A typed label at a
partially visible P/Q window must agree with some projection
of its previously exact full necessary list. The quotient
by orientation in the lower-window runs is valid because
it changes only the read direction of the actual link.
The lower/large counts, no more than one P0, known X0
support and exact 3-/5-window filters are only necessities.

## The last q7/q8 typed rings

Every X0 remaining must have a highest marked slot (M or J)
with two distinct H0 flanks. Hence q≤8, eliminating q9/10
outright. There are at most two occurrences of the highest
marked type: each wants two H0 neighbors and the rim has
at most three H0. Three marked slots with three H0 would
use both edges of each of those H0s and each of the marked
slots within that six-element subset, impossible on a
connected ten-cycle. Independently the number of J is at
most two on every rim. Again J's flank requirement is used
**only in J priority**, not in the M priority case.

Start at H–M–H or H–J–H, choosing the minimum representative
over every cyclic rotation/reflection rooted at a highest
marked slot with its preceding H. Allow all other labels
consistent with its priority, mark-flank necessities,
and both cyclic 3-/5-window lists. The word enumeration
gives 8,239 M-mode rings (q7 6,106; q8 2,133), and 2,814
J-mode rings (q7 2,173; q8 641). The exact geometric trie
leaves none. Its last tested depth is 6 for M with
73,040/0, and 5 for J with 471,475/0.

## Geometric and replay coverage

Every actual new position is distinct by simple duality,
and shares the two prescribed edges at its known actual
far corner. All other shared edges, at most one with
each old face, are individually optional; a primal
vertex contact would also require a shared edge by
cubicity and polyhedrality. All edge orders/orientations,
positive gaps and actual zero gaps, and each compatible
mark are enumerated. An already occupied third-face
position cannot take a distinct added face. The cyclic
seal asks only that the last and first selected adjacent
slots share an edge; this is necessary and may retain
extra geometries, which does not affect a zero output.

Every rejection uses a selected simple cycle of length d
with m marks whose lift interval [d+m,d+2m] contains a
target. The native predicate fixes the least vertex,
tests only one orientation, excludes repeated vertices,
and uses exact bit arithmetic, stopping long recursive
paths only after testing the current closure and finding
d+m≥32. The 64-bit and wide 128-bit routines compare
against independent Python cycle enumeration on 4,500
and 4,947 deterministic controls. The primal patch
construction remains Python throughout.

The two bundled window files are the exact q6 replay
outputs (not introduced assumptions). check_prereq.sh
regenerates both from their included sources and diffs
them bit-for-bit. Main check.sh reuses those outputs
to avoid replaying the same dependency by default.
REPLAY.log records the two controls, completed prefix
ledgers and both final residue checks. The last line
of each intentionally stopped prefix run summarizes
its last completed branch; no incomplete branch is
used. Because every priority and remaining ring is
excluded, no X0 exists. The earlier joined unrestricted
max-nine marked-core theorem now applies to the
resulting 5–9 core and gives a cycle of length 8,16,32
in its actual truncation, the original graph. If the
original had a 4-cycle at the outset, that already
settled the theorem.
