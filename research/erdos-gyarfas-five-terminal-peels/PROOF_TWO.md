# Two-terminal-peel chamber (follow-up to the three-peel archive)

Use the assumptions and proof of exact spectral translation in
Peter-EG-Exact-Five-Terminal-Peels. A two-step chain has peeled
spectrum (S_2=S-2) with exactly five paths. It forces both original
offset tests in that note for k=2. When generating these arithmetic
profiles there is no required double-hit entry: four individual
shifts can be hit using five values. Generate any missing shift
by an actual value from the bounded set in the note, then fill any
unused slots and impose every prior filter unchanged.
The relaxed arithmetic screen leaves 5,575 profiles. The same
span and grouped contact-union capacities reduce them consecutively
to 419 and then 223. Positive arithmetic survival is not graph
realizability.

The sole capacity-surviving profile having a five-contact triangle
and parity matrix is
[
S_2=(2,7,20,29,32),qquad \Delta=(0,3,12,25,30).
]
The unique allowed five-contact matrix lists deficits (3,12,25,30)
by successive index separations. It is not an actual tree metric
on a spine of length 32. To see this, let (x_0<\cdots<x_4) be
the contact indices on the spine. After removing the two boundary
edges, the chosen inside tree distances satisfy
(d_{ij}=x_j-x_i-\delta_{ij}-2).
For the quartet 0,1,2,3, the difference
((d_{02}+d_{13})-(d_{03}+d_{12})=25+3-2\cdot12=4).
Since the maximum of the three four-point sums is attained twice
in a tree, (d_{01}+d_{23}=d_{02}+d_{13}),
which forces (x_2-x_1=(24-6)/2=9).
The shifted quartet 1,2,3,4 likewise forces (x_3-x_2=9).
The ear for 03 has length at least two and deficit 25, so
(x_3-x_0≥27), forcing (x_1-x_0≥9).
Likewise (x_4-x_1≥27) forces (x_4-x_3≥9).
Thus the whole span is at least 36, impossible. This holds even
when chosen inside neighbors coincide, because the four-point rule
is valid also for tree pseudometrics. No other profile admits even
a necessary five-contact rank matrix, so only two/three/four-contact
representatives are needed throughout the exact replay.

The source's optional compiled kernel is a direct marked-vertex
DFS for deciding if adding a single weighted edge closes a
dyadic cycle or whether the current skeleton has an illegal
terminal path. Its recursive edge and vertex semantics are
identical to the original Python verifier, and the state-local
candidate cache only avoids repeated temporary insertions. The
choice to omit enormous p≥3 gap masks only relaxes the test:
all weighted paths are still checked, and any actual graph remains
represented. The earlier 48 exact profiles serve as reference
tests: both engines reproduce the same negative results and
the same exact state counts. The exact-two-stage domain needs
no assumption that its compressed trees realize the full S_2.

All 223 exact profiles are rejected (44692 branch states)
with no reduced-cover survivor. Hence every balanced exact-five
side admits at most one admissible peel. In an actual balanced
cut side the original portals cannot share any neighbor, since
the common neighbor with the cut vertex would give C4. Therefore
if both portals had a cubic/high neighbor split, peeling either
would leave the other's two neighbors and their degrees unchanged,
and they could be peeled in succession, contradiction. At least
one original portal consequently has two cubic inside neighbors.
After the possible single peel, both current portals have two
cubic inside neighbors. This does not exclude zero- or one-peel
sides and does not resolve the general articulation case.
