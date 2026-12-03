# Radius-seven pair exclusions from incompatible deck phases

Fix the 238-vertex cyclic seven-sheet starter with weights
`(1,1,2,2,1,29)` and gains `(1,1,5)`. A *reference* is an
arbitrary simple deck-invariant cubic completion of this starter.
A hypothetical target is a cubic completion on the same vertices
with no simple cycle of length 4, 8, 16 or 32. Only matching edges
outside the immutable starter may differ.

The [14-full-orbit obstruction](CORE-AND-ROBUST.md) says no target
contains 14 intact matching orbits. A reference has 15 complete
orbits of size seven. Consequently if a target differs in at most
seven removals, the removals cannot be concentrated in one orbit.
The [radius-six search](RADIUS-SIX.md) already excludes six or fewer.

**Phase-pair lemma.** Consider two disjoint matching orbits
\(a,b\) present in a reference. Suppose the graph consisting only
of the starter and these two orbits has two literal dyadic cycles
with exactly one matching edge from each orbit, and the relative
deck phases of their two matching edges differ. Then the reference
is not within seven removals of a target.

Index the seven translated edges in each orbit by \(\mathbb Z/7\).
Translate each witnessing cycle to use the edge \(a_0\). If its
other matching edge is \(b_s\), its seven translates must all
be hit by removing some \(a_i\) or \(b_{i+s}\). The translated
cycles' matching-edge sets are pairwise disjoint. Thus seven removals
are necessary, all in those two orbits. If \(A,B\subseteq\mathbb Z/7\)
record the deletions, then
\[
 A\ \dot\cup\ (B-s)=\mathbb Z/7.
\]
With a second phase \(t\ne s\), the same identity implies
\(B-s=B-t\). Translation by \(s-t\) is a seven-cycle and so
\(B\) is empty or full. Thus all seven deletions lie in just
one orbit, violating the 14-full-orbit obstruction.

The stage checks **468,360** two-orbit configurations with that
property. It checks all 1,535,036 position-disjoint pairs in the
strict-unary-prefiltered pool. Each reported row records the two
orbits, two distinct phases and their cycle lengths. A separate
C++ verifier works on the literal expanded 238-vertex graph rather
than the discovery generator's weighted compressed paths. It fixes
the \(a_0\) matching edge and independently finds a simple
complementary path of the prescribed length through exactly the
specified \(b_s\) or \(b_t\) edge. Hence only pairs with literal
witnesses are counted.

Run `bash replay_radius7_phase.sh` beside the earlier #233 helper
sources `robust_unary.cpp`, `noninvariant_pool.py`,
`shape_replay.py`, and `symmetry_cuts.hpp`. The expanded verifier
also passed on every generated row. The partial radius-seven
reference search still has candidates under the currently checked
necessary constraints; neither a target matching nor full
radius-seven exclusion is claimed. No Lean verification.
