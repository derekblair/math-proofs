# Three-face gluing and the H0/H0/N1 local 16-cycle

Three graph paths connecting a,b,c in a triangle pattern, with pairwise disjoint interiors that also avoid the third endpoint, assemble into a CycleWord. When their edge lengths are 4,4,7 and exactly one interior vertex on the third path is marked (no marked endpoints), the source is an actual core CycleWord of length 15 with one mark. Under the valid port assumptions, the theorem constructs an actual SimpleGraph CycleWord of length 16 in the partial truncation. The reusable word_lift bridge allows arbitrary list CycleWord as the core-cycle input to the previously checked lift theorem.

The theorem assumes the three complementary paths and their intersection properties. It does not prove topological adjacency, existence of this interface, a reduction over all graphs, or the full Erdős–Gyárfás conjecture.

Replay with the two-face packet modules compiled and on LEAN_PATH, using the same Lean and Mathlib. Run lean -o ThreeFaceGluing.olean ThreeFaceGluing.lean; lean AuditThree.lean. THREE-COLD.log pins the dependency checksum and records fresh verification with only the three standard axioms.

