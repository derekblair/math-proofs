# Three-face boundaries from a cubic combinatorial face system, in Lean

The input is a Lean SimpleGraph with cubic neighbor sets and a family of genuine simple facial cyclic words. Every graph edge must occur in exactly two distinct facial words as an unordered cyclic edge, and those words must intersect exactly at the edge endpoints. No local sector order, chosen start or orientation of any given face word, auxiliary boundary paths, or prescribed face lengths or marks is part of the global input.

- `CubicFaceSystem.local_star` derives exactly three incident faces at every vertex, with all three sectors and the exact face-label characterization.
- `CubicFaceSystem.outer_cycle_at` derives a genuine simple outer cycle at every vertex. Its length is the sum of the three incident face lengths minus six. Its mark count is the sum of the face mark counts minus three times the center mark and once each of the three spoke-endpoint marks.
- `polyhedral_star_lift_interval` applies to each such local star: for outer length d and mark count m, every d+m+k with 0 <= k <= m is realized by an actual simple cycle in the triangle-truncated SimpleGraph, under the port laws.
- `polyhedral_h0_h0_n1_lift16` gives the particular 16-cycle from facial lengths 6/6/9 and mark counts 0/0/1, when present.

The argument extracts the complementary paths from the original raw cyclic words, and then uses the exact pairwise vertex intersections to prove the outer cycle is simple. The included four earlier source modules are unchanged dependencies, included to make the replay self-contained apart from the pinned Mathlib installation.

Verified with Lean 4.34.1 (commit 5045d0056413266e57c625dcd7c365b10e377c52), Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, fresh local oleans for all eight source modules, and four independent import audits. No warnings and no sorryAx; the named main results use only propext, Classical.choice and Quot.sound. Run `bash replay.sh /path/to/mathlib-enabled-lake-project` with its dependencies already built.

Not established: that a topological embedding in a particular surface supplies the combinatorial axioms in Lean; that a particular locally forcing mark pattern occurs; that the case elimination is formally exhaustive; or that the unrestricted Erdős–Gyárfás conjecture holds.
