# Power-of-two cycles from orientable cubic port rotations

Lean theorem `EGRotation.dyadic_of_orientable_cubic_rotation` takes an actual finite cubic Mathlib graph of girth at least six and a tail-preserving fixed-point-free permutation of its darts. On cubic port sets this gives a cyclic order; the proof separately constructs such a rotation for every cubic graph. Faces are the actual successor permutation's cycle classes, with χ defined as the number of vertices minus edges plus classes.

The graph contains a genuine simple cycle of length 8 or 16 if n > 56 max(0, −χ). The proof derives all boundary lists, their adjacency and nonbacktracking, two occurrences of each physical edge and facial lengths at least six. It does not assume any face data. The dual end pair is indexed by each original graph edge, retaining loops and multiplicities. The new proofs are ordinary Lean; the endpoint inherits compiler trust from the prior two local atlases.

The [topological interpretation](TOPOLOGY.md) is a separate written argument, not a Lean proof of surface realization or minimum Euler genus, and this result does not settle the general Erdős–Gyárfás conjecture.

Run `LEAN=lean bash replay.sh` with Lean 4.27 and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
