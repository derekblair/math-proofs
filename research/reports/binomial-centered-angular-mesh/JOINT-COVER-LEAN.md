# Kernel-checked rational cover of the compact angular triangle

`JointCover.compact_check` verifies **all 1,129 accepted rectangles** of
the exact local guard. The tree has 90 additional leaves discarded only
when the lower r endpoint exceeds the upper s endpoint. Lean checks each
of 170 subtrees with `decide +kernel`, then checks their exact assembly
into the root. `compact_of_check` proves that the tree covers every real
point of 0 ≤ r ≤ s ≤ 3, and transfers any sound leaf predicate to that
whole triangle. No trust in the Python generator is needed.

`angular_rate_box`, `sample_floor_sound` and `aBound_sound` verify the
box-specific bounds on the continuous scale and integer sample size.
They use Mathlib’s rational bounds on pi and a theorem verifying the
integer-square-root approximation. `recipRootHi_sound` is the directed
square-root reciprocal guarantee needed for the four-panel mesh bound.

Generate and independently check the exact rationals in Python, then
replay the Lean arithmetic and geometry:

    python3 generate-joint-cover.py
    bash VerifyJointCover.sh lean -j1 --stdin

The generated tree has maximum depth 22. Python finds that its maximum
rational upper rounds up to 199999843/100000000. Lean checks the strict
comparison with 2 in every leaf. The stitched input SHA-256 is
`e8b0ecdceadc7e304410ebc896b1dab3c2df1a719f36ebf65fd69d3d04a2bd1f`.
Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
exited zero with only standard axioms.

This is **not yet a real-valued compact convergence theorem**: the cached
moments, rational kernel/endpoint minima, and directed four-trapezoid
mesh formula are not all assembled into leaf soundness. Unbounded tails
and the sparse middle guards remain separate.
