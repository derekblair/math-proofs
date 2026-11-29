# Ordinary-kernel proof of the odd affine base-one C32 theorem

`BaseOneCatalogue.Standard.odd_base_one_has_c32` is an actual graph-cycle
statement. It assumes a finite abelian additive fiber of odd cardinality,
two commuting additive linear parts, three pointwise distinct affine
matching maps (including identity), and transitivity of the derived
action as expressed by `Transports`. It produces a simple labelled
32-cycle in that graph. It is not a theorem for arbitrary minimum-degree
graphs or for an arbitrary even affine fiber.

The proof closes the two literal words, reflects every same-shore
collision into three univariate integer polynomial constraints, and
checks a finite certificate of a simple root chosen from {0,±1}³.
It checks 1,210 selected exact polynomial identities and all 870
paired routes. The exact row and route predicates compile in separate
modules to bound memory; this adds no trust requirement. The ambient
fiber result then follows from the actual residue fields and jointly
surjective affine projection, without a section. The root statement
over arbitrary fields of characteristic other than 2 concerns their
full product, not one connected component of that infinite graph.

Run `bash replay.sh /path/to/prepared/mathlib4` with Lean 4.27.0
and Mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900. The first
generator proposes the arithmetic witnesses, and the second only
rebatches source declarations. The exact source hashes are checked;
Lean independently rechecks all local and global proof obligations.
The endpoint uses only propext, Classical.choice and Quot.sound,
with no native_decide, no compiler oracle and no unproved axioms.
