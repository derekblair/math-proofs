# Separate finite-field negative-audit specification

For one sign, use the exact same already derived gauge-fixed one-zero
constraint model, not an independent derivation of the geometry:
(R x = r) and (I_j x \ne b_j), with all arithmetic in F3. The production
protocol's genuinely separate literal Latin-table check remains unchanged.
Here the comparison is independence of solving strategies on the same
model. Both Gauss/emitter and split return the same one-bit feasibility;
on nonempty charts the separate literal count and all exterior geometric
checks are still required.

1. Negate the RHS and read each row as an affine form. Normalize a nonzero
   pivot by multiplication by a field unit. A multiple of a zero equality
   can be added or subtracted from any row without changing its evaluation
   on the solution space. Forward echelon substitutions are invertible
   equality row operations. A constant nonzero equality is impossible.
   Otherwise pivot values can be reconstructed uniquely from any free
   coordinate values by back substitution.
2. Substitute all pivots into each forbidden affine form; visit now uses
   only the free variables. A constant zero forbidden form rejects; a
   constant nonzero forbidden form imposes no condition.
3. Multiply each nonconstant form by its inverse leading coefficient; its
   nonzero predicate is unchanged. Group equal linear heads (L), retaining
   exactly their different constants (c). For each group a solution
   must avoid precisely the head values (-c). When no values remain the
   branch rejects. Otherwise choosing one group and splitting on *every*
   remaining value gives an exact disjoint union. For a chosen value (v),
   add the affine equality (L-v=0) to the branch. Because the leading
   coefficient is 1, all other forms can eliminate that variable and each
   assignment to the remaining variables has a unique lift. The selected
   forms become nonzero constants. Every split decreases the possible
   nonzero-coordinate set; thus the recursion is finite. The first SAT
   branch is enough for a decision; UNSAT requires every branch to fail.
4. The unit laws, all-mask/no-missed-value local lemma and scalar
   substitution law are checked by the Lean core kernel in
   SplitLocal.lean. This does not mechanize the chart-to-equation reduction
   or the JS implementation.

Unlike the primary feasibility brancher's free-coordinate assignment
strategy (values 0/1/2 with delayed nonzero tests), this solver branches
on one required form, follows only its allowed values, and substitutes
it immediately to expose new forced and impossible values. The soundness
argument does not justify trusting an unvalidated matrix extraction.
Exact controls therefore compare every reached sign to the original
emitter and literal count. Simple one-row span certificates are separately
diagnostic only.

## Pilot evidence

Every sign in all 4,047 non-projected charts of the frozen 4,096 sample
agreed. There were 32,340 UNSAT and 36 SAT signs out of 32,376. The maximum
split search had 113 nodes; total 138,257. The decision digest is independent
of runtime. No geometry or census conclusions follow from the timing.

## Contiguous production cross-check

`cold-f3.sh LO HI BASELINE_RECEIPTS F3_RECEIPTS` builds the exact same
independent manifest, runs the separate F3 audit entrypoint, then accepts
only if the manifest and complete status stream both agree byte-for-byte
(by SHA256) with the existing old-protocol receipt. The temporary streams
are not kept. A separate exact audit receipt binds all relevant source
and baseline receipts. Neither protocol uses the other's negative decision
as input. Nonempty charts are still independently counted by the literal
procedure. Check the combined list covers the requested block before
making any block-wide assertion.
