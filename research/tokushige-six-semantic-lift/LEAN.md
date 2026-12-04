# Lean checks the semantic part of the first-six reduction
 
On ordered columns of six ternary centers, Lean verifies that a solution
on a shorter word extends across any neutral block (equal hue counts in
all six rows). Combining marked blocks preserves every centered bound,
including the exact anchored first histogram. A permutation lemma then
restores the original column order without changing any hue count.
 
The general cap theorem makes two hypotheses explicit: every instance
at or below the cap is solvable, and every larger instance admits a
nonempty neutral block decomposition. It proves the all-length version
by strong induction on length. This instantiates at cap 106 with the
[separate computer-assisted combinatorial reduction](https://github.com/derekblair/math-proofs/blob/3c2e9888966c5a20e2ac09b34b4cf4124455cfde/research/tokushige-six-overlapping-fibers/PROOF.md),
but that fact is not discharged in this Lean source. The bounded
six-row problem itself is also still open.
 
Replay `lean -j 1 SixReductionBridge.lean` with Lean 4.34.1. The final
theorem uses only the standard axioms propext, Classical.choice and
Quot.sound. No native decision or repository-wide CI claim.
