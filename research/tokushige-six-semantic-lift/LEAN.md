# Lean checks the semantic part of the first-six reduction
 
On ordered columns of six ternary centers, Lean verifies that a solution
on a shorter word extends across any neutral block (equal hue counts in
all six rows). Combining marked blocks preserves every centered bound,
including the exact anchored first histogram. A permutation lemma then
restores the original column order without changing any hue count.
 
The general cap theorem makes two hypotheses explicit: every instance
at or below the cap is solvable, and every larger instance admits a
nonempty neutral block decomposition. It proves the all-length version
by strong induction on length. This now specializes to caps 94, 91, and 88 with the
[separate computer-assisted combinatorial reduction](../tokushige-six-94-cutoff/PROOF.md),
a [further reduction](../tokushige-six-91-cutoff/PROOF.md),
and the [88-column cutoff](../tokushige-six-88-cutoff/PROOF.md),
but those facts are not discharged in this Lean source. The bounded
six-row problem itself is also still open.
 
Replay `lean -j 1 SixReductionBridge.lean` with Lean 4.34.1. The final
theorem uses only the standard axioms propext, Classical.choice and
Quot.sound. No native decision or repository-wide CI claim.
