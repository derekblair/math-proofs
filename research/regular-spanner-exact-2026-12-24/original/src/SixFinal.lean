import SixBatchRoster
import SixB123
import SixB124
import SixB125
import SixB134
import SixB135
import SixB145
import SixB234
import SixB235
import SixB245
import SixB345
open Finset
namespace ShapeReduction
theorem six_no_admissible : ∀ Q∈allReg6,∀ A∈Q.powersetCard 6,¬covers6 A Q := by
  apply six_assemble_batches
  intro W hW
  rw [six_batch_roster] at hW
  simp only [mem_insert,mem_singleton] at hW
  rcases hW with h|h|h|h|h|h|h|h|h|h
  · rw [h]; exact sixB123
  · rw [h]; exact sixB124
  · rw [h]; exact sixB125
  · rw [h]; exact sixB134
  · rw [h]; exact sixB135
  · rw [h]; exact sixB145
  · rw [h]; exact sixB234
  · rw [h]; exact sixB235
  · rw [h]; exact sixB245
  · rw [h]; exact sixB345
theorem cubic_nonzero_exact {n:ℕ} (hn:4≤n) (hr:n%4=2) :
    GoodSeed 3 n (n-n/4+2) ∧ ∀ e,GoodSeed 3 n e→n-n/4+2≤e :=
  cubic_nonzero_exact_of_enum six_no_admissible hn hr
#print axioms cubic_nonzero_exact
#print axioms six_no_admissible
end ShapeReduction
