import SixR134
import SixC134_0
import SixC134_1
import SixC134_2
import SixC134_3
import SixC134_4
import SixC134_5
import SixC134_6
open Finset
namespace ShapeReduction
theorem sixB134 : sixBatch {(0,1),(0,3),(0,4)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR134] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC134_0
  · rw [h]; exact sixC134_1
  · rw [h]; exact sixC134_2
  · rw [h]; exact sixC134_3
  · rw [h]; exact sixC134_4
  · rw [h]; exact sixC134_5
  · rw [h]; exact sixC134_6
#print axioms sixB134
end ShapeReduction
