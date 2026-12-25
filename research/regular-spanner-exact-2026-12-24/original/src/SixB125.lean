import SixR125
import SixC125_0
import SixC125_1
import SixC125_2
import SixC125_3
import SixC125_4
import SixC125_5
import SixC125_6
open Finset
namespace ShapeReduction
theorem sixB125 : sixBatch {(0,1),(0,2),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR125] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC125_0
  · rw [h]; exact sixC125_1
  · rw [h]; exact sixC125_2
  · rw [h]; exact sixC125_3
  · rw [h]; exact sixC125_4
  · rw [h]; exact sixC125_5
  · rw [h]; exact sixC125_6
#print axioms sixB125
end ShapeReduction
