import SixR245
import SixC245_0
import SixC245_1
import SixC245_2
import SixC245_3
import SixC245_4
import SixC245_5
import SixC245_6
open Finset
namespace ShapeReduction
theorem sixB245 : sixBatch {(0,2),(0,4),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR245] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC245_0
  · rw [h]; exact sixC245_1
  · rw [h]; exact sixC245_2
  · rw [h]; exact sixC245_3
  · rw [h]; exact sixC245_4
  · rw [h]; exact sixC245_5
  · rw [h]; exact sixC245_6
#print axioms sixB245
end ShapeReduction
