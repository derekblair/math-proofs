import SixR135
import SixC135_0
import SixC135_1
import SixC135_2
import SixC135_3
import SixC135_4
import SixC135_5
import SixC135_6
open Finset
namespace ShapeReduction
theorem sixB135 : sixBatch {(0,1),(0,3),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR135] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC135_0
  · rw [h]; exact sixC135_1
  · rw [h]; exact sixC135_2
  · rw [h]; exact sixC135_3
  · rw [h]; exact sixC135_4
  · rw [h]; exact sixC135_5
  · rw [h]; exact sixC135_6
#print axioms sixB135
end ShapeReduction
