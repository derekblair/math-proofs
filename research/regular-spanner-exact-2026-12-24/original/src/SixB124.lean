import SixR124
import SixC124_0
import SixC124_1
import SixC124_2
import SixC124_3
import SixC124_4
import SixC124_5
import SixC124_6
open Finset
namespace ShapeReduction
theorem sixB124 : sixBatch {(0,1),(0,2),(0,4)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR124] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC124_0
  · rw [h]; exact sixC124_1
  · rw [h]; exact sixC124_2
  · rw [h]; exact sixC124_3
  · rw [h]; exact sixC124_4
  · rw [h]; exact sixC124_5
  · rw [h]; exact sixC124_6
#print axioms sixB124
end ShapeReduction
