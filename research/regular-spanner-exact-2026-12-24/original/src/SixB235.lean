import SixR235
import SixC235_0
import SixC235_1
import SixC235_2
import SixC235_3
import SixC235_4
import SixC235_5
import SixC235_6
open Finset
namespace ShapeReduction
theorem sixB235 : sixBatch {(0,2),(0,3),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR235] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC235_0
  · rw [h]; exact sixC235_1
  · rw [h]; exact sixC235_2
  · rw [h]; exact sixC235_3
  · rw [h]; exact sixC235_4
  · rw [h]; exact sixC235_5
  · rw [h]; exact sixC235_6
#print axioms sixB235
end ShapeReduction
