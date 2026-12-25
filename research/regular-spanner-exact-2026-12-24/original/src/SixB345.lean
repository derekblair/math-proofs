import SixR345
import SixC345_0
import SixC345_1
import SixC345_2
import SixC345_3
import SixC345_4
import SixC345_5
import SixC345_6
open Finset
namespace ShapeReduction
theorem sixB345 : sixBatch {(0,3),(0,4),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR345] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC345_0
  · rw [h]; exact sixC345_1
  · rw [h]; exact sixC345_2
  · rw [h]; exact sixC345_3
  · rw [h]; exact sixC345_4
  · rw [h]; exact sixC345_5
  · rw [h]; exact sixC345_6
#print axioms sixB345
end ShapeReduction
