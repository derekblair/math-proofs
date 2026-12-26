import SixR234
import SixC234_0
import SixC234_1
import SixC234_2
import SixC234_3
import SixC234_4
import SixC234_5
import SixC234_6
open Finset
namespace ShapeReduction
theorem sixB234 : sixBatch {(0,2),(0,3),(0,4)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR234] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC234_0
  · rw [h]; exact sixC234_1
  · rw [h]; exact sixC234_2
  · rw [h]; exact sixC234_3
  · rw [h]; exact sixC234_4
  · rw [h]; exact sixC234_5
  · rw [h]; exact sixC234_6
#print axioms sixB234
end ShapeReduction
