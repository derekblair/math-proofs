import SixR123
import SixC123_0
import SixC123_1
import SixC123_2
import SixC123_3
import SixC123_4
import SixC123_5
import SixC123_6
open Finset
namespace ShapeReduction
theorem sixB123 : sixBatch {(0,1),(0,2),(0,3)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR123] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC123_0
  · rw [h]; exact sixC123_1
  · rw [h]; exact sixC123_2
  · rw [h]; exact sixC123_3
  · rw [h]; exact sixC123_4
  · rw [h]; exact sixC123_5
  · rw [h]; exact sixC123_6
#print axioms sixB123
end ShapeReduction
