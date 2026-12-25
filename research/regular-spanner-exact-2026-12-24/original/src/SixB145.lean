import SixR145
import SixC145_0
import SixC145_1
import SixC145_2
import SixC145_3
import SixC145_4
import SixC145_5
import SixC145_6
open Finset
namespace ShapeReduction
theorem sixB145 : sixBatch {(0,1),(0,4),(0,5)} := by
  apply sixBatch_of_filtered
  intro V hV
  rw [sixR145] at hV
  simp only [mem_insert,mem_singleton] at hV
  rcases hV with h|h|h|h|h|h|h
  · rw [h]; exact sixC145_0
  · rw [h]; exact sixC145_1
  · rw [h]; exact sixC145_2
  · rw [h]; exact sixC145_3
  · rw [h]; exact sixC145_4
  · rw [h]; exact sixC145_5
  · rw [h]; exact sixC145_6
#print axioms sixB145
end ShapeReduction
