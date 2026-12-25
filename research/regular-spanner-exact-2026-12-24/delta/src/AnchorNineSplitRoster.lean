import AnchorNineSplitCoverage
import AnchorNineSplit00
import AnchorNineSplit01
import AnchorNineSplit02
import AnchorNineSplit03
import AnchorNineSplit04
import AnchorNineSplit05
import AnchorNineSplit06
import AnchorNineSplit07
import AnchorNineSplit08
import AnchorNineSplit09
import AnchorNineSplit10
import AnchorNineSplit11
import AnchorNineSplit12
import AnchorNineSplit13
import AnchorNineSplit14
import AnchorNineSplit15
import AnchorNineSplit16
import AnchorNineSplit17
import AnchorNineSplit18
import AnchorNineSplit19
import AnchorNineSplit20
import AnchorNineSplit21
import AnchorNineSplit22
import AnchorNineSplit23
import AnchorNineSplit24
import AnchorNineSplit25
import AnchorNineSplit26
import AnchorNineSplit27
import AnchorNineSplit28
import AnchorNineSplit29
import AnchorNineSplit30
open Finset
namespace ShapeReduction
theorem anchor9SplitAll : ∀ W : anchor9Left.powerset, W.val.card ≤ 4 → anchor9SubBatch W.val := by
  intro W hW
  have hh := anchor9SplitCoverage W hW
  simp only [anchor9Roster,mem_insert,mem_singleton] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact anchor9Split00
  · rw [h]; exact anchor9Split01
  · rw [h]; exact anchor9Split02
  · rw [h]; exact anchor9Split03
  · rw [h]; exact anchor9Split04
  · rw [h]; exact anchor9Split05
  · rw [h]; exact anchor9Split06
  · rw [h]; exact anchor9Split07
  · rw [h]; exact anchor9Split08
  · rw [h]; exact anchor9Split09
  · rw [h]; exact anchor9Split10
  · rw [h]; exact anchor9Split11
  · rw [h]; exact anchor9Split12
  · rw [h]; exact anchor9Split13
  · rw [h]; exact anchor9Split14
  · rw [h]; exact anchor9Split15
  · rw [h]; exact anchor9Split16
  · rw [h]; exact anchor9Split17
  · rw [h]; exact anchor9Split18
  · rw [h]; exact anchor9Split19
  · rw [h]; exact anchor9Split20
  · rw [h]; exact anchor9Split21
  · rw [h]; exact anchor9Split22
  · rw [h]; exact anchor9Split23
  · rw [h]; exact anchor9Split24
  · rw [h]; exact anchor9Split25
  · rw [h]; exact anchor9Split26
  · rw [h]; exact anchor9Split27
  · rw [h]; exact anchor9Split28
  · rw [h]; exact anchor9Split29
  · rw [h]; exact anchor9Split30
#print axioms anchor9SplitAll
end ShapeReduction
