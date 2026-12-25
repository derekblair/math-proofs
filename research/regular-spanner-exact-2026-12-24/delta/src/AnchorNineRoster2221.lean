import AnchorNineGenericCoverage
import AnchorNineSplitCoverage
import AnchorNineSplit2221_00
import AnchorNineSplit2221_01
import AnchorNineSplit2221_02
import AnchorNineSplit2221_03
import AnchorNineSplit2221_04
import AnchorNineSplit2221_05
import AnchorNineSplit2221_06
import AnchorNineSplit2221_07
import AnchorNineSplit2221_08
import AnchorNineSplit2221_09
import AnchorNineSplit2221_10
import AnchorNineSplit2221_11
import AnchorNineSplit2221_12
import AnchorNineSplit2221_13
import AnchorNineSplit2221_14
import AnchorNineSplit2221_15
import AnchorNineSplit2221_16
import AnchorNineSplit2221_17
import AnchorNineSplit2221_18
import AnchorNineSplit2221_19
import AnchorNineSplit2221_20
import AnchorNineSplit2221_21
import AnchorNineSplit2221_22
import AnchorNineSplit2221_23
import AnchorNineSplit2221_24
import AnchorNineSplit2221_25
import AnchorNineSplit2221_26
import AnchorNineSplit2221_27
import AnchorNineSplit2221_28
import AnchorNineSplit2221_29
import AnchorNineSplit2221_30
import AnchorNineSplit2221_31
open Finset
namespace ShapeReduction
theorem anchor9SplitAll2221 : ∀ W : anchor9Left.powerset, W.val.card ≤ 5 → anchor9GenericSubBatch 2 2 2 5 W.val := by
  intro W hW
  have hh := anchor9SplitCoverage5 W hW
  simp only [anchor9Roster5,mem_insert,mem_singleton] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact anchor9Split2221_00
  · rw [h]; exact anchor9Split2221_01
  · rw [h]; exact anchor9Split2221_02
  · rw [h]; exact anchor9Split2221_03
  · rw [h]; exact anchor9Split2221_04
  · rw [h]; exact anchor9Split2221_05
  · rw [h]; exact anchor9Split2221_06
  · rw [h]; exact anchor9Split2221_07
  · rw [h]; exact anchor9Split2221_08
  · rw [h]; exact anchor9Split2221_09
  · rw [h]; exact anchor9Split2221_10
  · rw [h]; exact anchor9Split2221_11
  · rw [h]; exact anchor9Split2221_12
  · rw [h]; exact anchor9Split2221_13
  · rw [h]; exact anchor9Split2221_14
  · rw [h]; exact anchor9Split2221_15
  · rw [h]; exact anchor9Split2221_16
  · rw [h]; exact anchor9Split2221_17
  · rw [h]; exact anchor9Split2221_18
  · rw [h]; exact anchor9Split2221_19
  · rw [h]; exact anchor9Split2221_20
  · rw [h]; exact anchor9Split2221_21
  · rw [h]; exact anchor9Split2221_22
  · rw [h]; exact anchor9Split2221_23
  · rw [h]; exact anchor9Split2221_24
  · rw [h]; exact anchor9Split2221_25
  · rw [h]; exact anchor9Split2221_26
  · rw [h]; exact anchor9Split2221_27
  · rw [h]; exact anchor9Split2221_28
  · rw [h]; exact anchor9Split2221_29
  · rw [h]; exact anchor9Split2221_30
  · rw [h]; exact anchor9Split2221_31
#print axioms anchor9SplitAll2221
end ShapeReduction
