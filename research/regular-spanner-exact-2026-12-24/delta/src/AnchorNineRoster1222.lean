import AnchorNineGenericCoverage
import AnchorNineSplitCoverage
import AnchorNineSplit1222_00
import AnchorNineSplit1222_01
import AnchorNineSplit1222_02
import AnchorNineSplit1222_03
import AnchorNineSplit1222_04
import AnchorNineSplit1222_05
import AnchorNineSplit1222_06
import AnchorNineSplit1222_07
import AnchorNineSplit1222_08
import AnchorNineSplit1222_09
import AnchorNineSplit1222_10
import AnchorNineSplit1222_11
import AnchorNineSplit1222_12
import AnchorNineSplit1222_13
import AnchorNineSplit1222_14
import AnchorNineSplit1222_15
import AnchorNineSplit1222_16
import AnchorNineSplit1222_17
import AnchorNineSplit1222_18
import AnchorNineSplit1222_19
import AnchorNineSplit1222_20
import AnchorNineSplit1222_21
import AnchorNineSplit1222_22
import AnchorNineSplit1222_23
import AnchorNineSplit1222_24
import AnchorNineSplit1222_25
import AnchorNineSplit1222_26
import AnchorNineSplit1222_27
import AnchorNineSplit1222_28
import AnchorNineSplit1222_29
import AnchorNineSplit1222_30
open Finset
namespace ShapeReduction
theorem anchor9SplitAll1222 : ∀ W : anchor9Left.powerset, W.val.card ≤ 4 → anchor9GenericSubBatch 1 2 2 4 W.val := by
  intro W hW
  have hh := anchor9SplitCoverage W hW
  simp only [anchor9Roster,mem_insert,mem_singleton] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact anchor9Split1222_00
  · rw [h]; exact anchor9Split1222_01
  · rw [h]; exact anchor9Split1222_02
  · rw [h]; exact anchor9Split1222_03
  · rw [h]; exact anchor9Split1222_04
  · rw [h]; exact anchor9Split1222_05
  · rw [h]; exact anchor9Split1222_06
  · rw [h]; exact anchor9Split1222_07
  · rw [h]; exact anchor9Split1222_08
  · rw [h]; exact anchor9Split1222_09
  · rw [h]; exact anchor9Split1222_10
  · rw [h]; exact anchor9Split1222_11
  · rw [h]; exact anchor9Split1222_12
  · rw [h]; exact anchor9Split1222_13
  · rw [h]; exact anchor9Split1222_14
  · rw [h]; exact anchor9Split1222_15
  · rw [h]; exact anchor9Split1222_16
  · rw [h]; exact anchor9Split1222_17
  · rw [h]; exact anchor9Split1222_18
  · rw [h]; exact anchor9Split1222_19
  · rw [h]; exact anchor9Split1222_20
  · rw [h]; exact anchor9Split1222_21
  · rw [h]; exact anchor9Split1222_22
  · rw [h]; exact anchor9Split1222_23
  · rw [h]; exact anchor9Split1222_24
  · rw [h]; exact anchor9Split1222_25
  · rw [h]; exact anchor9Split1222_26
  · rw [h]; exact anchor9Split1222_27
  · rw [h]; exact anchor9Split1222_28
  · rw [h]; exact anchor9Split1222_29
  · rw [h]; exact anchor9Split1222_30
#print axioms anchor9SplitAll1222
end ShapeReduction
