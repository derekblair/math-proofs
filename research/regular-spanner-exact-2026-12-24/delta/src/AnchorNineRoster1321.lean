import AnchorNineGenericCoverage
import AnchorNineSplitCoverage
import AnchorNineSplit1321_00
import AnchorNineSplit1321_01
import AnchorNineSplit1321_02
import AnchorNineSplit1321_03
import AnchorNineSplit1321_04
import AnchorNineSplit1321_05
import AnchorNineSplit1321_06
import AnchorNineSplit1321_07
import AnchorNineSplit1321_08
import AnchorNineSplit1321_09
import AnchorNineSplit1321_10
import AnchorNineSplit1321_11
import AnchorNineSplit1321_12
import AnchorNineSplit1321_13
import AnchorNineSplit1321_14
import AnchorNineSplit1321_15
import AnchorNineSplit1321_16
import AnchorNineSplit1321_17
import AnchorNineSplit1321_18
import AnchorNineSplit1321_19
import AnchorNineSplit1321_20
import AnchorNineSplit1321_21
import AnchorNineSplit1321_22
import AnchorNineSplit1321_23
import AnchorNineSplit1321_24
import AnchorNineSplit1321_25
import AnchorNineSplit1321_26
import AnchorNineSplit1321_27
import AnchorNineSplit1321_28
import AnchorNineSplit1321_29
import AnchorNineSplit1321_30
import AnchorNineSplit1321_31
open Finset
namespace ShapeReduction
theorem anchor9SplitAll1321 : ∀ W : anchor9Left.powerset, W.val.card ≤ 5 → anchor9GenericSubBatch 1 3 2 5 W.val := by
  intro W hW
  have hh := anchor9SplitCoverage5 W hW
  simp only [anchor9Roster5,mem_insert,mem_singleton] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]; exact anchor9Split1321_00
  · rw [h]; exact anchor9Split1321_01
  · rw [h]; exact anchor9Split1321_02
  · rw [h]; exact anchor9Split1321_03
  · rw [h]; exact anchor9Split1321_04
  · rw [h]; exact anchor9Split1321_05
  · rw [h]; exact anchor9Split1321_06
  · rw [h]; exact anchor9Split1321_07
  · rw [h]; exact anchor9Split1321_08
  · rw [h]; exact anchor9Split1321_09
  · rw [h]; exact anchor9Split1321_10
  · rw [h]; exact anchor9Split1321_11
  · rw [h]; exact anchor9Split1321_12
  · rw [h]; exact anchor9Split1321_13
  · rw [h]; exact anchor9Split1321_14
  · rw [h]; exact anchor9Split1321_15
  · rw [h]; exact anchor9Split1321_16
  · rw [h]; exact anchor9Split1321_17
  · rw [h]; exact anchor9Split1321_18
  · rw [h]; exact anchor9Split1321_19
  · rw [h]; exact anchor9Split1321_20
  · rw [h]; exact anchor9Split1321_21
  · rw [h]; exact anchor9Split1321_22
  · rw [h]; exact anchor9Split1321_23
  · rw [h]; exact anchor9Split1321_24
  · rw [h]; exact anchor9Split1321_25
  · rw [h]; exact anchor9Split1321_26
  · rw [h]; exact anchor9Split1321_27
  · rw [h]; exact anchor9Split1321_28
  · rw [h]; exact anchor9Split1321_29
  · rw [h]; exact anchor9Split1321_30
  · rw [h]; exact anchor9Split1321_31
#print axioms anchor9SplitAll1321
end ShapeReduction
