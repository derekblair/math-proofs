import Mathlib

namespace SheehanOddGuardModule

/-- The red local constraints of the odd double-weave module. -/
def localRed : List (Nat × Nat) :=
  [(0, 1), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8)]

/-- The two blue neighbors at each peak of the local C9. -/
def localBlue : Nat → List Nat
  | 0 => [2, 6]
  | 1 => [8, 4]
  | 2 => [4, 0]
  | 3 => [6, 7]
  | 4 => [1, 2]
  | 5 => [7, 8]
  | 6 => [0, 3]
  | 7 => [3, 5]
  | 8 => [5, 1]
  | _ => []

/-- Every selected red endpoint requires the other endpoint to be unselected
and blue-dominated by a selected vertex. -/
def admissible (mask : Nat) : Bool :=
  localRed.all fun (i, j) =>
    (!(mask.testBit i) || (!(mask.testBit j) &&
      (localBlue j).any (fun k => mask.testBit k))) &&
    (!(mask.testBit j) || (!(mask.testBit i) &&
      (localBlue i).any (fun k => mask.testBit k)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Kernel-computed exhaustion of all nine-bit masks. -/
theorem module_certificate :
    (List.range 512).all (fun mask => mask == 0 || !(admissible mask)) = true := by
  decide

/-- The empty set is the only admissible choice in the local nine-tip module. -/
theorem no_nonempty_local_guard (mask : Nat) (hbound : mask < 512)
    (hnonempty : mask ≠ 0) : admissible mask = false := by
  have ht := (List.all_eq_true.mp module_certificate) mask (List.mem_range.mpr hbound)
  cases hh : admissible mask
  · rfl
  · simp [hh, hnonempty] at ht

#print axioms module_certificate
#print axioms no_nonempty_local_guard

end SheehanOddGuardModule
