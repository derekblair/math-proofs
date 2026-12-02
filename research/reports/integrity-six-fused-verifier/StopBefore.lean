import Mathlib

namespace StopBefore

def stop {α : Type*} [DecidableEq α] (a b : α) : List α → Bool
  | [] => false
  | x::xs => if x=a then true else if x=b then false else stop a b xs

/-- Scanning can stop irrevocably as soon as one marked label is
chosen. This justifies sharing the exact unrestricted suffix
count after the first marked label is selected. -/
theorem stop_eq_true_iff {α : Type*} [DecidableEq α] (a b : α) (hab : a≠b)
    (L : List α) : stop a b L = true ↔ L.idxOf a < L.idxOf b := by
  induction L with
  | nil => simp [stop]
  | cons x xs ih =>
    by_cases ha : x=a
    · rw [List.idxOf_cons_eq xs ha, List.idxOf_cons_ne xs (by simpa [ha] using hab)]
      simp [stop,ha]
    · by_cases hb : x=b
      · rw [List.idxOf_cons_ne xs ha, List.idxOf_cons_eq xs hb]
        simp [stop,hb, Ne.symm hab]
      · rw [List.idxOf_cons_ne xs ha, List.idxOf_cons_ne xs hb, Nat.succ_lt_succ_iff]
        simpa [stop,ha,hb] using ih

#print axioms stop_eq_true_iff
end StopBefore
