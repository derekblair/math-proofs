import MathProofs.CompressedJump.Machine

/-! # Charging all levels of merge sort -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

open List.MergeSort.Internal

theorem sort_cost (p : Plan) (le : α → α → Bool) (xs : List α) {h : Nat}
    (fits : xs.length ≤ 2^h) :
    cost (sortPlan p le xs) ≤ 4 + xs.length * (h * (64+cost p)) := by
  induction h generalizing xs with
  | zero =>
    match xs with
    | [] | [_] => simp [sortPlan]
    | a :: b :: v => simp at fits
  | succ h ih =>
    match xs with
    | [] | [_] => rw [sortPlan]; exact Nat.le_add_right ..
    | a :: b :: v =>
      let lr := splitInTwo ⟨a :: b :: v,rfl⟩
      let u := lr.1.val
      let w := lr.2.val
      have l : u.length = (v.length + 2 + 1)/2 := lr.1.2
      have r : w.length = (v.length + 2)/2 := lr.2.2
      simp only [List.length_cons,Nat.pow_succ] at fits
      have left := ih u (by omega)
      have right := ih w (by omega)
      have merge := merge_cost p le (u.mergeSort le) (w.mergeSort le)
      have sum : u.length + w.length = v.length + 2 := by omega
      rw [(List.mergeSort_perm ..).length_eq,(List.mergeSort_perm ..).length_eq,sum] at merge
      have combine := Nat.add_le_add left right
      rw [Nat.add_add_add_comm,← Nat.add_mul,sum] at combine
      rw [sortPlan]
      change cost (_ ▷ _ ▷ _ ▷ _ ▷ _ ▷ sortPlan p le u ▷ _ ▷ sortPlan p le w ▷ _ ▷
        mergePlan p le (u.mergeSort le) (w.mergeSort le)) ≤ 4 + (v.length+2)*((h+1)*(64+cost p))
      simp only [cost,lengthOf,pass_cost,cons,List.length_cons,List.length_nil]
      rw [Nat.succ_mul h,Nat.mul_add (v.length+2) (h * _),Nat.mul_add (v.length+2) 64]
      rw [Nat.mul_add (v.length+2) 12] at merge
      omega

def logSteps (q : Nat) := q.log2 + 1

theorem log_pos (q : Nat) : 1 ≤ logSteps q := by unfold logSteps;omega

theorem sort_bound (le : α → α → Bool) (p : Plan) (xs : List α) {m h k : Nat}
    (len : xs.length ≤ m) (fits : m ≤ 2^h) (body : cost p ≤ k) :
    (sort le p xs).work ≤ 4 + m * (h * (64+k)) :=
  (sort_cost p le xs (len.trans fits)).trans (Nat.add_le_add_left
    (Nat.mul_le_mul len (Nat.mul_le_mul_left h (Nat.add_le_add_left body 64))) _)

end CompressedJump.Scheduler.Fast.RAM
