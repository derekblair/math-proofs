import MathProofs.DyadicRank.RemainderTree

/-! A signature is a sorted list of distinct vertex identifiers.
A terminal mark in the dictionary separates proper prefixes. -/
namespace DyadicRank.MomentTwin
open Batch (bits lt_two_pow)
variable {n : ℕ}

def prepend : ℕ → ℕ → List Bool → List Bool
  | 0, _, t => t
  | k+1, x, t => decide (x%2 = 1) :: prepend k (x/2) t

theorem prepend_length (k x : ℕ) (t : List Bool) :
    (prepend k x t).length = k + t.length := by
  induction k generalizing x with
  | zero => simp [prepend]
  | succ k ih =>
    rw [prepend,List.length_cons,ih]
    omega

theorem prepend_cancel {k x y : ℕ} {s t : List Bool} (hx : x < 2^k) (hy : y < 2^k)
    (he : prepend k x s = prepend k y t) : x = y ∧ s = t := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    exact ⟨by omega,he⟩
  | succ k ih =>
    rw [pow_succ] at hx hy
    rw [prepend,prepend] at he
    obtain ⟨hb,ht⟩ := List.cons.inj he
    have hm : x%2 = 1 ↔ y%2 = 1 := by
      constructor
      · intro h
        exact of_decide_eq_true (hb.symm.trans (decide_eq_true h))
      · intro h
        exact of_decide_eq_true (hb.trans (decide_eq_true h))
    obtain ⟨hd,hs⟩ := ih (x := x/2) (y := y/2) (by omega) (by omega) ht
    exact ⟨by omega,hs⟩

def code : List (Fin n) → List Bool
  | [] => []
  | x::xs => prepend (bits n) x.val (code xs)

theorem code_length (xs : List (Fin n)) : (code xs).length = xs.length * bits n := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih =>
    rw [code,prepend_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem code_ne_nil (x : Fin n) (xs : List (Fin n)) : code (x::xs) ≠ [] := by
  have hb : 0 < bits n := by
    have hx := x.isLt
    have h := lt_two_pow n
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at h
    omega
  intro h
  have hl := congrArg List.length h
  rw [code_length,List.length_cons,List.length_nil,Nat.succ_mul] at hl
  omega

theorem code_injective : Function.Injective (code (n := n)) := by
  intro xs ys he
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (code_ne_nil y ys he.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (code_ne_nil x xs he).elim
    | cons y ys =>
      rw [code,code] at he
      obtain ⟨hv,ht⟩ := prepend_cancel (x.isLt.trans (lt_two_pow n)) (y.isLt.trans (lt_two_pow n)) he
      exact congrArg₂ List.cons (Fin.ext hv) (ih ht)

end DyadicRank.MomentTwin
