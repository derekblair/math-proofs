import MathProofs.CompressedJump.Ranges

/-! # Conservation at intermediate indexed writes -/
namespace CompressedJump.Scheduler.Fast.RAM
open Batch Bulk
variable {α β : Type*}

open Plan Op

open Work
variable [DecidableEq α] {s : Data α} {r : α → Int} {A u w : List α} {k : Nat}
    {c d : Code α} {q : Nat}

def Funded (r : α → Int) (c : Code α) := ∀ a, 0 ≤ spend r (decode c) a

theorem Funded.split (h : Funded r (c ++ d)) : Funded r c ∧ Funded (payAll r c) d := by
  rw [pay_eq]
  unfold Funded at *
  rw [decode_append,spend_append] at h
  exact ⟨fun a => by have := h a;unfold spend at *;omega,h⟩

theorem Funded.next (h : Funded r ((w,k) :: c)) :
    Funded (debitBase k r w) c := by
  unfold Funded at *
  rw [decode_cons,spend_append,spend_copies] at h
  rwa [debitBase_eq]

theorem Funded.partial (h : Funded r ((w,k) :: c)) (safe : Safe s.N s.h r)
    (pre : u <+: w) : Safe s.N s.h (debitBase k r u) := by
  obtain ⟨v,rfl⟩ := pre
  rw [debitBase_eq]
  intro a
  have le := safe a
  have ok := h a
  rw [decode_cons,spend,List.count_append,copies_count,List.count_append,
    Nat.mul_add,Int.natCast_add,Int.natCast_add,Int.natCast_mul,Int.natCast_mul] at ok
  have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (v.count a))
  have := Int.mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg (u.count a))
  unfold shift;omega

theorem Funded.exit (h : Funded r c) (safe : Safe s.N s.h r) :
    Safe s.N s.h (payAll r c) := by
  rw [pay_eq]
  exact fun a => ⟨h a,by have := safe a;unfold spend;omega⟩

/-- Includes every partial traversal of a base, including the second
debit of a repeated leader. The first argument names the index table
*before* the factor. -/
def Writes (s : Data α) (r : α → Int) (c : Code α) :=
  ∀ b w k d, c = b ++ (w,k) :: d →
    ∀ u, u <+: w → Safe s.N s.h (debitBase k (payAll r b) u)

theorem Funded.writes (h : Funded r c) (safe : Safe s.N s.h r) : Writes s r c := by
  rintro b w k d rfl u pre
  exact h.split.2.partial (h.split.1.exit safe) pre

def LoopRange (s : Data α) (q : Nat) (A : List α) :
    Nat → (α → Int) → α → Mode → Prop
  | 0, r, _, _ => Range s q r
  | n+1, r, x, mode =>
    let a := (next s A r x).getD x
    Range s q r ∧ (r a ≠ 1 →
      let m := step s A r x a mode
      m.base.length ≤ 2*q ∧ m.times ≤ s.N+1 ∧
      LoopRange s q A n (m.pay r) (m.exit x) m.mode)

theorem loop_range (size : A.length ≤ q) (pos : 0 < A.length)
    (n : Nat) (x : α) (mode : Mode) (safe : Safe s.N s.h r)
    (funded : Funded r (loop s A n r x mode)) : LoopRange s q A n r x mode := by
  induction n generalizing r x mode with
  | zero => exact state_range safe q
  | succ n ih =>
    rw [LoopRange]
    refine ⟨state_range safe _,fun ne => ?_⟩
    rw [loop] at funded
    dsimp only at funded
    rw [ite_eq_right ne] at funded
    exact ⟨(step_width _ _ _ _ _ _ pos).trans (by omega),
      step_times (state_range safe q) _ _ _,ih _ _ (funded.partial safe (List.prefix_refl _)) funded.next⟩

end CompressedJump.Scheduler.Fast.RAM
