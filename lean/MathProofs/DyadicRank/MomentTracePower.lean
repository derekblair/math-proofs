import MathProofs.DyadicRank.MomentTraceCuts

/-! Pascal's recurrence removes the binomial sum from the coefficient.
No lower bound on rank is required. -/
namespace DyadicRank.MomentTrace
open Finset

theorem bound_next (r v : ℕ) : bound r (v+1) = bound r v + r.choose (v+1) := by
  unfold bound
  exact sum_range_succ _ _

theorem bound_step (r v : ℕ) : bound (r+1) (v+1) = bound r (v+1) + bound r v := by
  induction v with
  | zero =>
    rw [bound_next,bound_next r 0,Nat.choose_one_right,Nat.choose_one_right]
    have h0 (n : ℕ) : bound n 0 = 1 := by simp [bound]
    rw [h0,h0]
    omega
  | succ v ih =>
    rw [bound_next,ih,bound_next r (v+1),Nat.choose_succ_succ,bound_next r v]
    ring

theorem bound_le (r v : ℕ) : bound r v ≤ (r+1)^v := by
  induction r generalizing v with
  | zero =>
    induction v with
    | zero => simp [bound]
    | succ v ih =>
      rw [bound_next,show (0:ℕ).choose (v+1) = 0 by rfl,Nat.add_zero,pow_succ,Nat.mul_one]
      exact ih
  | succ r ih =>
    cases v with
    | zero => simp [bound]
    | succ v =>
      rw [bound_step]
      calc
        _ ≤ (r+1)^(v+1) + (r+1)^v := Nat.add_le_add (ih _) (ih _)
        _ = (r+1)^v * (r+1+1) := by rw [pow_succ]; ring
        _ ≤ (r+1+1)^v * (r+1+1) := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.le_succ _) _)
        _ = _ := (pow_succ _ _).symm

variable {V : Type} [DecidableEq V] {d q Q : ℕ} {N : V → List V} {vs : List V}

theorem width_mono (h : Width N q d vs) (hq : q ≤ Q) : Width N Q d vs := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    rw [Width,onCuts] at h ⊢
    obtain ⟨hx,hy,hl,hr⟩ := h
    exact ⟨hx.trans hq,hy.trans hq,ih hl,ih hr⟩

end DyadicRank.MomentTrace
