import Mathlib.Data.Nat.Find
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

namespace TwoLagWindows

theorem nonempty_power_bound (a : Nat) : ∃ n : Nat, a ≤ 2^n := by
  refine ⟨a, ?_⟩
  suffices h : ∀ k : Nat, k+1 ≤ 2^k by exact Nat.le_trans (Nat.le_succ a) (h a)
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem power_in_doubled_interval (a b : Nat) (ha : 0 < a) (hb : 2*a ≤ b) :
    ∃ k : Nat, a ≤ 2^k ∧ 2^k ≤ b := by
  let ex := nonempty_power_bound a
  have h := Nat.find_spec ex
  refine ⟨Nat.find ex, h, ?_⟩
  cases hk : Nat.find ex with
  | zero =>
    simp
    omega
  | succ k =>
    have hlt : 2^k < a := by
      by_contra hnk
      have hj : a ≤ 2^k := by omega
      have hm := Nat.find_min' ex hj
      omega
    rw [pow_succ]
    omega

/-- The detour windows from two and three multiples of the progression
step meet or overlap, and their union contains a power of two. -/
theorem four_ap_dyadic_window (d : Nat) (hd : 0 < d) :
    ∃ k : Nat,
      (8*d+3 ≤ 2^k ∧ 2^k ≤ 12*d+4) ∨
      (12*d+3 ≤ 2^k ∧ 2^k ≤ 18*d+4) := by
  obtain ⟨k,hlo,hhi⟩ := power_in_doubled_interval (8*d+3) (18*d+4) (by omega) (by omega)
  use k
  by_cases hx : 2^k ≤ 12*d+4
  · exact Or.inl ⟨hlo,hx⟩
  · exact Or.inr ⟨by omega,hhi⟩

/-- Widely separated queried blocks make the dyadic choice explicit,
so the four-term progression theorem is not needed. -/
theorem geometric_query_window (A B d u v : Nat) (ha : 0 < A)
    (hab : 4*A ≤ B) (hu : u ≤ 1) (hv : v ≤ 1)
    (hd : d+15*A+u = 15*B+v) :
    4*d+3 ≤ 64*B ∧ 64*B ≤ 6*d+4 := by omega

theorem explicit_dyadic (j : Nat) : 64*4^j = 2^(6+2*j) := by
  calc
    64*4^j = 2^6*(2^2)^j := by norm_num
    _ = 2^(6+2*j) := by rw [← pow_mul, ← pow_add]

#print axioms four_ap_dyadic_window
#print axioms geometric_query_window
#print axioms explicit_dyadic
end TwoLagWindows
