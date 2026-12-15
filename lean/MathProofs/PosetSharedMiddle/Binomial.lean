import MathProofs.PosetSharedMiddle.Statement
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Binomial inequalities used by PR #318

* `f_mul_le_F`: if `s + t ≤ D` then `f_D(s) f_D(t) ≤ F(D)`. The ratio
  `f_D(k+1)/f_D(k) = (D+k+1)/(k+1)` decreases in `k`, so moving the two arguments together
  increases the product (`f_exchange`), and `F` is the balanced value at total `D`.
* `choose_sq_le_H`: `C(s+t, s)² ≤ H(s) H(t)` (Vandermonde and Cauchy–Schwarz), and
  `H_mul_le`: `H(s) H(t) ≤ H(s+t)`.
* Facts about `F`: `F 4 = 225`, `F` is monotone, `D + 1 ≤ F D`, `F D ≤ 8^D`, and
  `F D < (D+1)^{3(D+1)}`, the denominator of ACPP v2, Theorem 1.3, divided by 12.
-/

namespace PosetSharedMiddle

open Finset

/-! ### The function `f_D(s) = C(D+s, s)` -/

theorem f_succ_mul (D k : ℕ) : f D (k + 1) * (k + 1) = f D k * (D + k + 1) := by
  unfold f
  rw [show D + (k + 1) = D + k + 1 by omega, ← Nat.add_one_mul_choose_eq, Nat.mul_comm]

theorem f_pos (D k : ℕ) : 0 < f D k :=
  Nat.choose_pos (Nat.le_add_left k D)

theorem f_le_succ (D k : ℕ) : f D k ≤ f D (k + 1) := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
  rw [f_succ_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem f_monotone (D : ℕ) : Monotone (f D) :=
  monotone_nat_of_le_succ (f_le_succ D)

theorem f_one (D : ℕ) : f D 1 = D + 1 := by
  simp [f]

/-- Exchange step: moving two arguments of `f_D` towards each other increases the
product. -/
theorem f_exchange (D : ℕ) {i l : ℕ} (hil : i ≤ l) :
    f D i * f D (l + 1) ≤ f D (i + 1) * f D l := by
  have hpos : 0 < (i + 1) * (l + 1) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have h1 := f_succ_mul D i
  have h2 := f_succ_mul D l
  have key : (i + 1) * (D + l + 1) ≤ (D + i + 1) * (l + 1) := by nlinarith
  calc f D i * f D (l + 1) * ((i + 1) * (l + 1))
      = f D i * (i + 1) * (f D (l + 1) * (l + 1)) := by ring
    _ = (f D i * f D l) * ((i + 1) * (D + l + 1)) := by rw [h2]; ring
    _ ≤ (f D i * f D l) * ((D + i + 1) * (l + 1)) := Nat.mul_le_mul_left _ key
    _ = f D (i + 1) * (i + 1) * (f D l * (l + 1)) := by rw [h1]; ring
    _ = f D (i + 1) * f D l * ((i + 1) * (l + 1)) := by ring

/-- The balanced product at total `m`. -/
def G (D m : ℕ) : ℕ :=
  f D (m / 2) * f D (m - m / 2)

theorem F_eq_G (D : ℕ) : F D = G D D :=
  rfl

/-- For a fixed total, the product `f_D(s) f_D(t)` is largest when `s, t` are balanced. -/
theorem f_mul_le_G (D : ℕ) : ∀ s t : ℕ, s ≤ t → f D s * f D t ≤ G D (s + t) := by
  intro s t hst
  by_cases hgap : t ≤ s + 1
  · unfold G
    rw [show s + t - (s + t) / 2 = t by omega, show (s + t) / 2 = s by omega]
  · obtain ⟨l, rfl⟩ : ∃ l, t = l + 1 := ⟨t - 1, by omega⟩
    have hex := f_exchange D (i := s) (l := l) (by omega)
    have ih := f_mul_le_G D (s + 1) l (by omega)
    rw [show s + 1 + l = s + (l + 1) by omega] at ih
    exact hex.trans ih
termination_by s t => t - s

theorem G_le_succ (D m : ℕ) : G D m ≤ G D (m + 1) := by
  unfold G
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · rw [show m + 1 - (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1) / 2 = m / 2 by omega,
      show m - m / 2 = m / 2 by omega]
    exact Nat.mul_le_mul_left _ (f_le_succ D _)
  · rw [show m + 1 - (m + 1) / 2 = m / 2 + 1 by omega, show (m + 1) / 2 = m / 2 + 1 by omega,
      show m - m / 2 = m / 2 + 1 by omega]
    exact Nat.mul_le_mul_right _ (f_le_succ D _)

theorem G_monotone (D : ℕ) : Monotone (G D) :=
  monotone_nat_of_le_succ (G_le_succ D)

/-- The shared middle-anchor exchange: if `s + t ≤ D` then `f_D(s) f_D(t) ≤ F(D)`. -/
theorem f_mul_le_F {D s t : ℕ} (h : s + t ≤ D) : f D s * f D t ≤ F D := by
  rw [F_eq_G]
  rcases le_total s t with hst | hts
  · exact (f_mul_le_G D s t hst).trans (G_monotone D h)
  · rw [Nat.mul_comm]
    exact (f_mul_le_G D t s hts).trans (G_monotone D (by omega))

/-! ### Facts about `F` -/

theorem F_four : F 4 = 225 := by
  decide

theorem f_le_f_succ_param (D s : ℕ) : f D s ≤ f (D + 1) s :=
  Nat.choose_le_choose s (by omega)

theorem F_le_succ (D : ℕ) : F D ≤ F (D + 1) := by
  have h1 : F D ≤ G (D + 1) D :=
    Nat.mul_le_mul (f_le_f_succ_param D _) (f_le_f_succ_param D _)
  exact h1.trans (G_le_succ (D + 1) D)

theorem F_monotone : Monotone F :=
  monotone_nat_of_le_succ F_le_succ

theorem F_ge_225 {D : ℕ} (hD : 4 ≤ D) : 225 ≤ F D :=
  F_four ▸ F_monotone hD

theorem F_pos (D : ℕ) : 0 < F D :=
  Nat.mul_pos (f_pos _ _) (f_pos _ _)

theorem succ_le_F {D : ℕ} (hD : 1 ≤ D) : D + 1 ≤ F D := by
  unfold F
  calc D + 1 = 1 * f D 1 := by rw [f_one, one_mul]
    _ ≤ f D (D / 2) * f D (D - D / 2) :=
      Nat.mul_le_mul (f_pos _ _) (f_monotone D (by omega))

/-- `F` is singly exponential: `F(D) ≤ 8^D`. -/
theorem F_le_eight_pow (D : ℕ) : F D ≤ 8 ^ D := by
  unfold F f
  calc (D + D / 2).choose (D / 2) * (D + (D - D / 2)).choose (D - D / 2)
      ≤ 2 ^ (D + D / 2) * 2 ^ (D + (D - D / 2)) :=
        Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
    _ = 8 ^ D := by
      rw [← pow_add, show D + D / 2 + (D + (D - D / 2)) = 3 * D by omega, pow_mul]
      norm_num

/-- The new denominator is below the one printed in ACPP v2, Theorem 1.3:
`F(D) < (D+1)^{3(D+1)}` for `D ≥ 1`. -/
theorem F_lt_acpp {D : ℕ} (hD : 1 ≤ D) : F D < (D + 1) ^ (3 * (D + 1)) := by
  have h8 : 8 ≤ (D + 1) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (D + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc F D ≤ 8 ^ D := F_le_eight_pow D
    _ ≤ ((D + 1) ^ 3) ^ D := Nat.pow_le_pow_left h8 D
    _ < ((D + 1) ^ 3) ^ D * (D + 1) ^ 3 :=
        lt_mul_of_one_lt_right (by positivity) (by omega)
    _ = (D + 1) ^ (3 * (D + 1)) := by rw [show 3 * (D + 1) = 3 * D + 3 by ring, pow_add, pow_mul]

/-! ### Central binomial coefficients -/

theorem H_pos (d : ℕ) : 0 < H d :=
  Nat.choose_pos (by omega)

theorem sum_range_choose_sq_le_H (t n : ℕ) : ∑ k ∈ range n, (t.choose k) ^ 2 ≤ H t := by
  calc ∑ k ∈ range n, (t.choose k) ^ 2
      ≤ ∑ k ∈ range (n + t + 1), (t.choose k) ^ 2 :=
        sum_le_sum_of_subset (range_subset_range.mpr (by omega))
    _ = ∑ k ∈ range (t + 1), (t.choose k) ^ 2 := by
        symm
        apply sum_subset (range_subset_range.mpr (by omega))
        intro k _ hk
        rw [mem_range, not_lt] at hk
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_pow two_ne_zero]
    _ = H t := Nat.sum_range_choose_sq t

/-- `C(s+t, s)² ≤ H(s) H(t)`: Vandermonde writes `C(s+t, s) = ∑_j C(s,j) C(t, s-j)`, and
Cauchy–Schwarz bounds the square of this sum. -/
theorem choose_sq_le_H (s t : ℕ) : ((s + t).choose s) ^ 2 ≤ H s * H t := by
  rw [Nat.add_choose_eq]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact (Nat.sum_range_choose_sq s).le
  · rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact sum_range_choose_sq_le_H t (s + 1)

/-- `H(s) H(t) ≤ H(s+t)`: one term of Vandermonde's identity for `C(2s+2t, s+t)`. -/
theorem H_mul_le (s t : ℕ) : H s * H t ≤ H (s + t) := by
  unfold H
  rw [show 2 * (s + t) = 2 * s + 2 * t by ring, Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => (2 * s).choose ij.1 * (2 * t).choose ij.2)
    (fun _ _ => Nat.zero_le _)
    (show ((s, t) : ℕ × ℕ) ∈ antidiagonal (s + t) from mem_antidiagonal.mpr rfl)

theorem H_monotone : Monotone H := by
  intro d d' h
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  calc H d = H d * 1 := (mul_one _).symm
    _ ≤ H d * H e := Nat.mul_le_mul_left _ (H_pos e)
    _ ≤ H (d + e) := H_mul_le d e

end PosetSharedMiddle
