import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpKL
open scoped BigOperators

theorem active_ge_cut {n k c : Nat} {p pLo : ℝ}
    (hLo : pLo ≤ p) (hcut : ((c-1 : Nat) : ℝ) ≤ (n:ℝ)*pLo)
    (active : (n:ℝ)*p < (k:ℝ)) : c ≤ k := by
  by_contra hn
  have hk : k ≤ c-1 := by omega
  have hkr : (k:ℝ) ≤ ((c-1:Nat):ℝ) := by exact_mod_cast hk
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  exact (not_le_of_gt active) (hkr.trans (hcut.trans (mul_le_mul_of_nonneg_left hLo hn0)))

theorem active_ge_scaled_cut {n k c L D : Nat} {p : ℝ}
    (hD : 0 < D) (hLo : (L:ℝ)/(D:ℝ) ≤ p)
    (hcut : (c-1)*D ≤ n*L)
    (active : (n:ℝ)*p < (k:ℝ)) : c ≤ k := by
  apply active_ge_cut hLo _ active
  have hDn : (0:ℝ) < D := by exact_mod_cast hD
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hDn).2
  exact_mod_cast hcut

theorem signed_sum_zero_padding {n c : Nat} {p pLo : ℝ}
    (hLo : pLo ≤ p) (hcut : ((c-1 : Nat) : ℝ) ≤ (n:ℝ)*pLo)
    (term env : Nat → ℝ) (env0 : ∀ k, 0 ≤ env k)
    (envSound : ∀ k ∈ Finset.range (n+1), c ≤ k → (n:ℝ)*p < (k:ℝ) → term k ≤ env k) :
    (∑ k ∈ Finset.range (n+1), if (n:ℝ)*p < (k:ℝ) then term k else 0) ≤
    ∑ k ∈ Finset.range (n+1), if c ≤ k then env k else 0 := by
  apply Finset.sum_le_sum
  intro k hk
  by_cases hactive : (n:ℝ)*p < (k:ℝ)
  · have h := active_ge_cut hLo hcut hactive
    simpa only [hactive,h,ite_true] using envSound k hk h hactive
  · simp only [hactive,ite_false]
    by_cases h : c ≤ k
    · simpa only [h,ite_true] using env0 k
    · simp only [h,ite_false,le_refl]

def modeNum (n k : Nat) : Nat := n.choose k * k^k * (n-k)^(n-k)
def modeDen (n : Nat) : Nat := n^n

noncomputable def fittedMass (n k : Nat) : ℝ :=
    (n.choose k:ℝ)*((k:ℝ)/(n:ℝ))^k*(((n-k:Nat):ℝ)/(n:ℝ))^(n-k)

theorem fittedMass_rat {n k : Nat} (hn : 0 < n) (hk : k ≤ n) :
    fittedMass n k = (modeNum n k:ℝ)/(modeDen n:ℝ) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold fittedMass modeNum modeDen
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    div_pow, div_pow]
  have hadd : (n:ℝ)^k * (n:ℝ)^(n-k) = (n:ℝ)^n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← hadd]
  field_simp [h] <;> ring

theorem fittedMass_endpoint {n : Nat} (hn : 0 < n) : fittedMass n n = 1 := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [fittedMass,h]

#print axioms active_ge_scaled_cut
#print axioms signed_sum_zero_padding
#print axioms fittedMass_rat
#print axioms fittedMass_endpoint
end SharpKL
