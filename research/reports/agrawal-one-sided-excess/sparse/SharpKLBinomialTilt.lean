import SharpKLBinScore
import SharpKLFiniteSupport
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpKL
open Real

private theorem count_log_ratio (k : Nat) {n p : ℝ} (hn : 0 < n) (hp : 0 < p) :
    (k:ℝ)*log ((k:ℝ)/(n*p)) = (k:ℝ)*log ((k:ℝ)/n) - (k:ℝ)*log p := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkp : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hq : (0:ℝ) < (k:ℝ)/n := div_pos hkp hn
    have h : (k:ℝ)/(n*p) = ((k:ℝ)/n)/p := by field_simp [hp.ne',hn.ne']
    rw [h,log_div hq.ne' hp.ne']
    ring

theorem binScore_likelihood {n k : Nat} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    binScore n k p =
      (k:ℝ)*log ((k:ℝ)/((n:ℝ)*p)) +
      ((n-k:Nat):ℝ)*log (((n-k:Nat):ℝ)/((n:ℝ)*(1-p))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [count_log_ratio k hn' hp, count_log_ratio (n-k) hn' (sub_pos.mpr hp1)]
  unfold binScore scoreFun
  ring

noncomputable def actualMass (n k : Nat) (p : ℝ) : ℝ :=
  (n.choose k:ℝ)*p^k*(1-p)^(n-k)

private theorem exp_count_log (k : Nat) (r : ℝ) (h : k=0 ∨ 0<r) :
    exp ((k:ℝ)*log r) = r^k := by
  rcases h with rfl | h
  · simp
  · rw [Real.exp_nat_mul, Real.exp_log h]

theorem fitted_tilt {n k : Nat} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    actualMass n k p * exp (binScore n k p) = fittedMass n k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq : 0 < 1-p := sub_pos.mpr hp1
  have hnz : (n:ℝ) ≠ 0 := hn'.ne'
  have h0 : k=0 ∨ 0<(k:ℝ)/((n:ℝ)*p) := by
    by_cases h : k=0
    · exact Or.inl h
    · exact Or.inr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (mul_pos hn' hp))
  have h1 : n-k=0 ∨ 0<((n-k:Nat):ℝ)/((n:ℝ)*(1-p)) := by
    by_cases h : n-k=0
    · exact Or.inl h
    · exact Or.inr (div_pos (by exact_mod_cast Nat.pos_of_ne_zero h) (mul_pos hn' hq))
  rw [binScore_likelihood hn hp hp1,exp_add,exp_count_log _ _ h0,exp_count_log _ _ h1]
  have hs (r t : ℝ) : r/((n:ℝ)*t) = (r/(n:ℝ))/t := by rw [div_div]
  rw [hs _ p,hs _ (1-p)]
  unfold actualMass fittedMass
  simp only [div_pow]
  field_simp [hp.ne',hq.ne'] <;> ring

theorem fitted_tilt_term {n k : Nat} (hn : 0 < n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (a : ℝ) :
    actualMass n k p * binScore n k p * exp ((1-a)*binScore n k p) =
      fittedMass n k * binScore n k p * exp (-a*binScore n k p) := by
  rw [show (1-a)*binScore n k p=binScore n k p + -a*binScore n k p by ring,exp_add]
  calc
    _ = (actualMass n k p * exp (binScore n k p)) *
      (binScore n k p * exp (-a*binScore n k p)) := by ring
    _ = _ := by rw [fitted_tilt hn hp hp1]; ring

#print axioms binScore_likelihood
#print axioms fitted_tilt
#print axioms fitted_tilt_term
end SharpKL
