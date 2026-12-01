import SharpKLFiniteSupport
import SharpKLBoxCover
import SharpKLExpGrid
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpKL
open SharpKL.Cover Real

def fittedUpper18 (n k : Nat) : Nat :=
  ceilDiv (modeNum n k*capScale18) (modeDen n)

theorem fittedUpper18_sound {n k : Nat} (hn : 0 < n) (hk : k≤n) :
    fittedMass n k ≤ (fittedUpper18 n k:ℝ)/(capScale18:ℝ) := by
  rw [fittedMass_rat hn hk]
  have hnD : 0 < modeDen n := by unfold modeDen; positivity
  have hInt := le_ceilDiv_mul (modeNum n k*capScale18) (modeDen n) hnD
  have hReal : (modeNum n k:ℝ)*(capScale18:ℝ) ≤
      (fittedUpper18 n k:ℝ)*(modeDen n:ℝ) := by
    unfold fittedUpper18
    exact_mod_cast hInt
  have hD : (0:ℝ) < modeDen n := by exact_mod_cast hnD
  have hS : (0:ℝ) < capScale18 := by norm_num [capScale18]
  exact (div_le_div_iff₀ hD hS).2 hReal

def tiltScale17 : Nat := 2^17

def rootRad (U : Nat) : Nat := (4*capScale18^2*U)/tiltScale17
def rootUpper18 (U : Nat) : Nat := Nat.sqrt (rootRad U)+1

theorem rootUpper18_sound {a : ℝ} {U : Nat} (ha : 0 ≤ a)
    (h : a ≤ (U:ℝ)/(tiltScale17:ℝ)) :
    2*sqrt a ≤ (rootUpper18 U:ℝ)/(capScale18:ℝ) := by
  have hNat : (4*capScale18^2*U) < (rootUpper18 U)^2*tiltScale17 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < tiltScale17)).1
    exact Nat.lt_succ_sqrt' (rootRad U)
  have hR : 4*(capScale18:ℝ)^2*(U:ℝ) <
      (rootUpper18 U:ℝ)^2*(tiltScale17:ℝ) := by exact_mod_cast hNat
  have hA : a*(tiltScale17:ℝ) ≤ U := (le_div_iff₀ (by norm_num [tiltScale17])).1 h
  have hAS := mul_le_mul_of_nonneg_left hA (show 0≤(4:ℝ)*(capScale18:ℝ)^2 by positivity)
  have hSq : (2*sqrt a*(capScale18:ℝ))^2 ≤ (rootUpper18 U:ℝ)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha]
    norm_num [tiltScale17,capScale18] at hR hAS ⊢
    linarith only [hR,hAS]
  have hposA : 0 ≤ 2*sqrt a*(capScale18:ℝ) := by positivity
  have hposB : 0 ≤ (rootUpper18 U:ℝ) := Nat.cast_nonneg _
  apply (le_div_iff₀ (by norm_num [capScale18])).2
  by_contra hnot
  have hh : (rootUpper18 U:ℝ)<2*sqrt a*(capScale18:ℝ) := lt_of_not_ge hnot
  have hcontra : (rootUpper18 U:ℝ)^2 < (2*sqrt a*(capScale18:ℝ))^2 := by
    simpa only [pow_two] using mul_self_lt_mul_self hposB hh
  exact (not_lt_of_ge hSq) hcontra

#print axioms fittedUpper18_sound
#print axioms rootUpper18_sound
end SharpKL
