import SharpKLFiniteSupport
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharpKL
open Real Stirling

private theorem stirlingSeq_antitone_pos {k n : Nat} (hk : 0<k) (hkn : k≤n) :
    stirlingSeq n ≤ stirlingSeq k := by
  have h := stirlingSeq'_antitone (show k-1≤n-1 from Nat.sub_le_sub_right hkn _)
  change stirlingSeq (n-1+1) ≤ stirlingSeq (k-1+1) at h
  simpa only [show n-1+1=n by omega, show k-1+1=k by omega] using h

private noncomputable def modePower (n : Nat) : ℝ := ((n:ℝ)/exp 1)^n

private theorem factorial_stirling_factor {j : Nat} (hj : 0<j) :
    (j.factorial:ℝ) = stirlingSeq j * (sqrt (2*(j:ℝ))*modePower j) := by
  have hj' : (0:ℝ)<j := by exact_mod_cast hj
  have hW : 0<modePower j := by unfold modePower; positivity
  have hr : 0<sqrt (2*(j:ℝ)) := by positivity
  unfold stirlingSeq modePower at *
  field_simp [hW.ne',hr.ne']

theorem fitted_stirling_mul {k l : Nat} (hk : 0<k) (hl : 0<l) :
    fittedMass (k+l) k * (sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ))) * sqrt π
      ≤ sqrt (2*((k+l:Nat):ℝ)) := by
  let n := k+l
  have hn : 0<n := by dsimp [n]; omega
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  let μ : ℝ := ((k:ℝ)/(n:ℝ))^k*((l:ℝ)/(n:ℝ))^l
  have hFit : fittedMass n k = (n.choose k:ℝ)*μ := by
    unfold fittedMass μ n
    simp [mul_assoc]
  have hChoose : (n.choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ) = (n.factorial:ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n:=k+l) (k:=k)
      (by omega : k≤k+l)
    dsimp [n]
    exact_mod_cast (by simpa using h)
  have hE : 0<exp (1:ℝ) := exp_pos _
  have hK : ((n:ℝ)/exp 1)*((k:ℝ)/(n:ℝ)) = (k:ℝ)/exp 1 := by
    field_simp [hnr.ne',hE.ne']
  have hL : ((n:ℝ)/exp 1)*((l:ℝ)/(n:ℝ)) = (l:ℝ)/exp 1 := by
    field_simp [hnr.ne',hE.ne']
  have hPow : modePower n * μ = modePower k*modePower l := by
    unfold modePower μ
    change ((n:ℝ)/exp 1)^(k+l)*(((k:ℝ)/(n:ℝ))^k*((l:ℝ)/(n:ℝ))^l) = _
    rw [pow_add]
    calc
      _ = (((n:ℝ)/exp 1)*((k:ℝ)/(n:ℝ)))^k *
          (((n:ℝ)/exp 1)*((l:ℝ)/(n:ℝ)))^l := by simp only [mul_pow]; ring
      _ = _ := by rw [hK,hL]
  let A := fittedMass n k*(sqrt (2*(k:ℝ))*sqrt (2*(l:ℝ)))
  let R := sqrt (2*(n:ℝ))
  have heq : A*(stirlingSeq k*stirlingSeq l) = stirlingSeq n * R := by
    have hW : 0<modePower k*modePower l := by unfold modePower; positivity
    apply mul_right_cancel₀ hW.ne'
    calc
      _ = (n.choose k:ℝ)*(k.factorial:ℝ)*(l.factorial:ℝ)*μ := by
          dsimp [A]
          rw [hFit,factorial_stirling_factor hk,factorial_stirling_factor hl]
          ring
      _ = _ := by
          rw [hChoose,factorial_stirling_factor hn,←hPow]
          dsimp [R]
          ring
  have hpik : sqrt π≤stirlingSeq k := sqrt_pi_le_stirlingSeq hk.ne'
  have hpil : sqrt π≤stirlingSeq l := sqrt_pi_le_stirlingSeq hl.ne'
  have hsk : 0<stirlingSeq k := (Real.sqrt_pos.2 Real.pi_pos).trans_le hpik
  have hN : stirlingSeq n≤stirlingSeq k := stirlingSeq_antitone_pos hk (by dsimp [n]; omega)
  have hA : 0≤A := by dsimp [A]; unfold fittedMass; positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hmid : A*stirlingSeq l ≤ R := by
    apply le_of_mul_le_mul_left _ hsk
    rw [show stirlingSeq k*(A*stirlingSeq l) = A*(stirlingSeq k*stirlingSeq l) by ring,heq]
    exact mul_le_mul_of_nonneg_right hN hR
  exact (mul_le_mul_of_nonneg_left hpil hA).trans hmid

#print axioms fitted_stirling_mul
end SharpKL
