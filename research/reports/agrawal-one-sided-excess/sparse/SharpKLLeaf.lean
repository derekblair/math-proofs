import SharpKLScore48
import SharpKLRootMass
import SharpKLBandDispatch
import SharpKLBinomialTilt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SharpKL
open Real SharpKL.Cover
open scoped BigOperators

def countCap18 (n k P0 P1 Q A0 A1 : Nat) : Nat :=
  if n*P0 ≤ k*Q then
    let L := if n*P1 ≤ k*Q then A0*roundScoreLo18 (scoreBounds48 n k P1 Q).1 else 0
    let U := A1*roundScoreHi18 (scoreBounds48 n k P0 Q).2
    bandCap18 L U
  else 0

def leafUpper18 (n P0 P1 Q A0 A1 : Nat) : Nat :=
  ceilDiv (rootUpper18 A1 *
    (∑ k ∈ Finset.range (n+1), ceilDiv (fittedUpper18 n k*countCap18 n k P0 P1 Q A0 A1) capScale18))
     capScale18

private theorem product_band_scale (x y : Nat) :
    ((x*y:Nat):ℝ)/(bandScale35:ℝ) =
      ((x:ℝ)/(tiltScale17:ℝ))*((y:ℝ)/(2:ℝ)^18) := by
  push_cast
  norm_num [bandScale35,tiltScale17]
  ring

noncomputable def gatedKernel (n k : Nat) (p a : ℝ) : ℝ :=
  if (n:ℝ)*p < (k:ℝ) then kernel (a*binScore n k p) else 0

theorem countCap18_sound {n k P0 P1 Q A0 A1 : Nat} (hn : 0<n) (hk : k≤n)
    (hnS : n≤2^129) (hqS : Q≤2^129) (hp0 : 0<P0) (hp01 : P0≤P1) (hp1 : P1<Q)
    {p a : ℝ} (hpL : (P0:ℝ)/(Q:ℝ)≤p) (hpU : p≤(P1:ℝ)/(Q:ℝ))
    (haL : (A0:ℝ)/(tiltScale17:ℝ)≤a) (haU : a≤(A1:ℝ)/(tiltScale17:ℝ)) :
    gatedKernel n k p a ≤ (countCap18 n k P0 P1 Q A0 A1:ℝ)/(capScale18:ℝ) := by
  have hD : (0:ℝ)<Q := by exact_mod_cast (lt_trans hp0 (hp01.trans_lt hp1))
  have hS : (0:ℝ)<capScale18 := by norm_num [capScale18]
  have hAL0 : 0≤(A0:ℝ)/(tiltScale17:ℝ) := by positivity
  have hAU0 : 0≤(A1:ℝ)/(tiltScale17:ℝ) := by positivity
  have ha : 0≤a := hAL0.trans haL
  have hp0r : (0:ℝ)<(P0:ℝ)/(Q:ℝ) := by positivity
  have hP1r : (P1:ℝ)/(Q:ℝ)<1 := (div_lt_one hD).2 (by exact_mod_cast hp1)
  have hp : 0<p := hp0r.trans_le hpL
  have hp' : p<1 := hpU.trans_lt hP1r
  unfold gatedKernel
  by_cases active : (n:ℝ)*p < (k:ℝ)
  · rw [if_pos active]
    have hLeftR : (n:ℝ)*((P0:ℝ)/(Q:ℝ)) ≤ k :=
      (mul_le_mul_of_nonneg_left hpL (Nat.cast_nonneg n)).trans active.le
    have hLeft : n*P0 ≤ k*Q := by
      rw [← mul_div_assoc] at hLeftR
      have h := (div_le_iff₀ hD).1 hLeftR
      exact_mod_cast h
    have zpr : 0≤binScore n k p := binScore_nonneg_signed hn hk hp hp' active.le
    have Hp0Q : P0<Q := hp01.trans_lt hp1
    have hP0r : (P0:ℝ)/(Q:ℝ)<1 := (div_lt_one hD).2 (by exact_mod_cast Hp0Q)
    have zUp := binScore_antitone hk hp0r hpL hp' active.le
    have z0 : 0≤binScore n k ((P0:ℝ)/(Q:ℝ)) := zpr.trans zUp
    have zh := (scoreBounds48_sound hk hnS hp0 Hp0Q hqS).2
    have zu := roundScoreHi18_sound z0 zh
    let U := A1*roundScoreHi18 (scoreBounds48 n k P0 Q).2
    have hU : a*binScore n k p ≤ (U:ℝ)/(bandScale35:ℝ) := by
      change a*binScore n k p ≤ ((A1*roundScoreHi18 (scoreBounds48 n k P0 Q).2:Nat):ℝ)/_
      rw [product_band_scale]
      exact mul_le_mul haU (zUp.trans zu) zpr hAU0
    unfold countCap18
    rw [if_pos hLeft]
    by_cases hRight : n*P1 ≤ k*Q
    · rw [if_pos hRight]
      have hP1P : 0<P1 := hp0.trans_le hp01
      have hRightR : (n:ℝ)*((P1:ℝ)/(Q:ℝ)) ≤ k := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hD).2
        exact_mod_cast hRight
      have hp1r : 0<(P1:ℝ)/(Q:ℝ) := by positivity
      have zLo := binScore_antitone hk hp hpU hP1r hRightR
      have z1 : 0≤binScore n k ((P1:ℝ)/(Q:ℝ)) :=
        binScore_nonneg_signed hn hk hp1r hP1r hRightR
      have zl := roundScoreLo18_sound z1 (scoreBounds48_sound hk hnS hP1P hp1 hqS).1
      exact bandCap18_sound (by
        rw [product_band_scale]
        exact mul_le_mul haL (zl.trans zLo) (by positivity) ha) hU
    · rw [if_neg hRight]
      exact bandCap18_sound (by simp only [Nat.cast_zero,zero_div]; exact mul_nonneg ha zpr) hU
  · rw [if_neg active]
    positivity

theorem leafUpper18_sound {n P0 P1 Q A0 A1 : Nat} (hn : 0<n) (hnS : n≤2^129)
    (hqS : Q≤2^129) (hp0 : 0<P0) (hp01 : P0≤P1) (hp1 : P1<Q)
    {p a : ℝ} (hpL : (P0:ℝ)/(Q:ℝ)≤p) (hpU : p≤(P1:ℝ)/(Q:ℝ))
    (haL : (A0:ℝ)/(tiltScale17:ℝ)≤a) (haU : a≤(A1:ℝ)/(tiltScale17:ℝ)) :
    2*sqrt a * (∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a)
      ≤ (leafUpper18 n P0 P1 Q A0 A1:ℝ)/(capScale18:ℝ) := by
  have hQp : (0:ℝ)<Q := by exact_mod_cast lt_trans hp0 (hp01.trans_lt hp1)
  have hP0p : (0:ℝ)<P0 := by exact_mod_cast hp0
  have hp : 0<p := (div_pos hP0p hQp).trans_le hpL
  have hp' : p<1 := hpU.trans_lt ((div_lt_one hQp).2 (by exact_mod_cast hp1))
  have ha : 0≤a := (show 0≤(A0:ℝ)/(tiltScale17:ℝ) by positivity).trans haL
  unfold leafUpper18
  apply rounded_sum_leaf _ _ _ _ _ _ _ (by decide) _ (by positivity) (rootUpper18_sound ha haU)
  · intro k _; unfold fittedMass; positivity
  · intro k hk
    have hk' : k≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    unfold gatedKernel
    split
    · rename_i hactive
      unfold kernel
      exact mul_nonneg (mul_nonneg ha (binScore_nonneg_signed hn hk' hp hp' hactive.le)) (exp_pos _).le
    · exact le_rfl
  · intro k hk
    exact fittedUpper18_sound hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  · intro k hk
    exact countCap18_sound hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnS hqS
      hp0 hp01 hp1 hpL hpU haL haU

#print axioms countCap18_sound
#print axioms leafUpper18_sound

noncomputable def originalSlope (n : Nat) (p s : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (n+1), if (n:ℝ)*p < (k:ℝ) then
      actualMass n k p * binScore n k p * exp (s*binScore n k p) else 0

noncomputable def signedMoment (n : Nat) (p s : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (n+1), actualMass n k p *
      (if (n:ℝ)*p < (k:ℝ) then exp (s*binScore n k p) else 1)

theorem signedMoment_hasDerivAt (n : Nat) (p s : ℝ) :
    HasDerivAt (signedMoment n p) (originalSlope n p s) s := by
  unfold signedMoment originalSlope
  have one : ∀ k ∈ Finset.range (n+1), HasDerivAt
      (fun x => actualMass n k p * (if (n:ℝ)*p < (k:ℝ) then exp (x*binScore n k p) else 1))
      (if (n:ℝ)*p < (k:ℝ) then actualMass n k p * binScore n k p *
        exp (s*binScore n k p) else 0) s := by
    intro k _
    by_cases h : (n:ℝ)*p < (k:ℝ)
    · simp only [h,ite_true]
      have hd := (Real.hasDerivAt_exp (s*binScore n k p)).comp s
        ((hasDerivAt_id s).mul_const (binScore n k p))
      convert hd.const_mul (actualMass n k p) using 1
      · rfl
      · ring
    · simp only [h,ite_false]
      exact hasDerivAt_const _ _
  convert HasDerivAt.sum one using 1
  funext x
  simp [Finset.sum_apply]

theorem original_to_fitted {n : Nat} (hn : 0<n) {p : ℝ}
    (hp : 0<p) (hp1 : p<1) (a : ℝ) :
    2*a*sqrt a*originalSlope n p (1-a) =
      2*sqrt a*(∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a) := by
  have he : a*originalSlope n p (1-a) =
      ∑ k ∈ Finset.range (n+1), fittedMass n k*gatedKernel n k p a := by
    unfold originalSlope
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold gatedKernel
    by_cases h : (n:ℝ)*p < (k:ℝ)
    · simp only [h,ite_true]
      rw [fitted_tilt_term hn hp hp1 a]
      unfold kernel
      simp only [neg_mul]
      ring
    · simp [h]
  calc
    _ = 2*sqrt a*(a*originalSlope n p (1-a)) := by ring
    _ = _ := by rw [he]

theorem leafUpper18_original {n P0 P1 Q A0 A1 : Nat}
    (hn : 0<n) (hnS : n≤2^129) (hqS : Q≤2^129) (hp0 : 0<P0)
    (hp01 : P0≤P1) (hp1 : P1<Q)
    {p a : ℝ} (hpL : (P0:ℝ)/(Q:ℝ)≤p) (hpU : p≤(P1:ℝ)/(Q:ℝ))
    (haL : (A0:ℝ)/(tiltScale17:ℝ)≤a) (haU : a≤(A1:ℝ)/(tiltScale17:ℝ)) :
    2*a*sqrt a*deriv (signedMoment n p) (1-a)
      ≤ (leafUpper18 n P0 P1 Q A0 A1:ℝ)/(capScale18:ℝ) := by
  have hQp : (0:ℝ)<Q := by exact_mod_cast lt_trans hp0 (hp01.trans_lt hp1)
  have hP0p : (0:ℝ)<P0 := by exact_mod_cast hp0
  have hp : 0<p := (div_pos hP0p hQp).trans_le hpL
  have hp' : p<1 := hpU.trans_lt ((div_lt_one hQp).2 (by exact_mod_cast hp1))
  rw [(signedMoment_hasDerivAt n p (1-a)).deriv, original_to_fitted hn hp hp']
  exact leafUpper18_sound hn hnS hqS hp0 hp01 hp1 hpL hpU haL haU

#print axioms signedMoment_hasDerivAt
#print axioms original_to_fitted
#print axioms leafUpper18_original

end SharpKL
