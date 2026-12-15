import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Scalar arithmetic for the exact subplane-sized deletion bound. The graph
recognition and the geometric incidence hypotheses are not formalized here. -/

namespace Mathproofs.Erdos552ExactSubplane

theorem centeredPacking (p r D dSq zSq U : ℝ)
    (hsize : r - 1 = p * (p + 1))
    (hpack : dSq - D + 2 * U = r * (r - 1))
    (hcenter : zSq = dSq - 2 * (p + 1) * D + r * (p + 1)^2) :
    zSq + 2 * U = (2 * p + 1) * (r * (p + 1) - D) := by
  have h := congrArg (fun x : ℝ => r * x) hsize
  linear_combination hcenter + hpack + h

theorem nucleus_scalar (p t : ℝ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hto : t ≤ 2*p+1) :
    4 * (p+1+t) * (2*p+1-t) < t * (2*(p^2-t)-(2*p+1-t))^2 := by
  let B : ℝ := 2*(p^2-t)-(2*p+1-t)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hB : 7*p ≤ 2*B := by
    dsimp [B]
    nlinarith only [hto, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 4*p+1 by linarith)]
  have hBa : 0 ≤ 2*B-7*p := sub_nonneg.mpr hB
  have hBb : 0 ≤ 2*B+7*p := by linarith
  have hBs : 49*p^2 ≤ 4*B^2 := by
    nlinarith only [mul_nonneg hBa hBb]
  have hnum : 32*p*(p+2) < 49*p^2 := by
    nlinarith only [mul_pos hp0 (show 0 < 17*p-64 by linarith)]
  have hstrict : 8*p*(p+2) < B^2 := by nlinarith only [hBs,hnum]
  have hprod : (p+1+t)*(2*p+1-t) ≤ 2*p*(p+2)*t := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (p+1)*(2*p+1)+t by
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
  have hmul := mul_lt_mul_of_pos_left hstrict ht0
  change 4 * (p+1+t) * (2*p+1-t) < t * B^2
  nlinarith only [hprod,hmul]

theorem absent_nucleus_small_surplus (p : ℝ) (t : ℤ)
    (hp : 4 ≤ p)
    (h : (p+1)^2*(t:ℝ) ≤ (2*p+1)*(p+1+(t:ℝ))) : t ≤ 2 := by
  by_contra hbad
  have ht3 : (3:ℤ) ≤ t := by omega
  have ht3r : (3:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht3
  have hlow := mul_le_mul_of_nonneg_right ht3r (sq_nonneg p)
  have hstrict : (2*p+1)*(p+1) < 3*p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ p+1 by linarith)]
  nlinarith only [hlow,h,hstrict]

theorem absent_nucleus_scalar (p t : ℝ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hto : t ≤ 2) :
    4*(p+1+t)*(2*p+1) < t*(2*(p^2-t)-(2*p+1))^2 := by
  let B : ℝ := 2*(p^2-t)-(2*p+1)
  have hB : 4*p ≤ B := by
    dsimp [B]
    nlinarith only [hto, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+2 by linarith)]
  have hB0 : 0 ≤ B := by linarith
  have hBa : 0 ≤ B-4*p := sub_nonneg.mpr hB
  have hBb : 0 ≤ B+4*p := by linarith
  have hBs : 16*p^2 ≤ B^2 := by
    nlinarith only [mul_nonneg hBa hBb]
  have hnum : 4*(p+3)*(2*p+1) < 16*p^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+1 by linarith)]
  have hleft := mul_le_mul_of_nonneg_right (show p+1+t ≤ p+3 by linarith)
    (show 0 ≤ 2*p+1 by linarith)
  have hright := mul_le_mul_of_nonneg_right ht (sq_nonneg B)
  change 4*(p+1+t)*(2*p+1) < t*B^2
  nlinarith only [hleft,hright,hBs,hnum]

theorem score_value (p r D a score : ℝ)
    (hr : r = p^2+p+1)
    (h : score = (D+a)/2-r)
    (hb : D+a ≤ r*(p+1)+(p+1)) :
    score ≤ (p^3+p)/2 := by
  subst r
  nlinarith only [h,hb]

#print axioms centeredPacking
#print axioms nucleus_scalar
#print axioms absent_nucleus_small_surplus
#print axioms absent_nucleus_scalar
#print axioms score_value


/-- The square-root-free contradiction used in both absolute-line cases. -/
theorem scalar_contradiction (t B z C : ℝ)
    (ht : 0 < t) (hB : 0 ≤ B) (hlinear : t*B ≤ 2*z)
    (hquad : z^2 ≤ C*t) (hstrict : 4*C < t*B^2) : False := by
  have hprod : 0 ≤ t*B := mul_nonneg ht.le hB
  have hsum : 0 ≤ 2*z+t*B := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hlinear) hsum
  have hscale := mul_lt_mul_of_pos_left hstrict ht
  nlinarith only [hsq,hquad,hscale]

/-- Absolute-line deficit when the nucleus row contributes its square. -/
theorem too_many_absolutes_with_nucleus (p δ U z : ℝ) (t : ℤ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hδ : 0 ≤ δ) (hU : 0 ≤ U)
    (hcross : (p^2-(t:ℝ))*(t:ℝ)+δ-z ≤ U)
    (hcap : (t:ℝ)^2+2*U ≤ (2*p+1)*δ)
    (hcs : z^2 ≤ (p+1+(t:ℝ))*((2*p+1)*δ-(t:ℝ)^2)) :
    (t:ℝ) < δ := by
  let R : ℝ := t
  change R < δ
  have ht1 : 1 ≤ R := by
    change (1 : ℝ) ≤ (t : ℝ)
    exact_mod_cast ht
  have ht0 : 0 < R := by linarith
  have hpK : 0 ≤ 2*p+1 := by linarith
  have ha0 : 0 ≤ p+1+R := by linarith
  by_contra! hnot
  have hscale := mul_le_mul_of_nonneg_left hnot hpK
  have hto : R ≤ 2*p+1 := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg ht0 (sub_neg.mpr hbad)
    nlinarith only [hcap,hscale,hU,hneg]
  let B : ℝ := 2*(p^2-R)-(2*p+1-R)
  have hB : 0 ≤ B := by
    dsimp [B]
    nlinarith only [hp,hto,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 4*p+1 by linarith)]
  have hlin : R*B ≤ 2*z := by
    dsimp [B]
    nlinarith only [hcross,hcap,hscale,hδ]
  have hinside : (2*p+1)*δ-R^2 ≤ (2*p+1-R)*R := by nlinarith only [hscale]
  have hq := le_trans hcs (mul_le_mul_of_nonneg_left hinside ha0)
  have hquad : z^2 ≤ ((p+1+R)*(2*p+1-R))*R := by nlinarith only [hq]
  have hs : 4*((p+1+R)*(2*p+1-R)) < R*B^2 := by
    dsimp [B]
    nlinarith only [nucleus_scalar p R hp ht1 hto]
  exact scalar_contradiction R B z ((p+1+R)*(2*p+1-R)) ht0 hB hlin hquad hs

/-- Absolute-line deficit when the nucleus is absent. -/
theorem too_many_absolutes_without_nucleus (p δ U z : ℝ) (t : ℤ)
    (hp : 4 ≤ p) (ht : 1 ≤ t) (hδ : 0 ≤ δ)
    (hcross : (p^2-(t:ℝ))*(t:ℝ)+δ-z ≤ U)
    (hcap : 2*U ≤ (2*p+1)*δ)
    (hcs : z^2 ≤ (p+1+(t:ℝ))*((2*p+1)*δ))
    (hlow : p+(p+1)*(t:ℝ) ≤ z) :
    (t:ℝ) < δ := by
  let R : ℝ := t
  change R < δ
  have ht1 : 1 ≤ R := by
    change (1 : ℝ) ≤ (t : ℝ)
    exact_mod_cast ht
  have ht0 : 0 < R := by linarith
  have hpK : 0 ≤ 2*p+1 := by linarith
  have ha0 : 0 ≤ p+1+R := by linarith
  by_contra! hnot
  have hscale := mul_le_mul_of_nonneg_left hnot hpK
  have hq := le_trans hcs (mul_le_mul_of_nonneg_left hscale ha0)
  have hquad : z^2 ≤ ((p+1+R)*(2*p+1))*R := by nlinarith only [hq]
  have hbase : 0 ≤ (p+1)*R := mul_nonneg (by linarith) ht0.le
  have hmin : (p+1)*R ≤ z := by linarith
  have hsq := mul_nonneg (sub_nonneg.mpr hmin) (show 0 ≤ z+(p+1)*R by linarith)
  have hfactor : ((p+1)^2*R-(2*p+1)*(p+1+R))*R ≤ 0 := by
    nlinarith only [hsq,hquad]
  have hbudget : (p+1)^2*R ≤ (2*p+1)*(p+1+R) := by
    by_contra! hf
    exact (not_lt_of_ge hfactor) (mul_pos (sub_pos.mpr hf) ht0)
  have htwo := absent_nucleus_small_surplus p t hp hbudget
  have htor : R ≤ 2 := by
    change (t : ℝ) ≤ (2 : ℝ)
    exact_mod_cast htwo
  let B : ℝ := 2*(p^2-R)-(2*p+1)
  have hB : 0 ≤ B := by
    dsimp [B]
    nlinarith only [hp,htor,mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 2*p+2 by linarith)]
  have hlin : R*B ≤ 2*z := by
    dsimp [B]
    nlinarith only [hcross,hcap,hscale,hδ]
  have hs : 4*((p+1+R)*(2*p+1)) < R*B^2 := by
    dsimp [B]
    nlinarith only [absent_nucleus_scalar p R hp ht1 htor]
  exact scalar_contradiction R B z ((p+1+R)*(2*p+1)) ht0 hB hlin hquad hs

/-- Assuming the two geometric deficit alternatives, the exact score and
its necessary equality data follow by arithmetic. -/
theorem score_and_equality (p r D a δ score : ℝ)
    (hr : r = p^2+p+1) (hd : δ = r*(p+1)-D) (hδ : 0 ≤ δ)
    (hmore : p+1 < a → a-(p+1) < δ)
    (hscore : score = (D+a)/2-r) :
    score ≤ (p^3+p)/2 ∧ (score = (p^3+p)/2 → a=p+1 ∧ δ=0) := by
  have hb : D+a ≤ r*(p+1)+(p+1) := by
    by_cases ha : p+1 < a
    · linarith [hmore ha]
    · linarith [le_of_not_gt ha]
  refine ⟨score_value p r D a score hr hscore hb, ?_⟩
  intro he
  have hsum : D+a = r*(p+1)+(p+1) := by
    subst r
    nlinarith only [he,hscore]
  have ha : a ≤ p+1 := by
    by_contra! hh
    linarith [hmore hh]
  constructor <;> linarith

#print axioms too_many_absolutes_with_nucleus
#print axioms too_many_absolutes_without_nucleus
#print axioms score_and_equality

end Mathproofs.Erdos552ExactSubplane
