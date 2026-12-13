import Mathlib
namespace PosetUnilateralPin

/-- Rational endpoint bounds; derivation of the moment inputs is geometric. -/
theorem smallPin (x a b u Y Q Z : ℚ)
    (hx : 0 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) (hY : 0 ≤ Y)
    (haX : x*(a-1) ≤ 1) (hQX : Q*x^2 ≤ (x+2)^2)
    (hU : u^2 ≤ 4*Q*Y)
    (h01 : 3*Y ≤ u+a-2*b-(1+x))
    (h02 : 3*(b+2*(1+x)) ≤ Z)
    (h12 : 3*(a+2*(1+x)) ≤ Z)
    (hZ : Z = u+a+b+2*(1+x)) :
    2*x/Z < 4/27 := by
  have hu : 1 + 4*(1+x) ≤ u := by linarith
  have hZ0 : 0 < Z := by linarith
  have hsmall : x < 6/5 := by
    by_contra! hbig
    have ha' : a ≤ 11/6 := by
      nlinarith only [haX,mul_nonneg (sub_nonneg.mpr hbig) (sub_nonneg.mpr ha)]
    have hY' : 3*Y < u := by linarith
    have hxt : 0 < x^2 := sq_pos_of_pos (by linarith)
    have hsq : (x+2)^2 ≤ (64/9)*x^2 := by
      have hdiff : 0 ≤ (8/3)*x - (x+2) := by linarith
      have hsum : 0 ≤ (8/3)*x + (x+2) := by linarith
      nlinarith only [mul_nonneg hdiff hsum]
    have hQ' : Q ≤ 64/9 := by
      apply (mul_le_mul_iff_left₀ hxt).mp
      exact hQX.trans hsq
    have h1 : u^2 ≤ (256/9)*Y := by
      have hh := mul_le_mul_of_nonneg_right hQ' hY
      nlinarith only [hU,hh]
    have h2 : (256/9)*Y < (256/27)*u := by linarith
    have h3 : u^2 < (256/27)*u := h1.trans_lt h2
    have h4 : 0 < u := by linarith
    have h5 : u < 256/27 := by
      apply (mul_lt_mul_iff_left₀ h4).mp
      simpa [pow_two] using h3
    linarith
  apply (div_lt_iff₀ hZ0).2
  linarith

theorem pair02Impossible (a b X Y t : ℚ)
    (hX : a ≤ X) (hY : t ≤ Y) (hT : 0 < t)
    (h01 : 3*(2*b+t) ≤ a+X+2*b+Y+t)
    (h12 : 3*(X+Y+t) ≤ a+X+2*b+Y+t) : False := by
  linarith

theorem pair12Impossible (a b X Y t : ℚ)
    (hY : 0 ≤ Y) (hT : 0 < t)
    (h01 : 3*(b+X+Y) ≤ 2*a+b+X+t+Y)
    (h12 : 3*(a+t+Y) ≤ 2*a+b+X+t+Y) : False := by
  linarith

def polygonArea (a b : ℚ) := b*(a-b/2)
theorem TP2Area (a A b B : ℚ) (ha : a ≤ A) (hb : b ≤ B) (h0 : 0 ≤ b) :
    polygonArea a B * polygonArea A b ≤ polygonArea a b * polygonArea A B := by
  have h := mul_nonneg (mul_nonneg h0 (h0.trans hb))
    (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha))
  unfold polygonArea
  nlinarith only [h]
theorem reverseExcess (D K C S : ℚ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hC : 0 < C) (hS : 0 ≤ S)
    (hsharp : (D+K)^2*C ≤ 4*((C+S)^2-C*S)*K) :
    D^2*C ≤ 4*(C+S)^2*K := by
  have h1 : D^2 ≤ (D+K)^2 := by
    nlinarith only [mul_nonneg hK (show 0 ≤ 2*D+K by linarith)]
  calc
    D^2*C ≤ (D+K)^2*C := mul_le_mul_of_nonneg_right h1 hC.le
    _ ≤ 4*((C+S)^2-C*S)*K := hsharp
    _ ≤ 4*(C+S)^2*K := by nlinarith only [mul_nonneg (mul_nonneg hC.le hS) hK]

end PosetUnilateralPin
#print axioms PosetUnilateralPin.smallPin
#print axioms PosetUnilateralPin.pair02Impossible
#print axioms PosetUnilateralPin.pair12Impossible

#print axioms PosetUnilateralPin.TP2Area
#print axioms PosetUnilateralPin.reverseExcess
