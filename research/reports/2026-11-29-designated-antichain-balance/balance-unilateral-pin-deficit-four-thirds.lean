import Mathlib

namespace UnilateralTriplePin

theorem lastPinImpliesDoubleLower (C A B T y w v h Z P : ℝ)
    (hPin : Z ≤ 3 * P)
    (hP : P = 2*T+y+w+v+h)
    (h02 : 3*(3*C+B+2*T+w+v+h) ≤ Z)
    (h12 : 3*(3*C+A+2*T+y+v+h) ≤ Z) :
    3*C+B ≤ y ∧ 3*C+A ≤ w := by
  constructor <;> linarith

theorem headGapLower (A B T x y z w v h : ℝ)
    (hT : 0 ≤ T) (hz : 0 ≤ z) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hY : 3+B ≤ y) (hW : 3+A ≤ w)
    (hSum : 6-A+2*B+5*T+y+z+w+v+4*h ≤ 2*x) :
    6+3*B/2 ≤ x := by linarith

theorem headFirstLower (A B x y : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : 6+3*B/2 ≤ x) (hY : 3+B ≤ y)
    (hRow : x*y ≤ (1+A)^2) :
    B+3 ≤ A := by
  have hx0 : 0 ≤ 6+3*B/2 := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hprod : (6+3*B/2)*(3+B) ≤ x*y :=
    mul_le_mul hX hY (by linarith) (by linarith)
  have hb4 : (B+4)^2 ≤ (6+3*B/2)*(3+B) := by
    nlinarith [sq_nonneg B]
  have hs : (B+4)^2 ≤ (1+A)^2 := hb4.trans (hprod.trans hRow)
  have hu : B+4 ≤ 1+A := (sq_le_sq₀ (by linarith : 0 ≤ B+4)
     (by linarith : 0 ≤ 1+A)).mp hs
  linarith

theorem complementaryHarmonic (u r s K : ℝ)
    (hu : 1 < u) (hur : u ≤ r) (hs : 0 ≤ s) (hk : 0 ≤ K)
    (hs2 : 1+K ≤ s^2) (harm : r*s ≤ r+s) :
    K*(u-1)^2 ≤ 2*u-1 := by
  have hs1 : 1 ≤ s := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hs).mp (by linarith)
  have hb : (u-1)*s ≤ u := by
    have hm : 0 ≤ (r-u)*(s-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have sq : ((u-1)*s)^2 ≤ u^2 := by
    exact (sq_le_sq₀ (mul_nonneg (by linarith : 0 ≤ u-1) hs) (by linarith)).mpr hb
  have ht : (1+K)*(u-1)^2 ≤ s^2*(u-1)^2 :=
    mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)
  nlinarith

theorem polynomialPositive (b u : ℝ) (hu : 7/2 ≤ u) (he : 7*b = 2*u^2-26) :
    0 < (b+6)^2*(u-1)^2 - 4*(b^2+3*b+3)*(2*u-1) := by
  have hb : b = (2*u^2-26)/7 := by linarith
  rw [hb]
  let v := u-7/2
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have heq : (49:ℝ)*((((2*u^2-26)/7)+6)^2*(u-1)^2 -
      4*(((2*u^2-26)/7)^2+3*((2*u^2-26)/7)+3)*(2*u-1)) =
      118809/16 + 33195/4*v + 7855/4*v^2 + 74*v^3 + 119*v^4 + 44*v^5 + 4*v^6 := by
    dsimp [v]
    ring
  have hp : (0:ℝ) < 118809/16 + 33195/4*v + 7855/4*v^2 + 74*v^3 +
      119*v^4 + 44*v^5 + 4*v^6 := by positivity
  nlinarith

theorem noPinThirdCertificate (A B T x y z w v h q r s K u : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hY : 3+B ≤ y) (hW : 3+A ≤ w)
    (hSum : 6-A+2*B+5*T+y+z+w+v+4*h ≤ 2*x)
    (hRow : x*y ≤ (1+A)^2)
    (hQ : 1+A+x+y ≤ q)
    (hr : 0 ≤ r) (hr2 : r^2=q)
    (hs : 0 ≤ s) (hk : 0 ≤ K) (hk2 : 1+K ≤ s^2)
    (harm : r*s ≤ r+s)
    (hu : 0 ≤ u) (hu2 : u^2=13+7*B/2)
    (hReverse : w^2 ≤ 4*(B^2+3*B+3)*K) : False := by
  have hX:=headGapLower A B T x y z w v h hT hz hv hh hY hW hSum
  have hL:=headFirstLower A B x y hA hB hX hY hRow
  have huq : u^2 ≤ r^2 := by linarith
  have hur : u ≤ r := (sq_le_sq₀ hu hr).mp huq
  have hu7 : 7/2 ≤ u := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 7/2) hu).mp (by nlinarith)
  have hK := complementaryHarmonic u r s K (by linarith) hur hs hk hk2 harm
  have hwg : (B+6)^2 ≤ w^2 := (sq_le_sq₀ (by linarith : 0 ≤ B+6) (by linarith : 0 ≤ w)).mpr (by linarith)
  have hT1 := mul_le_mul_of_nonneg_right (hwg.trans hReverse) (sq_nonneg (u-1))
  have hT2 := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ 4*(B^2+3*B+3))
  have hp := polynomialPositive B u hu7 (by linarith)
  nlinarith


private def enhancedPoly (v : ℝ) : ℝ :=
  70913920+103591808*v+38079792*v^2-5612488*v^3+4627993*v^4+
    11485920*v^5+5406288*v^6+1020672*v^7+69696*v^8

theorem enhancedPolyPositive (v : ℝ) (hv : 0 ≤ v) : 0 < enhancedPoly v := by
  by_cases h : v ≤ 1
  · have hmid : 0 ≤ 38079792*v^2-5612488*v^3 := by
      nlinarith [mul_nonneg (sq_nonneg v) (by linarith : 0 ≤ 1-v), sq_nonneg v]
    unfold enhancedPoly
    nlinarith [pow_nonneg hv 4,pow_nonneg hv 5,pow_nonneg hv 6,pow_nonneg hv 7,pow_nonneg hv 8]
  · let d := v-1
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have ident : enhancedPoly v =
        229583601+278995500*d+268349406*d^2+275510940*d^3+183754153*d^4+
        69260736*d^5+14502480*d^6+1578240*d^7+69696*d^8 := by
      dsimp [enhancedPoly,d]
      ring
    rw [ident]
    positivity

theorem enhancedPolynomial (b u : ℝ) (hu : 3 ≤ u) (he : u^2=109/12+67*b/18) :
    0 < ((41/12+11*b/9)*(u-1)^2+(2*u-1))^2 -
      4*(b^2+3*b+3)*(2*u-1)*(u-1)^2 := by
  have hb : b = 18*(u^2-109/12)/67 := by linarith
  have ident : (646416:ℝ)*(((41/12+11*b/9)*(u-1)^2+(2*u-1))^2 -
      4*(b^2+3*b+3)*(2*u-1)*(u-1)^2) = enhancedPoly (u-3) := by
    rw [hb]
    unfold enhancedPoly
    ring
  have hp := enhancedPolyPositive (u-3) (by linarith)
  linarith

theorem monotoneReverse {w A K H : ℝ} (_hw : 0 ≤ w) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hKH : K ≤ H) (hHA : H ≤ A)
    (hReverse : (w+K)^2 ≤ 4*A*K) : (w+H)^2 ≤ 4*A*H := by
  have hWA : w ≤ A := by
    by_contra! h
    have hm : 0 < (w-A)*(w+A+2*K) := mul_pos (by linarith) (by linarith)
    nlinarith [sq_nonneg (A-K)]
  have hm : 0 ≤ (H-K)*(4*A-2*w-H-K) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem deficitFourThirdsCertificate (A B T x y z w v h q r s K u e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hY : 3+B-e ≤ y) (hW : 3+A-e ≤ w)
    (hSum : 6-A+2*B+5*T+y+z+w+v+4*h ≤ 2*x)
    (hRow : x*y ≤ (1+A)^2)
    (hQ : 1+A+x+y ≤ q)
    (hr : 0 ≤ r) (hr2 : r^2=q)
    (hs : 0 ≤ s) (hk : 0 ≤ K) (hk2 : 1+K ≤ s^2)
    (harm : r*s ≤ r+s)
    (hu : 0 ≤ u) (hu2 : u^2=109/12+67*B/18)
    (hReverse : (w+K)^2 ≤ 4*(B^2+3*B+3)*K) : 4/3 < e := by
  by_contra! he
  have hX : 14/3+3*B/2 ≤ x := by linarith
  have hy : 5/3+B ≤ y := by linarith
  have hprod : (14/3+3*B/2)*(5/3+B) ≤ x*y :=
    mul_le_mul hX hy (by linarith) (by linarith)
  have hsq : (11/4+11*B/9)^2 ≤ (14/3+3*B/2)*(5/3+B) := by
    nlinarith [sq_nonneg B]
  have hb : 11/4+11*B/9 ≤ 1+A := (sq_le_sq₀ (by linarith : 0 ≤ 11/4+11*B/9)
    (by linarith : 0 ≤ 1+A)).mp (hsq.trans (hprod.trans hRow))
  have hut : u^2≤r^2 := by linarith
  have hur : u ≤ r := (sq_le_sq₀ hu hr).mp hut
  have hu3 : 3 ≤ u := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3) hu).mp (by nlinarith)
  have hK := complementaryHarmonic u r s K (by linarith) hur hs hk hk2 harm
  let g := (u-1)^2
  let B1 := B^2+3*B+3
  have hg : 0 ≤ g := sq_nonneg _
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hw0 : 0 ≤ w := by linarith
  have hHa : 2*u-1 ≤ B1*g := by
    have hU : 2*u-1 ≤ 3*g := by
      dsimp [g]
      nlinarith [sq_nonneg (u-3)]
    have hm : 3*g ≤ B1*g :=
      mul_le_mul_of_nonneg_right (by dsimp [B1]; nlinarith [sq_nonneg B]) hg
    exact hU.trans hm
  have hKh : K*g ≤ 2*u-1 := hK
  have hRev0 : (w+K)^2 ≤ 4*B1*K := hReverse
  have hSq : (w*g+K*g)^2 ≤ 4*(B1*g)*(K*g) := by
    calc
      (w*g+K*g)^2 = (w+K)^2*g^2 := by ring
      _ ≤ (4*B1*K)*g^2 := mul_le_mul_of_nonneg_right hRev0 (sq_nonneg g)
      _ = 4*(B1*g)*(K*g) := by ring
  have hRev := monotoneReverse (mul_nonneg hw0 hg) (mul_nonneg hb1 hg)
    (mul_nonneg hk hg) hKh hHa hSq
  have hwl : (41/12+11*B/9)*g ≤ w*g := mul_le_mul_of_nonneg_right (by linarith) hg
  have hnon : 0 ≤ 2*u-1 := by linarith
  have hLeft : 0 ≤ (41/12+11*B/9)*g+(2*u-1) := by positivity
  have hRight : 0 ≤ w*g+(2*u-1) := by positivity
  have hFin := ((sq_le_sq₀ hLeft hRight).mpr (by linarith)).trans hRev
  have hp := enhancedPolynomial B u hu3 hu2
  dsimp [g,B1] at hFin
  rw [show (4:ℝ)*((B^2+3*B+3)*(u-1)^2)*(2*u-1) =
      4*(B^2+3*B+3)*(2*u-1)*(u-1)^2 by ring] at hFin
  exact (not_lt_of_ge (sub_nonpos.mpr hFin)) hp

end UnilateralTriplePin
#print axioms UnilateralTriplePin.deficitFourThirdsCertificate
