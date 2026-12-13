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
  (1819419469129)*v^0+(2095985964580)*v^1+(-321764305800)*v^2+(-1317366119000)*v^3+(-293090887500)*v^4+(329595100000)*v^5+(202509500000)*v^6+(41880000000)*v^7+(3025000000)*v^8

theorem enhancedPolyPositive (v : ℝ) (hv : 0 ≤ v) : 0 < enhancedPoly v := by
  by_cases h0 : v ≤ 1
  · let g := v
    have hg : 0 ≤ g := by dsimp [g]; linarith
    have hg1 : 0 ≤ 1-g := by dsimp [g]; linarith
    have ident : enhancedPoly v = 1819419469129*g^0*(1-g)^8 + 16651341717612*g^1*(1-g)^7 + 65293882581872*g^2*(1-g)^6 + 142655243573604*g^3*(1-g)^5 + 189012485529830*g^4*(1-g)^4 + 154795283275524*g^5*(1-g)^3 + 76392074089792*g^6*(1-g)^2 + 20973161825292*g^7*(1-g)^1 + 2560193721409*g^8*(1-g)^0 := by
      dsimp [enhancedPoly,g]; ring
    rw [ident]
    by_cases h : 0 < g
    · positivity
    · have hz : g=0 := by linarith
      norm_num [hz]
  · by_cases h1 : v ≤ 2
    · let g := v-1
      have hg : 0 ≤ g := by dsimp [g]; linarith
      have hg1 : 0 ≤ 1-g := by dsimp [g]; linarith
      have ident : enhancedPoly v = 2560193721409*g^0*(1-g)^8 + 19989937717252*g^1*(1-g)^7 + 69509505333512*g^2*(1-g)^6 + 147130799668684*g^3*(1-g)^5 + 219515755058430*g^4*(1-g)^4 + 243261690612204*g^5*(1-g)^3 + 190039595533032*g^6*(1-g)^2 + 90378238871332*g^7*(1-g)^1 + 19138642223089*g^8*(1-g)^0 := by
        dsimp [enhancedPoly,g]; ring
      rw [ident]
      by_cases h : 0 < g
      · positivity
      · have hz : g=0 := by linarith
        norm_num [hz]
    · let g := v-2
      have hg : 0 ≤ g := by dsimp [g]; linarith
      have ident : enhancedPoly v = 19138642223089*g^0 + 62730898913380*g^1 + 93273905680200*g^2 + 70796830781000*g^3 + 30267830112500*g^4 + 7632829100000*g^5 + 1127629500000*g^6 + 90280000000*g^7 + 3025000000*g^8 := by
        dsimp [enhancedPoly,g]; ring
      rw [ident]
      positivity

theorem enhancedPolynomial (b u : ℝ) (hu : 29/10 ≤ u) (he : u^2=35/4+67*b/18) :
    0 < ((16/5+11*b/9)*(u-1)^2+(2*u-1))^2 -
      4*(b^2+3*b+3)*(2*u-1)*(u-1)^2 := by
  have hb : b = 18*(u^2-35/4)/67 := by linarith
  have ident : (28056250000:ℝ)*(((16/5+11*b/9)*(u-1)^2+(2*u-1))^2 -
      4*(b^2+3*b+3)*(2*u-1)*(u-1)^2) = enhancedPoly (u-29/10) := by
    rw [hb]
    unfold enhancedPoly
    ring
  have hp := enhancedPolyPositive (u-29/10) (by linarith)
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

theorem deficitTwentyNineTwentiethsCertificate (A B T x y z w v h q r s K u e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hz : 0 ≤ z)
    (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hY : 3+B-e ≤ y) (hW : 3+A-e ≤ w)
    (hSum : 6-A+2*B+5*T+y+z+w+v+4*h ≤ 2*x)
    (hRow : x*y ≤ (1+A)^2)
    (hQ : 1+A+x+y ≤ q)
    (hr : 0 ≤ r) (hr2 : r^2=q)
    (hs : 0 ≤ s) (hk : 0 ≤ K) (hk2 : 1+K ≤ s^2)
    (harm : r*s ≤ r+s)
    (hu : 0 ≤ u) (hu2 : u^2=35/4+67*B/18)
    (hReverse : (w+K)^2 ≤ 4*(B^2+3*B+3)*K) : 29/20 < e := by
  by_contra! he
  have hX : 91/20+3*B/2 ≤ x := by linarith
  have hy : 31/20+B ≤ y := by linarith
  have hprod : (91/20+3*B/2)*(31/20+B) ≤ x*y :=
    mul_le_mul hX hy (by linarith) (by linarith)
  have hsq : (53/20+11*B/9)^2 ≤ (91/20+3*B/2)*(31/20+B) := by
    nlinarith [sq_nonneg B]
  have hb : 53/20+11*B/9 ≤ 1+A := (sq_le_sq₀ (by linarith : 0 ≤ 53/20+11*B/9)
    (by linarith : 0 ≤ 1+A)).mp (hsq.trans (hprod.trans hRow))
  have hut : u^2≤r^2 := by linarith
  have hur : u ≤ r := (sq_le_sq₀ hu hr).mp hut
  have hu3 : 29/10 ≤ u := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 29/10) hu).mp (by nlinarith)
  have hK := complementaryHarmonic u r s K (by linarith) hur hs hk hk2 harm
  let g := (u-1)^2
  let B1 := B^2+3*B+3
  have hg : 0 ≤ g := sq_nonneg _
  have hb1 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hw0 : 0 ≤ w := by linarith
  have hHa : 2*u-1 ≤ B1*g := by
    have hU : 2*u-1 ≤ 3*g := by
      dsimp [g]
      nlinarith [sq_nonneg (u-29/10)]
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
  have hwl : (16/5+11*B/9)*g ≤ w*g := mul_le_mul_of_nonneg_right (by linarith) hg
  have hnon : 0 ≤ 2*u-1 := by linarith
  have hLeft : 0 ≤ (16/5+11*B/9)*g+(2*u-1) := by positivity
  have hRight : 0 ≤ w*g+(2*u-1) := by positivity
  have hFin := ((sq_le_sq₀ hLeft hRight).mpr (by linarith)).trans hRev
  have hp := enhancedPolynomial B u hu3 hu2
  dsimp [g,B1] at hFin
  rw [show (4:ℝ)*((B^2+3*B+3)*(u-1)^2)*(2*u-1) =
      4*(B^2+3*B+3)*(2*u-1)*(u-1)^2 by ring] at hFin
  exact (not_lt_of_ge (sub_nonpos.mpr hFin)) hp

end UnilateralTriplePin
#print axioms UnilateralTriplePin.deficitTwentyNineTwentiethsCertificate
