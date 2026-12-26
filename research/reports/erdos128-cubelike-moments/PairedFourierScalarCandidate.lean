import Mathlib

/-!
Candidate scalar layer for the self-contained binary Cayley sparse-half proof.
Not yet compiled. Finite Fourier and graph statements are not included here.
-/

namespace PairedFourierScalarCandidate

def charge (m x y : ℝ) : ℝ := x^2 * (x+m) + y^2 * (y+m)

def pairValue (m x y : ℝ) : ℝ := x*y*(x+y+m)

lemma charge_nonneg (m x y : ℝ) (hx : -m ≤ x) (hy : -m ≤ y) :
    0 ≤ charge m x y := by
  unfold charge
  exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
    (mul_nonneg (sq_nonneg _) (by linarith))

lemma pair_nonpos_cases (m x y : ℝ) (hm : 0 ≤ m) (hx : -m ≤ x) (hy : -m ≤ y)
    (hs : x ≤ 0 ∨ y ≤ 0) : 2 * pairValue m x y ≤ charge m x y := by
  by_cases hxp : 0 ≤ x
  · by_cases hyp : 0 ≤ y
    · rcases hs with h | h
      · have h0 : x = 0 := le_antisymm h hxp
        simpa [pairValue, h0] using charge_nonneg m x y hx hy
      · have h0 : y = 0 := le_antisymm h hyp
        simpa [pairValue, h0] using charge_nonneg m x y hx hy
    · have hxy : x*y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxp (le_of_not_ge hyp)
      have hz : 0 ≤ x+y+m := by linarith
      have hp := mul_nonpos_of_nonpos_of_nonneg hxy hz
      unfold pairValue
      linarith [charge_nonneg m x y hx hy]
  · by_cases hyp : 0 ≤ y
    · have hxy : x*y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hxp) hyp
      have hz : 0 ≤ x+y+m := by linarith
      have hp := mul_nonpos_of_nonpos_of_nonneg hxy hz
      unfold pairValue
      linarith [charge_nonneg m x y hx hy]
    · have hxn : x ≤ 0 := le_of_not_ge hxp
      have hyn : y ≤ 0 := le_of_not_ge hyp
      by_cases hh : 0 ≤ x+y+m
      · have ha : 2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]
        have hb := mul_le_mul_of_nonneg_right ha hh
        have hc : (x^2+y^2)*(x+y+m) ≤ charge m x y := by
          unfold charge
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hyn,
            mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hxn]
        unfold pairValue
        nlinarith
      · have hxy : 0 ≤ x*y := mul_nonneg_of_nonpos_of_nonpos hxn hyn
        have hp := mul_nonpos_of_nonneg_of_nonpos hxy (le_of_not_ge hh)
        unfold pairValue
        linarith [charge_nonneg m x y hx hy]

lemma positive_gap (m x y : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    m*(x^2+y^2)/2 ≤ charge m x y - pairValue m x y := by
  unfold charge pairValue
  nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x-y)),
    mul_nonneg hm (sq_nonneg (x-y))]

theorem pair_le_charge (m x y : ℝ) (hm : 0 ≤ m) (hx : -m ≤ x) (hy : -m ≤ y) :
    pairValue m x y ≤ charge m x y := by
  by_cases hxp : 0 ≤ x
  · by_cases hyp : 0 ≤ y
    · have hq := positive_gap m x y hm hxp hyp
      have hz := mul_nonneg hm (add_nonneg (sq_nonneg x) (sq_nonneg y))
      linarith
    · linarith [pair_nonpos_cases m x y hm hx hy (Or.inr (le_of_not_ge hyp)),
        charge_nonneg m x y hx hy]
  · linarith [pair_nonpos_cases m x y hm hx hy (Or.inl (le_of_not_ge hxp)),
      charge_nonneg m x y hx hy]

theorem pair_le_seven_eighths (m x y : ℝ) (hm : 0 ≤ m) (hx : -m ≤ x) (hy : -m ≤ y)
    (hxu : x ≤ 3*m) (hyu : y ≤ 3*m) :
    8 * pairValue m x y ≤ 7 * charge m x y := by
  by_cases hxp : 0 ≤ x
  · by_cases hyp : 0 ≤ y
    · have h1 : charge m x y ≤ 4*m*(x^2+y^2) := by
        unfold charge
        have h2 := mul_le_mul_of_nonneg_left (show x+m ≤ 4*m by linarith) (sq_nonneg x)
        have h3 := mul_le_mul_of_nonneg_left (show y+m ≤ 4*m by linarith) (sq_nonneg y)
        nlinarith
      nlinarith [positive_gap m x y hm hxp hyp]
    · linarith [pair_nonpos_cases m x y hm hx hy (Or.inr (le_of_not_ge hyp)),
        charge_nonneg m x y hx hy]
  · linarith [pair_nonpos_cases m x y hm hx hy (Or.inl (le_of_not_ge hxp)),
      charge_nonneg m x y hx hy]

theorem low_density_no_bad (a m : ℝ) (ha : 0 ≤ a) (ha4 : a ≤ 1/4) (hm : 0 ≤ m)
    (hl : 0 ≤ m^2/2 + m*a*(1-2*a) - a^3) :
    a - 4/25 < m := by
  by_contra! hm'
  have hb : 0 ≤ a-4/25 := hm.trans hm'
  have hd := mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ a*(1-2*a)+(a-4/25+m)/2 by
    have h1 := mul_nonneg ha (show 0 ≤ 1-2*a by linarith)
    linarith)
  let t : ℝ := 1/4-a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht9 : t ≤ 9/100 := by dsimp [t]; linarith
  have he := mul_nonneg (sq_nonneg t) (show 0 ≤ 43/100-3*t by linarith)
  have hident : (a-4/25)^2/2+(a-4/25)*a*(1-2*a)-a^3 =
      -13/40000-(11/400)*t-t^2*(43/100-3*t) := by dsimp [t]; ring
  nlinarith

theorem high_density_no_bad (a m : ℝ) (ha4 : 1/4 ≤ a) (ha2 : a ≤ 1/2)
    (hm : a/3 ≤ m) (hl : 0 ≤ 4*m^2 + m*a*(7-15*a) - 7*a^3) :
    a - 4/25 < m := by
  by_contra! hm'
  have ha : 0 ≤ a := by linarith
  have hp := mul_nonneg ha (show 0 ≤ 29/3-15*a by linarith)
  have hsum : 0 ≤ 4*(a-4/25+m)+a*(7-15*a) := by nlinarith
  have hd := mul_nonneg (sub_nonneg.mpr hm') hsum
  have he := mul_nonneg (sq_nonneg (a-3/11)) (show 0 ≤ 22*a-7/5 by linarith)
  have hident : 4*(a-4/25)^2+(a-4/25)*a*(7-15*a)-7*a^3 =
      -1441/831875-(a-3/11)^2*(22*a-7/5) := by ring
  nlinarith

end PairedFourierScalarCandidate

#print axioms PairedFourierScalarCandidate.pair_le_charge
#print axioms PairedFourierScalarCandidate.pair_le_seven_eighths
#print axioms PairedFourierScalarCandidate.low_density_no_bad
#print axioms PairedFourierScalarCandidate.high_density_no_bad
