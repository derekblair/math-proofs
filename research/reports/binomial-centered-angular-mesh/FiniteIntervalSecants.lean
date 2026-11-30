
namespace AgrawalIV1
open Real BinomialAngularKL
open scoped BigOperators

def finiteIntervalCheck (L N l u : ℕ) (A : Array ℕ) : Bool :=
  decide ((finiteIntervalRow N l u 10 A:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10)) &&
  decide ((finiteIntervalRow N l u 32 A:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
    (tangentNumerator (29/32) (rateScaled 32))) &&
  decide ((finiteIntervalRow N l u 56 A:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56))

theorem finiteIntervalCheck_sound {L N l u : ℕ} {A : Array ℕ} {a : ℝ}
    (hcheck : finiteIntervalCheck L N l u A=true) (hlu : l≤u) (hu : 0<u) (huN : u<1024*N)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (tableLookup A k:ℝ)/(2:ℝ)^40)
    (ha : 1/6≤a) (ha1 : a≤7/8) :
    finiteIntervalBox L N l u a+(1/2:ℝ)^64 ≤ rateBound a := by
  let f (z : ℝ) := finiteIntervalBox L N l u z+(1/2:ℝ)^64
  have hs (q : ℚ) (x y : ℝ) (hq : 0<q) (hxy : x<y) (hxa : x≤a) (hay : a≤y)
      (h0 : f x≤tangentLine (q:ℝ) x) (h1 : f y≤tangentLine (q:ℝ) y) :
      f a ≤ rateBound a := by
    unfold f finiteIntervalBox at *
    exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ => selfModeCap_nonneg _ _)
      (by exact_mod_cast hq) hxy hxa hay (by linarith) h0 h1
  have step (r : ℕ) (b : ℚ)
      (hh : (finiteIntervalRow N l u r A:ℤ) ≤ tangentNumerator b (rateScaled r)) :
      f (rateLo r) ≤ tangentLine (b:ℝ) (rateLo r) := by
    have hh' : (finiteIntervalRow N l u r A:ℝ) ≤ (tangentNumerator b (rateScaled r):ℝ) := by
      exact_mod_cast hh
    exact (finiteIntervalBox_le_row L N l u r A hA hlu hu huN).trans
      ((div_le_div_of_nonneg_right hh' (by positivity)).trans (tangentNumerator_sound b r))
  obtain ⟨h01,h2⟩ := Bool.and_eq_true_iff.1 hcheck
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.1 h01
  have ha0 := step 10 (39/64) (of_decide_eq_true h0)
  have ha1' : (finiteIntervalRow N l u 32 A:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
      (tangentNumerator (29/32) (rateScaled 32)) := of_decide_eq_true h1
  have ha2 := step 56 (29/32) (of_decide_eq_true h2)
  by_cases h : a≤rateLo 32
  · exact hs (39/64) _ _ (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) h ha0 (step 32 (39/64) (ha1'.trans (min_le_left _ _)))
  · exact hs (29/32) _ _ (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge h) (by norm_num [rateLo]; linarith) (step 32 (29/32) (ha1'.trans (min_le_right _ _))) ha2

#print axioms finiteIntervalCheck_sound
end AgrawalIV1
