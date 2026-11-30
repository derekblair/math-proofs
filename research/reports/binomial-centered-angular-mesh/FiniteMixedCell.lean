
namespace AgrawalIV1
open Real Set
open scoped BigOperators

def finiteCurveIntervalCheck (N l u : ℕ) (m : ℕ → ℕ) : Bool :=
  decide (0<l) &&
  decide ((curvatureNumerator N l u 10 m:ℤ) ≤ tangentNumerator (39/64) (rateScaled 10)) &&
  decide ((curvatureNumerator N l u 32 m:ℤ) ≤ min (tangentNumerator (39/64) (rateScaled 32))
    (tangentNumerator (29/32) (rateScaled 32))) &&
  decide ((curvatureNumerator N l u 56 m:ℤ) ≤ tangentNumerator (29/32) (rateScaled 56))

theorem finiteCurveInterval_sound {L N l u : ℕ} {m : ℕ → ℕ} {q a : ℝ}
    (hcheck : finiteCurveIntervalCheck N l u m=true)
    (hlu : l<u) (hn : 0<N) (hu : u≤512*N)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (m k:ℝ)/(2:ℝ)^40)
    (hqL : (l:ℝ)/1024≤q) (hqU : q≤(u:ℝ)/1024) (ha : 1/6≤a) (ha1 : a≤7/8) :
    finiteFitHead L N a q+(1/2:ℝ)^64 ≤ rateBound a := by
  let F (z : ℝ) := finiteFitHead L N z q+(1/2:ℝ)^64
  have sec (b : ℚ) (x y : ℝ) (hb : 0<b) (hxy : x<y) (hxa : x≤a) (hay : a≤y)
      (h0 : F x≤tangentLine (b:ℝ) x) (h1 : F y≤tangentLine (b:ℝ) y) :
      F a ≤ rateBound a := by
    unfold F finiteFitHead tiltFitTerm at *
    exact secant_tangent_guard _ _ _ _ _ _ _ _ (fun _ _ => selfModeCap_nonneg _ _)
      (by exact_mod_cast hb) hxy hxa hay (by linarith) h0 h1
  obtain ⟨h012,h2⟩ := Bool.and_eq_true_iff.1 hcheck
  obtain ⟨h01,h1⟩ := Bool.and_eq_true_iff.1 h012
  obtain ⟨hL,h0⟩ := Bool.and_eq_true_iff.1 h01
  have hl : 0<l := of_decide_eq_true hL
  have step (r : ℕ) (b : ℚ)
      (hh : (curvatureNumerator N l u r m:ℤ)≤tangentNumerator b (rateScaled r)) :
      F (rateLo r) ≤ tangentLine (b:ℝ) (rateLo r) := by
    have hh' : (curvatureNumerator N l u r m:ℝ) ≤ (tangentNumerator b (rateScaled r):ℝ) := by
      exact_mod_cast hh
    exact (finiteFitHead_le_curvature_num L N l u r m hA hl hlu hn hu hqL hqU).trans
      ((div_le_div_of_nonneg_right hh' (by positivity)).trans (tangentNumerator_sound b r))
  have h0' := step 10 (39/64) (of_decide_eq_true h0)
  have h2' := step 56 (29/32) (of_decide_eq_true h2)
  have h1' : (curvatureNumerator N l u 32 m:ℤ) ≤ min
      (tangentNumerator (39/64) (rateScaled 32)) (tangentNumerator (29/32) (rateScaled 32)) :=
    of_decide_eq_true h1
  by_cases h : a≤rateLo 32
  · exact sec (39/64) _ _ (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) h h0' (step 32 (39/64) (h1'.trans (min_le_left _ _)))
  · exact sec (29/32) _ _ (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge h) (by norm_num [rateLo]; linarith) (step 32 (29/32) (h1'.trans (min_le_right _ _))) h2'

private theorem finiteFitHead_le_clamp (L N l u : ℕ) {q a : ℝ}
    (hq : 0<q) (hL : (l:ℝ)/1024≤q) (hU : q≤(u:ℝ)/1024)
    (huN : (u:ℝ)/1024<(N:ℝ)) (ha : 0≤a) :
    finiteFitHead L N a q ≤ finiteIntervalBox L N l u a := by
  unfold finiteFitHead tiltFitTerm finiteIntervalBox
  apply Finset.sum_le_sum
  intro k hk
  have hkN : (k:ℝ)≤N := by have := Finset.mem_range.mp hk; exact_mod_cast (show k≤N by omega)
  apply mul_le_mul_of_nonneg_left _ (selfModeCap_nonneg L k)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (countKL_clamp_min (by positivity) hkN huN hq hL hU) (neg_nonpos.2 ha))

def finiteMixedCheck (N l u : ℕ) (m : ℕ → ℕ) (curve : Bool) : Bool :=
  if curve then finiteCurveIntervalCheck N l u m else finiteIntervalCheck3 N l u m

theorem finiteMixedInterval_sound {L N l u : ℕ} {m : ℕ → ℕ} {q a : ℝ} {curve : Bool}
    (hcheck : finiteMixedCheck N l u m curve=true)
    (hlu : l<u) (hn : 0<N) (hu : u≤512*N)
    (hA : ∀ k < min N 1599+1, selfModeCap L k ≤ (m k:ℝ)/(2:ℝ)^40)
    (hq : 0<q) (hqL : (l:ℝ)/1024≤q) (hqU : q≤(u:ℝ)/1024) (ha : 1/6≤a) (ha1 : a≤7/8) :
    finiteFitHead L N a q+(1/2:ℝ)^64 ≤ rateBound a := by
  cases curve
  · simp only [finiteMixedCheck,Bool.false_eq_true,if_false,finiteIntervalCheck3_eq L] at hcheck
    have hUpos : 0<u := by omega
    have huN : u<1024*N := by omega
    have huN' : (u:ℝ)/1024<(N:ℝ) := (div_lt_iff₀ (by norm_num)).2
      (by exact_mod_cast (show u<N*1024 by omega))
    have hbase := finiteFitHead_le_clamp L N l u hq hqL hqU huN' (by linarith : 0≤a)
    exact (add_le_add hbase le_rfl).trans
      (finiteIntervalCheck_soundFn hcheck hlu.le hUpos huN hA ha ha1)
  · exact finiteCurveInterval_sound hcheck hlu hn hu hA hqL hqU ha ha1

#print axioms finiteMixedInterval_sound
end AgrawalIV1
