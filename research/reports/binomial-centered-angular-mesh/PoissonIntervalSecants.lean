namespace AgrawalIV1
open Real
open scoped BigOperators

def intervalTangentNum (u : ℕ) (q : ℚ) (r : ℕ) : ℤ :=
  ⌊transferCoeff5600 ((u:ℚ)/1024) *
    (3/q-1-((rateScaled r:ℚ)/65536)/q^3)*(2:ℚ)^80⌋

theorem intervalTangentNum_sound (u : ℕ) (q : ℚ) (r : ℕ) :
    (intervalTangentNum u q r:ℝ)/(2:ℝ)^80 ≤
      coeff5600 ((u:ℝ)/1024)*tangentLine (q:ℝ) (rateLo r) := by
  let v : ℚ := transferCoeff5600 ((u:ℚ)/1024) *
    (3/q-1-((rateScaled r:ℚ)/65536)/q^3)*(2:ℚ)^80
  have h : ((⌊v⌋:ℤ):ℚ) ≤ v := Int.floor_le v
  have hR : ((((⌊v⌋:ℤ)):ℚ):ℝ) ≤ (v:ℝ) := Rat.cast_le.mpr h
  dsimp only [v] at hR
  rw [Rat.cast_mul,Rat.cast_mul,transferCoeff5600_cast] at hR
  push_cast at hR
  unfold intervalTangentNum tangentLine
  rw [rateLo_eq_scaled]
  apply (div_le_iff₀ (by positivity)).2
  rw [show (2:ℝ)^16=65536 by norm_num]
  exact hR

/-- Three directed integer comparisons on an arbitrary intensity interval. -/
def poissonIntervalCheck (l u : ℕ) : Bool :=
  decide ((poissonIntervalRow l u 10:ℤ) ≤ intervalTangentNum u (39/64) 10) &&
  decide ((poissonIntervalRow l u 32:ℤ) ≤ min (intervalTangentNum u (39/64) 32)
    (intervalTangentNum u (29/32) 32)) &&
  decide ((poissonIntervalRow l u 56:ℤ) ≤ intervalTangentNum u (29/32) 56)

theorem poissonInterval_secant (l u : ℕ) {c q x y a : ℝ} (hc : 0 < c)
    (hq : 0 < q) (hxy : x < y) (hxa : x ≤ a) (hay : a ≤ y) (ha : 0 < a)
    (h₀ : poissonIntervalBox l u x ≤ c*tangentLine q x)
    (h₁ : poissonIntervalBox l u y ≤ c*tangentLine q y) :
    poissonIntervalBox l u a ≤ c*rateBound a := by
  let m := fun k : ℕ ↦ poissonMode k/c
  let d := fun k : ℕ ↦ poissonDev (k:ℝ) (poissonIntervalFit l u k)
  have he (z : ℝ) : rateMoment m d (Finset.range 1600) 0 z = poissonIntervalBox l u z/c := by
    unfold rateMoment poissonIntervalBox
    rw [add_zero,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [m,d]
    ring
  have hm : ∀ k ∈ Finset.range 1600, 0 ≤ m k :=
    fun k _ ↦ div_nonneg (poissonMode_nonneg k) hc.le
  have h0 : rateMoment m d (Finset.range 1600) 0 x ≤ tangentLine q x := by
    rw [he]
    exact (div_le_iff₀ hc).2 (h₀.trans_eq (by ring))
  have h1 : rateMoment m d (Finset.range 1600) 0 y ≤ tangentLine q y := by
    rw [he]
    exact (div_le_iff₀ hc).2 (h₁.trans_eq (by ring))
  have hb := secant_tangent_guard m d (Finset.range 1600) 0 q x y a hm hq hxy hxa hay ha h0 h1
  rw [he] at hb
  exact ((div_le_iff₀ hc).1 hb).trans_eq (by ring)

theorem poissonIntervalCheck_sound {l u : ℕ} {q a : ℝ} (hcheck : poissonIntervalCheck l u=true)
    (hql : (l:ℝ)/1024 ≤ q) (hqu : q ≤ (u:ℝ)/1024) (hu : u ≤ 436*1024) (hq : 0 < q)
    (ha : 1/6 ≤ a) (ha1 : a ≤ 7/8) :
    poissonTiltedHead q a ≤ coeff5600 ((u:ℝ)/1024)*rateBound a := by
  have hU : (u:ℝ)/1024 ≤ 436 := by
    apply (div_le_iff₀ (by norm_num)).2
    exact_mod_cast hu
  let c := coeff5600 ((u:ℝ)/1024)
  have hUc := (eta5600_bounds (by positivity : 0 ≤ (u:ℝ)/1024) hU).2
  have hc : 0 < c := mul_pos (sub_pos.2 hUc) (by norm_num)
  have hlu : l ≤ u := by
    have h : (l:ℝ)/1024 ≤ (u:ℝ)/1024 := hql.trans hqu
    have hh := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1024)).1 h
    exact_mod_cast hh
  have hu0 : 0 < u := by
    have h := hq.trans_le hqu
    exact_mod_cast (show (0:ℝ) < u from (div_pos_iff_of_pos_right (by norm_num)).1 h)
  have step (r : ℕ) (b : ℚ) (hh : (poissonIntervalRow l u r:ℤ) ≤ intervalTangentNum u b r) :
      poissonIntervalBox l u (rateLo r) ≤ c*tangentLine (b:ℝ) (rateLo r) := by
    refine (poissonIntervalBox_le_row l u r hlu hu0).trans ?_
    have hh' : (poissonIntervalRow l u r:ℝ) ≤ (intervalTangentNum u b r:ℝ) := by exact_mod_cast hh
    exact (div_le_div_of_nonneg_right hh' (by positivity)).trans (intervalTangentNum_sound u b r)
  unfold poissonIntervalCheck at hcheck
  have h₀₁ := (Bool.and_eq_true_iff.1 hcheck).1
  have h0 := step 10 (39/64) (of_decide_eq_true (Bool.and_eq_true_iff.1 h₀₁).1)
  have h1 : (poissonIntervalRow l u 32:ℤ) ≤ min (intervalTangentNum u (39/64) 32)
    (intervalTangentNum u (29/32) 32) := of_decide_eq_true (Bool.and_eq_true_iff.1 h₀₁).2
  have h1l := step 32 (39/64) (h1.trans (min_le_left _ _))
  have h1r := step 32 (29/32) (h1.trans (min_le_right _ _))
  have h2 := step 56 (29/32) (of_decide_eq_true (Bool.and_eq_true_iff.1 hcheck).2)
  refine (poissonHead_le_interval (by linarith) hq hql hqu).trans ?_
  by_cases hs : a ≤ rateLo 32
  · exact poissonInterval_secant l u hc (by norm_num) (by norm_num [rateLo])
      (by norm_num [rateLo]; linarith) hs (by linarith) h0 h1l
  · exact poissonInterval_secant l u hc (by norm_num) (by norm_num [rateLo])
      (le_of_not_ge hs) (by norm_num [rateLo]; linarith) (by linarith) h1r h2

#print axioms poissonIntervalCheck_sound
end AgrawalIV1
