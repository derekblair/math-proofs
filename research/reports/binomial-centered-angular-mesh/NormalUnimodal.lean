import Mathlib

open Set MeasureTheory intervalIntegral

namespace AgrawalIV1

/-- A function that increases to a mode and decreases beyond it is at least
the lesser endpoint value throughout each interval. -/
theorem between_le_of_unimodal {f : ℝ → ℝ} {m : ℝ}
    (hL : MonotoneOn f (Iic m)) (hR : AntitoneOn f (Ici m))
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    min (f x) (f z) ≤ f y := by
  by_cases h : y ≤ m
  · exact (min_le_left _ _).trans (hL (hxy.trans h) h hxy)
  · have hr := le_of_not_ge h
    exact (min_le_right _ _).trans (hR hr (hr.trans hyz) hyz)

/-- A shifted finite lattice of a quasi-concave function is bounded by
one sampled peak plus the integral between the first and last samples. -/
theorem quasiConcave_lattice {f : ℝ → ℝ} {a h : ℝ} (hh : 0 ≤ h)
    (hf : Continuous f) (hq : ∀ ⦃x y z⦄, x ≤ y → y ≤ z → min (f x) (f z) ≤ f y)
    (n : ℕ) :
    ∃ j ≤ n, h * (∑ i ∈ Finset.range (n+1), f (a+(i:ℝ)*h)) ≤
      h * f (a+(j:ℝ)*h) + ∫ x in a..(a+(n:ℝ)*h), f x := by
  let X : ℕ → ℝ := fun i => a+(i:ℝ)*h
  have hX0 : X 0 = a := by simp [X]
  have hX : Monotone X := fun i j hij => by
    dsimp [X]
    have hreal : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right hreal hh) a
  change ∃ j ≤ n, h * (∑ i ∈ Finset.range (n+1), f (X i)) ≤
    h * f (X j) + ∫ x in a..X n, f x
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [hX0]⟩
  | succ n ih =>
    obtain ⟨j,hj,hs⟩ := ih
    have hAdj : X n ≤ X (n+1) := hX (Nat.le_succ _)
    have hMin (x) (hx : x ∈ Icc (X n) (X (n+1))) :
        min (f (X j)) (f (X (n+1))) ≤ f x :=
      hq ((hX hj).trans hx.1) hx.2
    have hI := integral_mono_on (μ:=volume) hAdj (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hMin
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show X (n+1)-X n=h by dsimp [X]; push_cast; ring] at hI
    have hJoin := integral_add_adjacent_intervals (μ:=volume)
      (hf.intervalIntegrable a (X n)) (hf.intervalIntegrable (X n) (X (n+1)))
    have hSum : h*(∑ i ∈ Finset.range (n+1+1), f (X i)) ≤
        h*max (f (X j)) (f (X (n+1))) + ∫ x in a..X (n+1), f x := by
      rw [Finset.sum_range_succ,mul_add]
      have hpair : h*f (X j)+h*f (X (n+1)) =
          h*max (f (X j)) (f (X (n+1)))+h*min (f (X j)) (f (X (n+1))) := by
        by_cases hj' : f (X j) ≤ f (X (n+1))
        · rw [max_eq_right hj',min_eq_left hj']; ring
        · rw [max_eq_left (le_of_not_ge hj'),min_eq_right (le_of_not_ge hj')]
      linarith only [hs,hI,hJoin,hpair]
    by_cases hj' : f (X j) ≤ f (X (n+1))
    · exact ⟨n+1,le_rfl,by simpa only [max_eq_right hj'] using hSum⟩
    · exact ⟨j,hj.trans (Nat.le_succ _),by simpa only [max_eq_left (le_of_not_ge hj')] using hSum⟩

/-- Integral-plus-peak bound on a shifted finite lattice of a nonnegative
integrable unimodal function, including spacing zero and a single node. -/
theorem unimodal_lattice {f : ℝ → ℝ} {a h mode peak : ℝ}
    (hh : 0 ≤ h) (hC : Continuous f) (hI : Integrable f)
    (hN : ∀ x, 0 ≤ f x) (hP : ∀ x, f x ≤ peak)
    (hmL : MonotoneOn f (Iic mode)) (hmR : AntitoneOn f (Ici mode)) (n : ℕ) :
    h*(∑ i ∈ Finset.range (n+1), f (a+(i:ℝ)*h)) ≤ h*peak + ∫ x : ℝ, f x := by
  obtain ⟨j,hj,H⟩ := quasiConcave_lattice hh hC
    (fun _ _ _ hxy hyz => between_le_of_unimodal hmL hmR hxy hyz) n
  have ha : a ≤ a+(n:ℝ)*h := le_add_of_nonneg_right (by positivity)
  have hJ : (∫ x in a..(a+(n:ℝ)*h), f x) ≤ ∫ x : ℝ, f x := by
    rw [integral_of_le ha]
    exact setIntegral_le_integral hI (Filter.Eventually.of_forall hN)
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left (hP _) hh) hJ)

#print axioms quasiConcave_lattice
#print axioms unimodal_lattice

end AgrawalIV1
