
namespace AgrawalPoissonCore
open Real AgrawalPoissonCaps

theorem certified_upper {t : ℚ×ℚ×ℚ} (ht : t ∈ analyticCases) {q : ℝ}
    (hq : 1 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), upperTerm (t.1:ℝ) q k) ≤ (t.2.2:ℝ) := by
  obtain ⟨hA,hB,_,_,_,_⟩ := analyticCases_verified t ht
  have hmin : (1/169:ℝ) ≤ (t.1:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 hA
  have hmax : (t.1:ℝ) < 1 := by
    simpa only [Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).2 hB
  have h0 : 0 < (t.1:ℝ) := by linarith
  have hz : upperTerm (t.1:ℝ) q 0 = 0 := by
    have hq0 : ¬ q < (0:ℝ) := by linarith
    simp [upperTerm,hq0]
  rw [Finset.sum_range_succ',hz,add_zero]
  exact (poisson_upper_analytic h0 hmax hq N).trans (real_analyticCaps ht).1

theorem certified_lower {t : ℚ×ℚ×ℚ} (ht : t ∈ analyticCases) {q : ℝ}
    (hq : 900 ≤ q) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), lowerTerm (t.1:ℝ) q k) ≤ (t.2.2:ℝ) := by
  obtain ⟨hA,hB,_,_,_,_⟩ := analyticCases_verified t ht
  have hmin : (1/169:ℝ) ≤ (t.1:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 hA
  have hmax : (t.1:ℝ) < 1 := by
    simpa only [Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).2 hB
  have h0 : 0 < (t.1:ℝ) := by linarith
  have H := poisson_lower_analytic h0 hmax hmin hq N
  have L := (real_analyticCaps ht).2
  rw [show -(480*(t.1:ℝ)) = -480*(t.1:ℝ) by ring] at L
  linarith only [H,L]

#print axioms certified_upper
#print axioms certified_lower
end AgrawalPoissonCore
