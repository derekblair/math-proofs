import Mathlib

namespace CoreOneSidedHybrid

theorem diagonalProductBound {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, g i) := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hf i)
  exact Finset.single_le_sum (fun j _ => hg j) hi

theorem ninetyPercentPreOverhead :
    (288 : ℚ) * (9/8 : ℚ)^9 < (1959/1000 : ℚ)^10 := by norm_num

theorem seventyFivePercentPreOverhead :
    (72 : ℚ) * (3/2 : ℚ)^3 < (79/20 : ℚ)^4 := by norm_num

theorem tiltedFactors (t : ℚ) (ht : t ≠ 0) :
    (6*t)*(1+(6/t)) = 6*t+36 := by
  field_simp
  ring

/-- Each arc may minimize its factor independently for a fixed tour. -/
theorem factorCost_witness {α ι : Type*} (w : α → ℤ) (term : α → ι → ℤ)
    (h : ∀ x, ∃ i, term x i = w x) (L : List α) :
    ∃ I : List ι, I.length = L.length ∧
      (List.zipWith term L I).sum = (L.map w).sum := by
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x L ih =>
    obtain ⟨i, hi⟩ := h x
    obtain ⟨I, hn, hs⟩ := ih
    refine ⟨i :: I, by simpa using hn, ?_⟩
    simp [hi, hs]

theorem factorCost_lowerBound {α ι : Type*} (w : α → ℤ) (term : α → ι → ℤ)
    (h : ∀ x i, w x ≤ term x i) (L : List α) (I : List ι)
    (hn : I.length = L.length) :
    (L.map w).sum ≤ (List.zipWith term L I).sum := by
  induction L generalizing I with
  | nil => simp
  | cons x L ih =>
    cases I with
    | nil => simp at hn
    | cons i I =>
      have hex : I.length = L.length := by simpa using hn
      simpa using add_le_add (h x i) (ih I hex)

#print axioms factorCost_witness
#print axioms factorCost_lowerBound
#print axioms diagonalProductBound
#print axioms ninetyPercentPreOverhead
#print axioms seventyFivePercentPreOverhead
#print axioms tiltedFactors
end CoreOneSidedHybrid
