import Mathlib

namespace BinomialAngularKL
open MeasureTheory Set Real

/-- Spread the mode into a plateau, translating each tail away from it. -/
noncomputable def modeEnvelope (f : ℝ → ℝ) (m c t : ℝ) : ℝ :=
  if t ≤ m-c then f (t+c) else if t ≤ m+c then f m else f (t-c)

theorem le_modeEnvelope {f : ℝ → ℝ} {m c s t : ℝ}
    (hl : MonotoneOn f (Iic m)) (hr : AntitoneOn f (Ici m))
    (h : |s-t| ≤ c) : f s ≤ modeEnvelope f m c t := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp h
  unfold modeEnvelope
  split_ifs with ht₁ ht₂
  · exact hl (show s ≤ m by linarith) (show t+c ≤ m by linarith) (by linarith)
  · by_cases hs : s ≤ m
    · exact hl hs (mem_Iic.mpr le_rfl) hs
    · exact hr (mem_Ici.mpr le_rfl) (le_of_lt (lt_of_not_ge hs)) (le_of_lt (lt_of_not_ge hs))
  · exact hr (show m ≤ t-c by linarith) (show m ≤ s by linarith) (by linarith)

private theorem integral_shift_Iic (f : ℝ → ℝ) (a d : ℝ) :
    (∫ t in Iic a, f (t+d)) = ∫ t in Iic (a+d), f t := by
  have he : MeasurableEmbedding (fun t : ℝ => t+d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hs : (fun t : ℝ => t+d) ⁻¹' Iic (a+d) = Iic a := by
    ext t
    simp only [mem_preimage, mem_Iic, add_le_add_iff_right]
  have h := he.setIntegral_map (μ := volume) f (Iic (a+d))
  rw [map_add_right_eq_self, hs] at h
  exact h.symm

private theorem integral_shift_Ioi (f : ℝ → ℝ) (a d : ℝ) :
    (∫ t in Ioi a, f (t+d)) = ∫ t in Ioi (a+d), f t := by
  have he : MeasurableEmbedding (fun t : ℝ => t+d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  have hs : (fun t : ℝ => t+d) ⁻¹' Ioi (a+d) = Ioi a := by
    ext t
    simp only [mem_preimage, mem_Ioi, add_lt_add_iff_right]
  have h := he.setIntegral_map (μ := volume) f (Ioi (a+d))
  rw [map_add_right_eq_self, hs] at h
  exact h.symm

private theorem modeEnvelope_split {f : ℝ → ℝ} {m c : ℝ}
    (hf : Integrable f) (hc : 0 ≤ c) :
    IntegrableOn (modeEnvelope f m c) (Iic (m-c)) ∧
    IntegrableOn (modeEnvelope f m c) (Ioc (m-c) (m+c)) ∧
    IntegrableOn (modeEnvelope f m c) (Ioi (m+c)) := by
  constructor
  · rw [integrableOn_congr_fun (g := fun t => f (t+c)) _ measurableSet_Iic]
    · exact ((measurePreserving_add_right volume c).integrable_comp_of_integrable hf).integrableOn
    · intro t ht
      exact ite_eq_left ht
  constructor
  · rw [integrableOn_congr_fun (g := fun _ => f m) _ measurableSet_Ioc]
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · intro t ht
      have hx : ¬ t ≤ m-c := not_le_of_gt ht.1
      simp [modeEnvelope, hx, ht.2]
  · rw [integrableOn_congr_fun (g := fun t => f (t-c)) _ measurableSet_Ioi]
    · simpa only [sub_eq_add_neg, Function.comp_def] using
        ((measurePreserving_add_right volume (-c)).integrable_comp_of_integrable hf).integrableOn
    · intro t ht
      have hx : ¬ t ≤ m-c := by linarith [mem_Ioi.mp ht]
      simp [modeEnvelope, hx, not_le_of_gt (mem_Ioi.mp ht)]

theorem integrable_modeEnvelope {f : ℝ → ℝ} {m c : ℝ}
    (hf : Integrable f) (hc : 0 ≤ c) : Integrable (modeEnvelope f m c) := by
  obtain ⟨hL,hM,hR⟩ := modeEnvelope_split hf hc (m := m)
  have hh : m-c ≤ m+c := by linarith
  have he : Iic (m-c) ∪ (Ioc (m-c) (m+c) ∪ Ioi (m+c)) = univ := by
    rw [Ioc_union_Ioi_eq_Ioi hh, Iic_union_Ioi]
  simpa [he] using hL.union (hM.union hR)

theorem integral_modeEnvelope {f : ℝ → ℝ} {m c : ℝ}
    (hf : Integrable f) (hc : 0 ≤ c) :
    (∫ t, modeEnvelope f m c t) = (∫ t, f t) + 2*c*f m := by
  obtain ⟨hL,hM,hR⟩ := modeEnvelope_split hf hc (m := m)
  have hMR : Ioc (m-c) (m+c) ∪ Ioi (m+c) = Ioi (m-c) :=
    Ioc_union_Ioi_eq_Ioi (by linarith)
  have H := integral_add_compl (f := modeEnvelope f m c) (s := Iic (m-c))
    measurableSet_Iic (integrable_modeEnvelope hf hc)
  rw [compl_Iic, ← hMR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hM hR] at H
  have h₁ : (∫ t in Iic (m-c), modeEnvelope f m c t) = ∫ t in Iic m, f t := by
    rw [setIntegral_congr_fun (f := modeEnvelope f m c) measurableSet_Iic
      (g := fun t => f (t+c)) (fun _ ht => by simp [modeEnvelope, mem_Iic.mp ht]),
      integral_shift_Iic, sub_add_cancel]
  have h₂ : (∫ t in Ioc (m-c) (m+c), modeEnvelope f m c t) = 2*c*f m := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => f m) (fun t ht => by
      have hx : ¬ t ≤ m-c := not_le_of_gt ht.1
      simp [modeEnvelope, hx, ht.2])]
    simp [Measure.real, Real.volume_Ioc, show (m+c)-(m-c)=2*c by ring,
      hc]
  have h₃ : (∫ t in Ioi (m+c), modeEnvelope f m c t) = ∫ t in Ioi m, f t := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t => f (t-c)) (fun t ht => by
      have hx : ¬ t ≤ m-c := by linarith [mem_Ioi.mp ht]
      simp [modeEnvelope, hx, not_le_of_gt (mem_Ioi.mp ht)])]
    simp [sub_eq_add_neg, integral_shift_Ioi]
  rw [h₁,h₂,h₃] at H
  have U := integral_add_compl (f := f) (s := Iic m) measurableSet_Iic hf
  rw [compl_Iic] at U
  linarith

#print axioms le_modeEnvelope
#print axioms integral_modeEnvelope
end BinomialAngularKL
