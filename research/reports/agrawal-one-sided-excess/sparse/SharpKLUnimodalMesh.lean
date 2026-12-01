import SharpKLMeshEnvelope

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- A positive right mesh for a unimodal kernel times a monotone weight.
Early and late variation costs remain valid with a cutoff strictly inside
a mesh cell. Square-root coordinates keep the integral nonsingular. -/
theorem weighted_mesh_unimodal_product {g h : ℝ → ℝ} {x : ℕ → ℝ}
    {c Y C₀ C₁ d : ℝ} (m : ℕ)
    (hc : c ∈ Icc (0:ℝ) 1) (hY : Y ∈ Icc (0:ℝ) 1) (hYp : 0<Y) (hd : 0≤d)
    (hUp : MonotoneOn g (Icc 0 c)) (hDn : AntitoneOn g (Icc c 1))
    (hMono : MonotoneOn h (Icc 0 1)) (hOne : 1≤h 0)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0≤g t)
    (hC₀ : ∀ t ∈ Icc (0:ℝ) Y, g t≤C₀)
    (hC₁ : ∀ t ∈ Icc (0:ℝ) 1, g t≤C₁)
    (hZero : x 0=0) (hMem : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hStep : ∀ j, x j≤x (j+1)) (hWidth : ∀ j, x (j+1)-x j≤d)
    (hInt : ∀ j, IntervalIntegrable (fun t : ℝ => g (t^2)*h (t^2)) volume
      (sqrt (x j)) (sqrt (x (j+1)))) :
    (∑ j ∈ Finset.range m, (x (j+1)-x j)/sqrt (x (j+1))*(g (x (j+1))*h (x (j+1))))
      ≤ 2*(∫ t in (0:ℝ)..sqrt (x m), g (t^2)*h (t^2)) +
        (2*sqrt d)*((2*h Y-1)*C₀)+(2*d/sqrt Y)*((2*h 1-1)*C₁) := by
  obtain ⟨V,W,hVM,hWM,hFlat,hDiff,hV,hW⟩ :=
    unimodal_product_mesh_envelopes hc hY hUp hDn hMono hOne hg hC₀ hC₁
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0≤h t :=
    (by linarith only [hOne] : 0≤h 0).trans (hMono ⟨le_rfl,by norm_num⟩ ht ht.1)
  have hF (j : ℕ) : 0≤g (x (j+1))*h (x (j+1)) :=
    mul_nonneg (hg _ (hMem _)) (hh _ (hMem _))
  have hM (j : ℕ) (u : ℝ) (hu : u ∈ Icc (x j) (x (j+1))) :
      g (x (j+1))*h (x (j+1))-g u*h u≤
      (V (x (j+1))-V u)+(W (x (j+1))-W u) :=
    hDiff u ⟨(hMem j).1.trans hu.1,hu.2.trans (hMem (j+1)).2⟩
      (x (j+1)) (hMem (j+1)) hu.2
  have hs := weighted_mesh_sum (f:=fun t => g t*h t) m hYp (fun j => (hMem j).1)
    hStep hWidth hF hVM hWM hFlat hM hInt
  rw [hZero,Real.sqrt_zero] at hs
  have ha := (sub_le_sub_right (hVM (hMem m).2) (V 0)).trans hV
  have hb := (sub_le_sub_right (hWM (hMem m).2) (W 0)).trans hW
  have hVa := mul_le_mul_of_nonneg_left ha (show 0≤2*sqrt d by positivity)
  have hWa := mul_le_mul_of_nonneg_left hb (show 0≤2*d/sqrt Y by positivity)
  linarith only [hs,hVa,hWa]

#print axioms weighted_mesh_unimodal_product
end SharpKL
