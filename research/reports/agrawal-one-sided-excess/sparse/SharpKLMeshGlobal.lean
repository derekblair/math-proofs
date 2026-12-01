import SharpKLUnimodalMesh

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- Cutoff-free version, giving the complementary uniform bound to take in
minimum with the local early/late estimate. -/
theorem weighted_mesh_unimodal_global {g h : ℝ → ℝ} {x : ℕ → ℝ} {c C d : ℝ} (m : ℕ)
    (hc : c ∈ Icc (0:ℝ) 1)
    (hUp : MonotoneOn g (Icc 0 c)) (hDn : AntitoneOn g (Icc c 1))
    (hMono : MonotoneOn h (Icc 0 1)) (hOne : 1≤h 0)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, 0≤g t) (hC : ∀ t ∈ Icc (0:ℝ) 1, g t≤C)
    (hZero : x 0=0) (hMem : ∀ j, x j ∈ Icc (0:ℝ) 1)
    (hStep : ∀ j, x j≤x (j+1)) (hWidth : ∀ j, x (j+1)-x j≤d)
    (hInt : ∀ j, IntervalIntegrable (fun t : ℝ => g (t^2)*h (t^2)) volume
      (sqrt (x j)) (sqrt (x (j+1)))) :
    (∑ j ∈ Finset.range m, (x (j+1)-x j)/sqrt (x (j+1))*(g (x (j+1))*h (x (j+1))))
      ≤ 2*(∫ t in (0:ℝ)..sqrt (x m), g (t^2)*h (t^2)) +
        (2*sqrt d)*((2*h 1-1)*C) := by
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  obtain ⟨V,W,hVM,_,hFlat,hDiff,hV,_⟩ :=
    unimodal_product_mesh_envelopes hc h1 hUp hDn hMono hOne hg hC hC
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0≤h t :=
    (by linarith only [hOne] : 0≤h 0).trans (hMono ⟨le_rfl,by norm_num⟩ ht ht.1)
  have hF (j : ℕ) : 0≤g (x (j+1))*h (x (j+1)) :=
    mul_nonneg (hg _ (hMem _)) (hh _ (hMem _))
  have hM (j : ℕ) (u : ℝ) (hu : u ∈ Icc (x j) (x (j+1))) :
      g (x (j+1))*h (x (j+1))-g u*h u≤
      (V (x (j+1))-V u)+((fun _ : ℝ => (0:ℝ)) (x (j+1))-(fun _ : ℝ => (0:ℝ)) u) := by
    have hu1 : u≤1 := hu.2.trans (hMem (j+1)).2
    have hh := hDiff u ⟨(hMem j).1.trans hu.1,hu1⟩ (x (j+1)) (hMem (j+1)) hu.2
    simpa [hFlat u hu1,hFlat (x (j+1)) (hMem (j+1)).2] using hh
  have hs := weighted_mesh_sum (f:=fun t => g t*h t) (W:=fun _ => 0) (Y:=1)
    m (by norm_num) (fun j => (hMem j).1) hStep hWidth hF hVM (fun _ _ _ => le_rfl)
    (fun _ _ => rfl) hM hInt
  simp only [hZero,sqrt_zero,sub_self,mul_zero,add_zero] at hs
  have ha := (sub_le_sub_right (hVM (hMem m).2) (V 0)).trans hV
  have hVa := mul_le_mul_of_nonneg_left ha (show 0≤2*sqrt d by positivity)
  linarith only [hs,hVa]

#print axioms weighted_mesh_unimodal_global
end SharpKL
