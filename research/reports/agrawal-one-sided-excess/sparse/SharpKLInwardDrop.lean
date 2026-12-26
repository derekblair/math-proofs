import SharpKLLeftMesh

namespace SharpKL
open Set

theorem valley_drop_envelope {h : ℝ → ℝ} {c H : ℝ}
    (hD : AntitoneOn h (Iic c)) (hU : MonotoneOn h (Ici c))
    (h0 : ∀ x, 0≤h x) (hH : ∀ x, h x≤H) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → h x-h y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤H) := by
  let V : ℝ → ℝ := fun x => H-h (min c x)
  refine ⟨V,?_,?_,?_,?_⟩
  · intro x y hxy
    apply sub_le_sub_left
    exact hD (mem_Iic.mpr (min_le_left _ _)) (mem_Iic.mpr (min_le_left _ _)) (min_le_min le_rfl hxy)
  · intro x y hxy
    by_cases hy : y≤c
    · dsimp [V]
      rw [min_eq_right (hxy.trans hy),min_eq_right hy]
      ring_nf
      rfl
    · have hcy : c≤y := le_of_not_ge hy
      by_cases hx : x≤c
      · have hh := hU (mem_Ici.mpr le_rfl) (mem_Ici.mpr hcy) hcy
        dsimp [V]
        rw [min_eq_right hx,min_eq_left hcy]
        linarith only [hh]
      · have hcx : c≤x := le_of_not_ge hx
        have hh := hU (mem_Ici.mpr hcx) (mem_Ici.mpr hcy) hxy
        dsimp [V]
        rw [min_eq_left hcx,min_eq_left hcy]
        linarith only [hh]
  · intro x
    exact sub_nonneg.mpr (hH _)
  · intro x
    exact sub_le_self _ (h0 _)

theorem peak_drop_envelope {g : ℝ → ℝ} {c C : ℝ}
    (hU : MonotoneOn g (Iic c)) (hD : AntitoneOn g (Ici c))
    (h0 : ∀ x, 0≤g x) (hC : ∀ x, g x≤C) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → g x-g y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤C) := by
  let V : ℝ → ℝ := fun x => g c-g (max c x)
  refine ⟨V,?_,?_,?_,?_⟩
  · intro x y hxy
    apply sub_le_sub_left
    exact hD (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl hxy)
  · intro x y hxy
    by_cases hy : y≤c
    · have hx := hxy.trans hy
      have h := hU (mem_Iic.mpr hx) (mem_Iic.mpr hy) hxy
      dsimp [V]
      rw [max_eq_left hx,max_eq_left hy]
      linarith only [h]
    · have hcy : c≤y := le_of_not_ge hy
      by_cases hx : x≤c
      · have h := hU (mem_Iic.mpr hx) (mem_Iic.mpr le_rfl) hx
        dsimp [V]
        rw [max_eq_left hx,max_eq_right hcy]
        linarith only [h]
      · dsimp [V]
        rw [max_eq_right (le_of_not_ge hx),max_eq_right hcy]
        ring_nf
        rfl
  · intro x
    exact sub_nonneg.mpr (hD (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_left _ _)) (le_max_left _ _))
  · intro x
    exact (sub_le_self _ (h0 _)).trans (hC _)

theorem combined_drop_envelope {g h G H : ℝ → ℝ} {Cg Ch Dg Dh : ℝ}
    (hg : ∀ x, g x∈Icc (0:ℝ) Cg) (hh : ∀ x, h x∈Icc (0:ℝ) Ch)
    (hG : Monotone G) (hH : Monotone H)
    (hGb : ∀ x, G x∈Icc (0:ℝ) Dg) (hHb : ∀ x, H x∈Icc (0:ℝ) Dh)
    (hGd : ∀ x y : ℝ, x≤y → g x-g y≤G y-G x)
    (hHd : ∀ x y : ℝ, x≤y → h x-h y≤H y-H x) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      (∀ x y : ℝ, x≤y → g x*h x-g y*h y≤V y-V x) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤Ch*Dg+Cg*Dh) := by
  let V : ℝ → ℝ := fun x => Ch*G x+Cg*H x
  have hg0 := (hg 0).1.trans (hg 0).2
  have hh0 := (hh 0).1.trans (hh 0).2
  refine ⟨V,?_,?_,?_,?_⟩
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hG hxy) hh0)
      (mul_le_mul_of_nonneg_left (hH hxy) hg0)
  · intro x y hxy
    have hgD := (mul_le_mul_of_nonneg_right (hGd x y hxy) (hh x).1).trans
      (mul_le_mul_of_nonneg_left (hh x).2 (sub_nonneg.mpr (hG hxy)))
    have hhD := (mul_le_mul_of_nonneg_right (hHd x y hxy) (hg y).1).trans
      (mul_le_mul_of_nonneg_left (hg y).2 (sub_nonneg.mpr (hH hxy)))
    dsimp [V]
    nlinarith only [hgD,hhD]
  · intro x
    exact add_nonneg (mul_nonneg hh0 (hGb x).1) (mul_nonneg hg0 (hHb x).1)
  · intro x
    exact add_le_add (mul_le_mul_of_nonneg_left (hGb x).2 hh0)
      (mul_le_mul_of_nonneg_left (hHb x).2 hg0)

#print axioms combined_drop_envelope
end SharpKL
