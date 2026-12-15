import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cavalieri's principle: slicing by the hyperplanes `x₀ = s`

Cavalieri's principle in `ℝⁿ⁺¹ = Fin (n + 1) → ℝ`: the volume of a measurable set `S` is the
integral over `s ∈ ℝ` of the `n`-dimensional volumes of its slices
`S_s = {x ∈ ℝⁿ | (s, x) ∈ S}` (`volume_eq_lintegral_volume_slice`), and `s ↦ vol(S_s)` is
measurable (`measurable_volume_slice`). Here `(s, x)` is `Fin.cons s x`.

`MeasurableEquiv.piFinSuccAbove` with `i = 0` identifies `ℝⁿ⁺¹` with `ℝ × ℝⁿ` and preserves
volume (`volume_preserving_piFinSuccAbove`), and the volume of `ℝ × ℝⁿ` is the product measure,
so this is Tonelli's theorem (`Measure.prod_apply`).
-/

namespace PosetSharedMiddle

open MeasureTheory Set

/-- **Cavalieri's principle**: `vol(S) = ∫ vol({x | (s, x) ∈ S}) ds` for measurable
`S ⊆ ℝⁿ⁺¹`. -/
theorem volume_eq_lintegral_volume_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ s, volume {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he_def
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    simp [he_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  calc volume S = volume (e ⁻¹' (e.symm ⁻¹' S)) := by
        congr 1; ext x; simp
    _ = volume (e.symm ⁻¹' S) := he.measure_preimage_equiv _
    _ = ∫⁻ s, volume (Prod.mk s ⁻¹' (e.symm ⁻¹' S)) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hS']
    _ = _ := by
        congr 1; ext s; congr 1; ext x; simp [he_symm]

/-- The volumes of the slices `{x | (s, x) ∈ S}` of a measurable set depend measurably on `s`. -/
theorem measurable_volume_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    Measurable fun s => volume {x : Fin n → ℝ | (Fin.cons s x : Fin (n + 1) → ℝ) ∈ S} := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with he_def
  have he_symm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p => by
    simp [he_def, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have := measurable_measure_prodMk_left (ν := (volume : Measure (Fin n → ℝ)))
    (e.symm.measurable hS)
  convert this using 3 with s
  ext x; simp [he_symm]

end PosetSharedMiddle
