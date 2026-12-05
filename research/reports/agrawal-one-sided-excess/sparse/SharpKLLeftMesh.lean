import SharpKLUniformMesh

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

/-- Left-endpoint rule with a monotone bound on drops. It permits fractional
endpoint clipping by comparing only the finite cells that are present. -/
theorem unweighted_left_mesh {f V : ℝ → ℝ} {x : ℕ → ℝ} {d : ℝ} (m : ℕ)
    (hd : 0≤d) (hx : ∀ j, x (j+1)-x j=d) (hc : Continuous f)
    (hV : Monotone V)
    (hDrop : ∀ s t : ℝ, s≤t → f s-f t≤V t-V s) :
    (∑ j ∈ Finset.range m, d*f (x j)) ≤
      (∫ t in x 0..x m, f t)+d*(V (x m)-V (x 0)) := by
  have hCell (j : ℕ) : d*f (x j) ≤
      (∫ t in x j..x (j+1), f t)+d*(V (x (j+1))-V (x j)) := by
    have hStep : x j≤x (j+1) := sub_nonneg.mp ((hx j).ge.trans' hd)
    have hm : (∫ _t in x j..x (j+1), f (x j)-(V (x (j+1))-V (x j))) ≤
        (∫ t in x j..x (j+1),f t) := by
      apply intervalIntegral.integral_mono_on hStep
        (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      intro t ht
      linarith only [hDrop (x j) t ht.1,hV ht.2]
    rw [intervalIntegral.integral_const,smul_eq_mul,hx j] at hm
    linarith only [hm]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (x 0) (x m)) (hc.intervalIntegrable (x m) (x (m+1)))]
      linarith only [ih,hCell m]

/-- A globally unimodal bounded nonnegative kernel times a nonnegative
antitone weight has an explicit budget on its negative increments. -/
theorem product_drop_envelope {g h : ℝ → ℝ} {c C H : ℝ}
    (hU : MonotoneOn g (Iic c)) (hD : AntitoneOn g (Ici c)) (hh : Antitone h)
    (hg0 : ∀ x, 0≤g x) (hgC : ∀ x, g x≤C) (hh0 : ∀ x, 0≤h x) (hhH : ∀ x, h x≤H) :
    ∃ V : ℝ → ℝ, Monotone V ∧ (∀ s t : ℝ, s≤t → g s*h s-g t*h t≤V t-V s) ∧
      (∀ x, 0≤V x) ∧ (∀ x, V x≤2*H*C) := by
  let G : ℝ → ℝ := fun x => g c-g (max c x)
  let V : ℝ → ℝ := fun x => C*(H-h x)+H*G x
  have hC : 0≤C := (hg0 c).trans (hgC c)
  have hH : 0≤H := (hh0 c).trans (hhH c)
  have hGM : Monotone G := by
    intro s t hst
    exact sub_le_sub_left (hD (mem_Ici.mpr (le_max_left c s))
      (mem_Ici.mpr (le_max_left c t)) (max_le_max le_rfl hst)) _
  have hG0 (x : ℝ) : 0≤G x :=
    sub_nonneg.mpr (hD (mem_Ici.mpr (le_refl c)) (mem_Ici.mpr (le_max_left c x)) (le_max_left _ _))
  have hGC (x : ℝ) : G x≤C := by
    dsimp [G]
    linarith only [hg0 (max c x),hgC c]
  have hGdrop (s t : ℝ) (hst : s≤t) : g s-g t≤G t-G s := by
    by_cases ht : t≤c
    · have hsc := hst.trans ht
      have h := hU hsc ht hst
      dsimp [G]
      rw [max_eq_left hsc,max_eq_left ht]
      linarith only [h]
    · have hct : c≤t := le_of_not_ge ht
      by_cases hs : s≤c
      · have h := hU hs (mem_Iic.mpr (le_refl c)) hs
        dsimp [G]
        rw [max_eq_left hs,max_eq_right hct]
        linarith only [h]
      · have hcs : c≤s := le_of_not_ge hs
        dsimp [G]
        rw [max_eq_right hcs,max_eq_right hct]
        ring_nf
        rfl
  refine ⟨V,?_,?_,?_,?_⟩
  · intro s t hst
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (hh hst) H) hC)
      (mul_le_mul_of_nonneg_left (hGM hst) hH)
  · intro s t hst
    have hA := (mul_le_mul_of_nonneg_right (hGdrop s t hst) (hh0 s)).trans
      (mul_le_mul_of_nonneg_left (hhH s) (sub_nonneg.mpr (hGM hst)))
    have hB := mul_le_mul_of_nonneg_right (hgC t) (sub_nonneg.mpr (hh hst))
    dsimp [V]
    linarith only [hA,hB]
  · intro x
    exact add_nonneg (mul_nonneg hC (sub_nonneg.mpr (hhH x))) (mul_nonneg hH (hG0 x))
  · intro x
    have hA := mul_le_mul_of_nonneg_left (sub_le_self H (hh0 x)) hC
    have hB := mul_le_mul_of_nonneg_left (hGC x) hH
    dsimp [V]
    linarith only [hA,hB]

#print axioms unweighted_left_mesh
#print axioms product_drop_envelope
end SharpKL
