import SharpKLTinyGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpKL
open Real Set MeasureTheory
open scoped BigOperators

private theorem root_gap_mul {l r : ℝ} (hl : 0≤l) (hr : 0≤r) :
    (sqrt r-sqrt l)*(sqrt r+sqrt l)=r-l := by
  nlinarith only [sq_sqrt hl,sq_sqrt hr]

private theorem root_gap_le {l r d : ℝ} (hl : 0≤l) (hlr : l≤r) (hd : r-l≤d) :
    sqrt r-sqrt l≤sqrt d := by
  have h0 : 0≤sqrt r-sqrt l := sub_nonneg.mpr (sqrt_le_sqrt hlr)
  have h1 : sqrt r-sqrt l≤sqrt r+sqrt l := by linarith [sqrt_nonneg l]
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  rw [root_gap_mul hl (hl.trans hlr)] at h2
  apply nonneg_le_nonneg_of_sq_le_sq (sqrt_nonneg _)
  rw [←pow_two (sqrt _),sq_sqrt ((sub_nonneg.mpr hlr).trans hd)]
  exact h2.trans hd

private theorem mesh_cell_weight {l r : ℝ} (hl : 0≤l) (hlr : l≤r) :
    (r-l)/sqrt r≤2*(sqrt r-sqrt l) := by
  rcases (hl.trans hlr).eq_or_lt with he|hr
  · have hl0 : l=0 := by linarith only [hl,hlr,he]
    simp [hl0,←he]
  have hz : 0<sqrt r := sqrt_pos.mpr hr
  have hA : 0≤sqrt r-sqrt l := sub_nonneg.mpr (sqrt_le_sqrt hlr)
  have hB : sqrt r+sqrt l≤2*sqrt r := by linarith only [sqrt_le_sqrt hlr]
  apply (div_le_iff₀ hz).2
  have he := mul_le_mul_of_nonneg_left hB hA
  rw [root_gap_mul hl hr.le] at he
  linarith only [he]

private theorem mesh_late_weight {l r d Y : ℝ}
    (hl : 0≤l) (hlr : l≤r) (hd : r-l≤d) (hY : 0<Y) (hYr : Y≤r) :
    2*(sqrt r-sqrt l)≤2*d/sqrt Y := by
  have hY0 : 0<sqrt Y := sqrt_pos.mpr hY
  have hgap : 0≤sqrt r-sqrt l := sub_nonneg.mpr (sqrt_le_sqrt hlr)
  have hc : sqrt Y≤sqrt r+sqrt l := by linarith only [sqrt_le_sqrt hYr,sqrt_nonneg l]
  have hB := mul_le_mul_of_nonneg_left hc hgap
  rw [root_gap_mul hl (hl.trans hlr)] at hB
  apply (le_div_iff₀ hY0).2
  linarith only [hB,hd]

/-- A weighted cell with at most two monotone increment allowances. A late
allowance constant below Y incurs the small nonsingular coefficient even
when the cell crosses Y. No variation measures are needed. -/
theorem weighted_mesh_cell {f V W : ℝ → ℝ} {l r d Y : ℝ}
    (hl : 0≤l) (hlr : l≤r) (hd : r-l≤d) (hY : 0<Y) (hf : 0≤f r)
    (hmV : Monotone V) (hmW : Monotone W) (hWflat : ∀ u≤Y, W u=W Y)
    (hInc : ∀ u ∈ Icc l r, f r-f u≤(V r-V u)+(W r-W u))
    (hInt : IntervalIntegrable (fun t : ℝ => f (t^2)) volume (sqrt l) (sqrt r)) :
    (r-l)/sqrt r*f r ≤ 2*(∫ t in sqrt l..sqrt r, f (t^2)) +
      (2*sqrt d)*(V r-V l)+(2*d/sqrt Y)*(W r-W l) := by
  let v := V r-V l
  let w := W r-W l
  let b := 2*(sqrt r-sqrt l)
  have hv : 0≤v := sub_nonneg.mpr (hmV hlr)
  have hw : 0≤w := sub_nonneg.mpr (hmW hlr)
  have hsr : sqrt l≤sqrt r := sqrt_le_sqrt hlr
  have hJ : (∫ _t in sqrt l..sqrt r, f r-v-w) ≤ ∫ t in sqrt l..sqrt r, f (t^2) := by
    apply intervalIntegral.integral_mono_on hsr
      (continuous_const.intervalIntegrable (sqrt l) (sqrt r)) hInt
    intro t ht
    have ht0 : 0≤t := (sqrt_nonneg l).trans ht.1
    have hLo : l≤t^2 := by
      rw [←sq_sqrt hl]
      exact pow_le_pow_left₀ (sqrt_nonneg l) ht.1 2
    have hHi : t^2≤r := by
      rw [←sq_sqrt (hl.trans hlr)]
      exact pow_le_pow_left₀ ht0 ht.2 2
    have hI := hInc (t^2) ⟨hLo,hHi⟩
    dsimp [v,w]
    linarith only [hI,hmV hLo,hmW hLo]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hJ
  have hb1 : b*v≤(2*sqrt d)*v := by
    apply mul_le_mul_of_nonneg_right _ hv
    dsimp [b]
    linarith only [root_gap_le hl hlr hd]
  have hb2 : b*w≤(2*d/sqrt Y)*w := by
    by_cases h : Y≤r
    · exact mul_le_mul_of_nonneg_right (mesh_late_weight hl hlr hd hY h) hw
    · have hR := le_of_not_ge h
      have hz : w=0 := by
        dsimp [w]
        rw [hWflat r hR,hWflat l (hlr.trans hR),sub_self]
      simp [hz]
  calc
    _ ≤ b*f r := mul_le_mul_of_nonneg_right (mesh_cell_weight hl hlr) hf
    _ = 2*((sqrt r-sqrt l)*(f r-v-w))+b*v+b*w := by dsimp [b]; ring
    _ ≤ _ := by linarith only [hJ,hb1,hb2]

/-- The right-endpoint rule telescopes across any finite sequence of cells
whose widths are bounded by a single d, with a cutoff at arbitrary Y. -/
theorem weighted_mesh_sum {f V W : ℝ → ℝ} {x : ℕ → ℝ} {d Y : ℝ} (m : ℕ)
    (hY : 0<Y) (hNonneg : ∀ j, 0≤x j)
    (hStep : ∀ j, x j≤x (j+1))
    (hWidth : ∀ j, x (j+1)-x j≤d)
    (hf : ∀ j, 0≤f (x (j+1)))
    (hmV : Monotone V) (hmW : Monotone W) (hWflat : ∀ u≤Y, W u=W Y)
    (hInc : ∀ j u, u ∈ Icc (x j) (x (j+1)) →
      f (x (j+1))-f u≤(V (x (j+1))-V u)+(W (x (j+1))-W u))
    (hInt : ∀ j, IntervalIntegrable (fun t : ℝ => f (t^2)) volume
      (sqrt (x j)) (sqrt (x (j+1)))) :
    (∑ j ∈ Finset.range m, (x (j+1)-x j)/sqrt (x (j+1))*f (x (j+1)))
      ≤ 2*(∫ t in sqrt (x 0)..sqrt (x m), f (t^2)) +
        (2*sqrt d)*(V (x m)-V (x 0))+(2*d/sqrt Y)*(W (x m)-W (x 0)) := by
  have hIn (j : ℕ) : IntervalIntegrable (fun t : ℝ => f (t^2)) volume
      (sqrt (x 0)) (sqrt (x j)) := by
    induction j with
    | zero => simp
    | succ j ih => exact ih.trans (hInt j)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals (hIn m) (hInt m)]
    have hC := weighted_mesh_cell (hNonneg m) (hStep m) (hWidth m) hY (hf m)
      hmV hmW hWflat (hInc m) (hInt m)
    linarith only [ih,hC]

#print axioms weighted_mesh_cell
#print axioms weighted_mesh_sum
end SharpKL
