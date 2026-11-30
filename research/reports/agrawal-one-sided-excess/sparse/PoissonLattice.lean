import Mathlib

namespace AgrawalPoissonLattice
open MeasureTheory Set

theorem lattice_gain {f g : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hg : Monotone g)
    (hfg : ∀ {x y}, x ≤ y → f y - f x ≤ g y - g x) (N : ℕ) :
    (∑ k ∈ Finset.range N, f ((k:ℝ)+1)) ≤ (∫ x in (0:ℝ)..(N:ℝ), f x) + g N - g 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    let d : ℝ := g ((n:ℝ)+1)-g n
    have he : (n:ℝ) ≤ (n:ℝ)+1 := by linarith
    have hpt (x : ℝ) (hx : x ∈ Icc (n:ℝ) ((n:ℝ)+1)) :
        f ((n:ℝ)+1) ≤ f x + d := by
      have := hfg hx.2
      have := hg hx.1
      dsimp [d]
      linarith
    have hmono := intervalIntegral.integral_mono_on he
      (intervalIntegrable_const (c := f ((n:ℝ)+1)))
      ((hf n ((n:ℝ)+1)).add (intervalIntegrable_const (c := d))) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add
      (hf n ((n:ℝ)+1)) intervalIntegrable_const, intervalIntegral.integral_const,
      show ((n:ℝ)+1-(n:ℝ)) = 1 by ring, one_smul, one_smul] at hmono
    rw [Nat.cast_succ, Finset.sum_range_succ,
      ← intervalIntegral.integral_add_adjacent_intervals (hf 0 n) (hf n ((n:ℝ)+1))]
    dsimp [d] at hmono
    linarith

theorem weighted_unimodal_lattice {w h : ℝ → ℝ} {B W c : ℝ}
    (hw : Antitone w) (hw₀ : ∀ x, 0 ≤ w x) (hwB : ∀ x, w x ≤ W)
    (hh₀ : ∀ x, 0 ≤ h x) (hhB : ∀ x, h x ≤ B)
    (hinc : MonotoneOn h (Iic c)) (hdec : AntitoneOn h (Ici c))
    (hf : ∀ a b, IntervalIntegrable (fun x => w x*h x) volume a b) (N : ℕ) :
    (∑ k ∈ Finset.range N, w ((k:ℝ)+1)*h ((k:ℝ)+1)) ≤
      (∫ x in (0:ℝ)..(N:ℝ), w x*h x) + W*B := by
  let M : ℝ → ℝ := fun x => h (min x c)
  have hm : Monotone M := by
    intro x y hxy
    change h (min x c) ≤ h (min y c)
    exact hinc (Set.mem_Iic.mpr (min_le_right x c)) (Set.mem_Iic.mpr (min_le_right y c))
      (min_le_min_right _ hxy)
  have hdiff {x y : ℝ} (hxy : x ≤ y) : h y-h x ≤ M y-M x := by
    by_cases hy : y ≤ c
    · simp [M, min_eq_left hy, min_eq_left (hxy.trans hy)]
    · have hcy : c ≤ y := (le_of_not_ge hy)
      by_cases hx : x ≤ c
      · have hh := hdec (show c ∈ Ici c by simp) (show y ∈ Ici c from hcy) hcy
        simp only [M, min_eq_right hcy, min_eq_left hx]
        linarith
      · have hcx : c ≤ x := le_of_not_ge hx
        have hh := hdec (show x ∈ Ici c from hcx) (show y ∈ Ici c from hcy) hxy
        simp only [M, min_eq_right hcy, min_eq_right hcx, sub_self]
        linarith
  have hW : 0 ≤ W := (hw₀ 0).trans (hwB 0)
  have hg : Monotone (fun x => W*M x) :=
    fun _ _ hxy => mul_le_mul_of_nonneg_left (hm hxy) hW
  have hd {x y : ℝ} (hxy : x ≤ y) :
      w y*h y - w x*h x ≤ W*M y-W*M x := by
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw hxy)) (hh₀ x)
    have ha := mul_le_mul_of_nonneg_left (hdiff hxy) (hw₀ y)
    have hb := mul_le_mul_of_nonneg_right (hwB y) (sub_nonneg.mpr (hm hxy))
    calc
      w y*h y - w x*h x = w y*(h y-h x)+(w y-w x)*h x := by ring
      _ ≤ w y*(h y-h x) := by linarith
      _ ≤ w y*(M y-M x) := ha
      _ ≤ W*(M y-M x) := hb
      _ = W*M y-W*M x := by ring
  have H := lattice_gain hf hg (fun {_ _} hxy => hd hxy) N
  have h₁ := mul_le_mul_of_nonneg_left (hhB (min (N:ℝ) c)) hW
  have h₀ := mul_nonneg hW (hh₀ (min 0 c))
  dsimp [M] at H
  linarith

#print axioms lattice_gain
#print axioms weighted_unimodal_lattice
end AgrawalPoissonLattice
