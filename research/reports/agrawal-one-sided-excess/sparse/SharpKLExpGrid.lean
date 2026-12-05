import SharpKLBoxCover
import SharpKLKernelBands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpKL
open Real
open SharpKL.Cover

def gridScale48 : Nat := 2^48
def gridStep48 : Nat := 281200233021440

def expGrid48 : Nat → Nat
  | 0 => gridScale48
  | j+1 => ceilDiv (expGrid48 j * gridStep48) gridScale48

theorem expGrid48_sound (j : Nat) :
    exp (-(j:ℝ)/1024) ≤ (expGrid48 j:ℝ)/(gridScale48:ℝ) := by
  induction j with
  | zero => norm_num [expGrid48,gridScale48]
  | succ j ih =>
      rw [Nat.cast_succ, show -((j:ℝ)+1)/1024 = -(j:ℝ)/1024 + -(1/1024:ℝ) by ring,
        exp_add]
      have hstep : exp (-(1/1024:ℝ)) ≤ (gridStep48:ℝ)/(gridScale48:ℝ) := by
        convert exp_grid_step48 using 1 <;> norm_num [gridScale48,gridStep48]
      exact product_round_upper (exp_pos _).le (exp_pos _).le
        (expGrid48 j) gridStep48 gridScale48 (by decide) ih hstep

def capScale18 : Nat := 2^18
def kernelGrid18 (j : Nat) : Nat :=
  ceilDiv (j * expGrid48 j * capScale18) (1024 * gridScale48)

theorem kernelGrid18_sound (j : Nat) :
    kernel ((j:ℝ)/1024) ≤ (kernelGrid18 j:ℝ)/(capScale18:ℝ) := by
  have hden : 0 < (1024:ℝ)*(gridScale48:ℝ) := by norm_num [gridScale48]
  have hs : 0 < (capScale18:ℝ) := by norm_num [capScale18]
  have hInt := le_ceilDiv_mul (j * expGrid48 j * capScale18)
    (1024 * gridScale48) (by decide)
  have hr : (j:ℝ)*(expGrid48 j:ℝ)*(capScale18:ℝ) ≤
      (kernelGrid18 j:ℝ)*(1024 * (gridScale48:ℝ)) := by
    unfold kernelGrid18
    exact_mod_cast hInt
  unfold kernel
  change (j:ℝ)/1024 * exp (-((j:ℝ)/1024)) ≤ _
  rw [← neg_div]
  calc
    _ ≤ ((j:ℝ)/1024)*((expGrid48 j:ℝ)/(gridScale48:ℝ)) :=
      mul_le_mul_of_nonneg_left (expGrid48_sound j) (by positivity)
    _ ≤ _ := by
      rw [div_mul_div_comm]
      exact (div_le_div_iff₀ hden hs).2 hr

def kernelPeak18 : Nat := ceilDiv (1000*capScale18) 2718

theorem kernelPeak18_sound (x : ℝ) : kernel x ≤ (kernelPeak18:ℝ)/(capScale18:ℝ) := by
  have h : (2718:ℝ)/1000 < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hy : exp (-1:ℝ) ≤ (1000:ℝ)/2718 := by
    rw [exp_neg]
    have hu : (0:ℝ) < exp 1 := exp_pos _
    rw [inv_eq_one_div, div_le_div_iff₀ hu (by norm_num : (0:ℝ)<2718)]
    linarith
  have hs : 0 < (capScale18:ℝ) := by norm_num [capScale18]
  have hInt := le_ceilDiv_mul (1000*capScale18) 2718 (by decide)
  have hR : (1000:ℝ)*(capScale18:ℝ) ≤ (kernelPeak18:ℝ)*2718 := by
    unfold kernelPeak18
    exact_mod_cast hInt
  exact (kernel_peak x).trans (hy.trans ((div_le_div_iff₀ (by norm_num) hs).2 hR))

#print axioms expGrid48_sound
#print axioms kernelGrid18_sound
#print axioms kernelPeak18_sound
end SharpKL
