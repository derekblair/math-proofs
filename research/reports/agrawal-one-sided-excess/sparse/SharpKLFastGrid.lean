import SharpKLExpGrid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpKL
open Real SharpKL.Cover

def expBinaryGrid48 (j : Nat) : Nat → Nat
  | 0 => gridScale48
  | fuel+1 =>
      let x := expBinaryGrid48 (j/2) fuel
      let y := ceilDiv (x*x) gridScale48
      if j%2=0 then y else ceilDiv (y*gridStep48) gridScale48

theorem expBinaryGrid48_sound {j fuel : Nat} (hj : j<2^fuel) :
    exp (-(j:ℝ)/1024) ≤ (expBinaryGrid48 j fuel:ℝ)/(gridScale48:ℝ) := by
  induction fuel generalizing j with
  | zero =>
      have h : j=0 := by norm_num at hj; omega
      subst j
      norm_num [expBinaryGrid48,gridScale48]
  | succ f ih =>
      have hk : j/2<2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by
        simpa [pow_succ] using hj)
      let k := j/2
      let x := expBinaryGrid48 k f
      let y := ceilDiv (x*x) gridScale48
      have hx : exp (-(k:ℝ)/1024) ≤ (x:ℝ)/(gridScale48:ℝ) := ih hk
      have hb : exp (-(k:ℝ)/1024)*exp (-(k:ℝ)/1024) ≤ (y:ℝ)/(gridScale48:ℝ) :=
        product_round_upper (exp_pos _).le (exp_pos _).le x x gridScale48 (by decide) hx hx
      have hstep : exp (-(1/1024:ℝ)) ≤ (gridStep48:ℝ)/(gridScale48:ℝ) := by
        convert exp_grid_step48 using 1 <;> norm_num [gridScale48,gridStep48]
      by_cases h : j%2=0
      · have hct : (j:ℝ) = 2*(k:ℝ) := by exact_mod_cast (show j=2*k by dsimp [k]; omega)
        have hY : expBinaryGrid48 j (f+1)=y := by simp [expBinaryGrid48,h,k,x,y]
        rw [hY,hct,show -(2*(k:ℝ))/1024 = -(k:ℝ)/1024 + -(k:ℝ)/1024 by ring,exp_add]
        exact hb
      · have hct : (j:ℝ) = 2*(k:ℝ)+1 := by exact_mod_cast (show j=2*k+1 by dsimp [k]; omega)
        have hY : expBinaryGrid48 j (f+1) = ceilDiv (y*gridStep48) gridScale48 := by
          simp [expBinaryGrid48,h,k,x,y]
        rw [hY,hct,show -(2*(k:ℝ)+1)/1024 =
          (-(k:ℝ)/1024 + -(k:ℝ)/1024) + -(1/1024:ℝ) by ring, exp_add, exp_add]
        exact product_round_upper (by positivity) (exp_pos _).le y gridStep48 gridScale48 (by decide) hb hstep

def kernelFastGrid18 (j : Nat) : Nat :=
  ceilDiv (j * expBinaryGrid48 j 16 * capScale18) (1024 * gridScale48)

theorem kernelFastGrid18_sound {j : Nat} (hj : j≤32768) :
    kernel ((j:ℝ)/1024) ≤ (kernelFastGrid18 j:ℝ)/(capScale18:ℝ) := by
  have hden : 0 < (1024:ℝ)*(gridScale48:ℝ) := by norm_num [gridScale48]
  have hs : 0 < (capScale18:ℝ) := by norm_num [capScale18]
  have hInt := le_ceilDiv_mul (j * expBinaryGrid48 j 16 * capScale18)
    (1024 * gridScale48) (by decide)
  have hr : (j:ℝ)*(expBinaryGrid48 j 16:ℝ)*(capScale18:ℝ) ≤
      (kernelFastGrid18 j:ℝ)*(1024 * (gridScale48:ℝ)) := by
    unfold kernelFastGrid18
    exact_mod_cast hInt
  unfold kernel
  change (j:ℝ)/1024 * exp (-((j:ℝ)/1024)) ≤ _
  rw [← neg_div]
  have hsmall : j<2^16 := by norm_num; omega
  calc
    _ ≤ ((j:ℝ)/1024)*((expBinaryGrid48 j 16:ℝ)/(gridScale48:ℝ)) :=
      mul_le_mul_of_nonneg_left (expBinaryGrid48_sound hsmall) (by positivity)
    _ ≤ _ := by
      rw [div_mul_div_comm]
      exact (div_le_div_iff₀ hden hs).2 hr

#print axioms expBinaryGrid48_sound
#print axioms kernelFastGrid18_sound
end SharpKL
