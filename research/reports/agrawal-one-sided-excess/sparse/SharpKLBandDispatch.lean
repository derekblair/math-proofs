import SharpKLFastGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpKL
open SharpKL.Cover

def bandScale35 : Nat := 2^35
def bandUnit25 : Nat := 2^25

def floorCap32 (L : Nat) : Nat := min 32768 (L/bandUnit25)

def bandCap18 (L U : Nat) : Nat :=
  if bandScale35 ≤ L then kernelFastGrid18 (floorCap32 L)
  else if U ≤ bandScale35 then kernelFastGrid18 (ceilDiv U bandUnit25)
  else kernelPeak18

theorem ceilDiv_le_of_le_mul {x d k : Nat} (hd : 0 < d) (hx : x ≤ k*d) :
    ceilDiv x d ≤ k := by
  have hq' : x/d < k+1 := (Nat.div_lt_iff_lt_mul hd).2 (by
    rw [Nat.add_mul,Nat.one_mul]
    omega)
  by_cases hm : x % d = 0
  · simp only [ceilDiv,hm,ite_true,Nat.add_zero]
    omega
  · have hq : x/d < k := by
      by_contra hn
      have e : x/d = k := by omega
      have h := Nat.mod_add_div x d
      rw [e,Nat.mul_comm d k] at h
      omega
    simp only [ceilDiv,hm,ite_false]
    omega

private theorem grid_real_le_of_int {j L : Nat} (h : j*bandUnit25 ≤ L) :
    (j:ℝ)/1024 ≤ (L:ℝ)/(bandScale35:ℝ) := by
  have hR : (j:ℝ)*(bandUnit25:ℝ) ≤ L := by exact_mod_cast h
  apply (div_le_div_iff₀ (by norm_num) (by norm_num [bandScale35])).2
  norm_num [bandUnit25,bandScale35] at hR ⊢
  linarith only [hR]

private theorem grid_real_ge_of_int {j U : Nat} (h : U ≤ j*bandUnit25) :
    (U:ℝ)/(bandScale35:ℝ) ≤ (j:ℝ)/1024 := by
  have hR : (U:ℝ) ≤ (j:ℝ)*(bandUnit25:ℝ) := by exact_mod_cast h
  apply (div_le_div_iff₀ (by norm_num [bandScale35]) (by norm_num)).2
  norm_num [bandUnit25,bandScale35] at hR ⊢
  linarith only [hR]

theorem bandCap18_sound {z : ℝ} {L U : Nat}
    (hL : (L:ℝ)/(bandScale35:ℝ) ≤ z) (hU : z ≤ (U:ℝ)/(bandScale35:ℝ)) :
    kernel z ≤ (bandCap18 L U:ℝ)/(capScale18:ℝ) := by
  unfold bandCap18
  by_cases ha : bandScale35 ≤ L
  · rw [if_pos ha]
    have hfl : 1024 ≤ L/bandUnit25 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < bandUnit25)).2
        (by convert ha using 1 <;> decide)
    have hM : 1024 ≤ floorCap32 L := le_min (by decide) hfl
    have hMul : floorCap32 L * bandUnit25 ≤ L :=
      (Nat.mul_le_mul_right _ (min_le_right 32768 (L/bandUnit25))).trans
        (Nat.div_mul_le_self _ _)
    have h1 : (1:ℝ) ≤ (floorCap32 L:ℝ)/1024 := by
      apply (le_div_iff₀ (by norm_num)).2
      norm_num
      exact_mod_cast hM
    exact kernel_right_band ((grid_real_le_of_int hMul).trans hL) h1
      (kernelFastGrid18_sound (show floorCap32 L≤32768 from min_le_left _ _))
  · rw [if_neg ha]
    by_cases hb : U ≤ bandScale35
    · rw [if_pos hb]
      have hJ : ceilDiv U bandUnit25 ≤ 1024 :=
        ceilDiv_le_of_le_mul (by decide) (by convert hb using 1 <;> decide)
      have h1 : (ceilDiv U bandUnit25:ℝ)/1024 ≤ (1:ℝ) := by
        apply (div_le_iff₀ (by norm_num)).2
        norm_num
        exact_mod_cast hJ
      have hMul := le_ceilDiv_mul U bandUnit25 (by decide)
      exact kernel_left_band (hU.trans (grid_real_ge_of_int hMul)) h1
        (kernelFastGrid18_sound (hJ.trans (by decide : 1024≤32768)))
    · rw [if_neg hb]
      exact kernelPeak18_sound z

#print axioms bandCap18_sound
end SharpKL
