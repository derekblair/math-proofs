import MathProofs.DyadicRank.MergeTree
import Mathlib.Algebra.BigOperators.Field

/-! A column scan on a short list of sparse binary rows. Keep the row
transform P. Only the current column of P A is formed, by adding the
columns of P indexed by hits. A successful step records the normalized
row of P for later interpolation. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Matrix Finset
variable {I J K : Type} [Field K] [LinearOrder I] [LinearOrder J]

def mat (K : Type) [Zero K] [One K] (R : I → Finset J) : Matrix I J K :=
  Matrix.of fun i j => if j ∈ R i then 1 else 0

structure Step (I J K : Type) where
  row : I
  col : J
  norm : I → K

def update (P : Matrix I I K) (v u : I → K) : Matrix I I K :=
  Matrix.of fun x y => P x y - v x * u y

variable [Fintype I]

def hits (R : I → Finset J) (j : J) := univ.filter fun i => j ∈ R i
def active (R : I → Finset J) := univ.biUnion R

def sample (R : I → Finset J) (P : Matrix I I K) (j : J) (x : I) :=
  ∑ k ∈ hits R j, P x k

omit [LinearOrder I] in
theorem sample_eq (R : I → Finset J) (P : Matrix I I K) (j : J) (x : I) :
    sample R P j x = (P * mat K R) x j := by
  simp only [sample,hits,sum_filter,Matrix.mul_apply,mat,of_apply,mul_ite,mul_one,mul_zero]

omit [LinearOrder I] in
theorem update_eq (R : I → Finset J) (P : Matrix I I K) (i : I) (j : J) :
    update P (sample R P j) (fun k => P i k / sample R P j i) * mat K R =
      residual (P * mat K R) i j := by
  ext x y
  simp only [sample_eq,update,Matrix.mul_apply,of_apply,residual,sub_mul,
    sum_sub_distrib,mul_assoc,← mul_sum,div_mul_eq_mul_div,← sum_div]

variable [DecidableEq K]

def scan (R : I → Finset J) : List J → Matrix I I K → List (Step I J K)
  | [], _ => []
  | j :: js, P =>
    let v := sample R P j
    match (univ.sort (· ≤ ·)).find? (fun i => decide (v i ≠ 0)) with
    | none => scan R js P
    | some i =>
      let u := fun k => P i k / v i
      ⟨i,j,u⟩ :: scan R js (update P v u)

def run (K : Type) [Field K] [DecidableEq K] (R : I → Finset J) : List (Step I J K) :=
  scan R ((active R).sort (· ≤ ·)) 1

end DyadicRank.StoredPivot
