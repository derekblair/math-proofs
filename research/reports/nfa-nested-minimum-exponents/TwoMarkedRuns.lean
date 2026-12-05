import Mathlib

namespace TwoMarkedRuns
open Matrix
open scoped Matrix BigOperators

abbrev Counts := Matrix (Fin 4) (Fin 4) ℕ

/-- States: no marks, only label one, only label two, both. -/
def pad : Counts := !![1,1,1,1; 0,1,0,1; 0,0,1,1; 0,0,0,1]

/-- A delimiter can be crossed only before any mark or after both. -/
def delimiter : Counts := !![1,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,1]

def paddingCounts (s : ℕ) : Counts :=
  !![1,s,s,s^2; 0,1,0,s; 0,0,1,s; 0,0,0,1]

theorem pad_pow (s : ℕ) : pad^s = paddingCounts s := by
  induction s with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [paddingCounts,pad,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

def block (s : ℕ) : Counts := pad^s * delimiter

theorem block_counts (s : ℕ) : block s =
    !![1,0,0,s^2; 0,0,0,s; 0,0,0,s; 0,0,0,1] := by
  ext i j
  simp only [block,pad_pow]
  fin_cases i <;> fin_cases j <;>
    simp [paddingCounts,delimiter,Matrix.mul_apply,Fin.sum_univ_succ]

def transitions (word : List Bool) : Counts :=
  (word.map (fun isPad => if isPad then pad else delimiter)).prod

def padded (s : ℕ) : List Bool := List.replicate s true ++ [false]

def allBlocks (sizes : List ℕ) : List Bool := sizes.flatMap padded

theorem transitions_append (u v : List Bool) :
    transitions (u++v) = transitions u * transitions v := by
  simp [transitions]

theorem one_block (s : ℕ) : transitions (padded s) = block s := by
  simp [transitions,padded,block]

/-- Literal path matrix entry is the exact integer sum of squared block sizes. -/
theorem all_blocks (sizes : List ℕ) :
    transitions (allBlocks sizes) 0 3 = (sizes.map (·^2)).sum ∧
    transitions (allBlocks sizes) 3 3 = 1 := by
  induction sizes with
  | nil => decide
  | cons s sizes ih =>
    change (transitions (padded s ++ allBlocks sizes)) 0 3 = _ ∧
      (transitions (padded s ++ allBlocks sizes)) 3 3 = _
    rw [transitions_append,one_block,block_counts]
    simp [Matrix.mul_apply,Fin.sum_univ_succ,ih.1,ih.2,Nat.add_comm]

#print axioms pad_pow
#print axioms all_blocks
end TwoMarkedRuns
