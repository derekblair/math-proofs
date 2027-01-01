import MathProofs.HasseJump.SignedIntervalOrder

/-! # Suppressing spurious weights on newly exposed covers

The order, sign matrix and magnitude matrix use the original square.
Reading a noncover of the original order now gives minus one even if
the corresponding input cells were missing or held a positive number.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

variable (x : Source)

def matrix {A : Type} (f : ℕ → ℕ → A) :=
  (List.range x.1.code.N).map fun i => (List.range x.1.code.N).map fun j => f i j

def mask : Source := (thin x,matrix x (sign x),matrix x (magnitude x))

variable (i j : Fin x.1.code.N)

theorem cell {A : Type} (f : ℕ → ℕ → A) (d : A) :
    ((matrix x f).getD i.val []).getD j.val d = f i.val j.val := by
  have hi : i.val < (List.range x.1.code.N).length := by rw [List.length_range]; exact i.isLt
  have hj : j.val < (List.range x.1.code.N).length := by rw [List.length_range]; exact j.isLt
  rw [matrix,getD_map _ _ hi,List.getElem_range,getD_map _ _ hj,List.getElem_range]

theorem weight_eq :
    wt (mask x) (i,j) = (bif coversB x.1.code.rel i j then wt x (i,j) else -1) := by
  have s : entry (mask x).2.1 i.val j.val = sign x i.val j.val :=
    cell x i j (sign x) false
  have m : Binary.weight (mask x).2.2 (i.val,j.val) = magnitude x i.val j.val :=
    cell x i j (magnitude x) []
  simp only [wt,Targets.signed,Binary.indices,s,m,sign,magnitude,entry_coverRows x.1.code i j]
  cases coversB x.1.code.rel i j <;> simp [Binary.value]

theorem agree (h : Covers x.1.code.rel i j) : wt (mask x) (i,j) = wt x (i,j) := by
  rw [weight_eq,(coversB_eq_true _).mpr h,Bool.cond_true]

theorem eligible (h : 0 ≤ wt (mask x) (i,j)) :
    Covers x.1.code.rel i j ∧ 0 ≤ wt x (i,j) ∧ active x i ∧ active x j := by
  by_cases c : Covers x.1.code.rel i j
  · rw [agree x i j c] at h
    exact ⟨c,h,ends x i j c h⟩
  rw [weight_eq,Bool.eq_false_iff.mpr (mt (coversB_eq_true _).mp c),Bool.cond_false] at h
  omega

end HasseJump.Clique.Active.Interval
