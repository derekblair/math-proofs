import MathProofs.DyadicRank.StoredChainIndex

/-! The additional unit is the addition into a collector. Merging
preserves total mass exactly. Dropping a role can only reduce it. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula Tape.Ram
variable {I V : Type} {j : ℕ}

def weight (w : Inputs V I j) (a : V) := ∑ i, ((w i a).size+1)

theorem branch_weight (w : Inputs V I (j+1)) (a : V) (b : Fin (j+1)) :
    weight (branch w b) a ≤ weight w a := by
  unfold weight
  rw [Fin.sum_univ_succ (f := fun i => (w i a).size+1)]
  cases b using Fin.cases with
  | zero =>
    simp only [branch,Fin.cons_zero]
    exact Nat.le_add_left _ _
  | succ i =>
    have he (k : Fin j) : (combine w i k a).size + 1 =
        (if i = k then (w 0 a).size+1 else 0) + ((w k.succ a).size+1) := by
      by_cases h : i = k <;> simp only [combine,h,ite_true,ite_false,size] <;> omega
    rw [branch,Fin.cons_succ]
    simp_rw [he]
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ i)] <;> exact le_rfl

theorem branch_simple (w : Inputs V I (j+1)) (a : V)
    (hs : ∀ i, SimpleFormula (w i a)) (b : Fin (j+1)) (i : Fin j) :
    SimpleFormula (branch w b i a) := by
  cases b using Fin.cases with
  | zero =>
    rw [branch,Fin.cons_zero]
    exact hs _
  | succ k =>
    rw [branch,Fin.cons_succ,combine]
    split
    · exact ⟨hs _,hs _⟩
    · exact hs _

theorem rows_spec (j : ℕ) (w : Inputs V I j) (a : V) (hs : ∀ i, SimpleFormula (w i a))
    (t : Fin (boxes j)) :
    SimpleFormula (rows j w t a) ∧ (rows j w t a).size+1 ≤ weight w a := by
  induction j with
  | zero => exact Fin.elim0 t
  | succ j ih =>
    change Fin ((j+1)*boxes j+1) at t
    cases t using Fin.cases with
    | zero =>
      simp only [rows,Fin.cons_zero]
      exact ⟨hs 0,single_le_sum (f := fun i => (w i a).size+1)
        (fun _ _ => Nat.zero_le _) (mem_univ 0)⟩
    | succ t =>
      let u : Fin (j+1) × Fin (boxes j) := finProdFinEquiv.symm t
      obtain ⟨hc,ht⟩ := ih (branch w u.1) (branch_simple w a hs u.1) u.2
      simp only [rows,Fin.cons_succ]
      exact ⟨hc,ht.trans (branch_weight w a u.1)⟩

end DyadicRank.StoredChain
