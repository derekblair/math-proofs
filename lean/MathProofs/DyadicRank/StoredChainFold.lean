import MathProofs.DyadicRank.StoredChainIndex

/-! The body reads one scalar per internal node. If each scalar
is the corresponding sum on s, the body injects all roles on s. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula
open Sieve.Pinned.Discovery (ids)
variable {I J V R : Type} [CommRing R]

def fold : (j : ℕ) → (Fin (boxes j) → Formula J) → Formula J
  | 0, _ => .lit 1
  | j+1, d =>
    let f := node true (d (root j)) (fold j (fun t => d (child 0 t)))
    let c := collect (fun i : Fin j => fold j (fun t => d (child i.succ t))) (List.finRange j)
    node false f (node true c (.lit (-1)))

theorem fold_value (v : I → R) (u : J → R) (s : Finset V)
    (j : ℕ) (w : Inputs V I j) (d : Fin (boxes j) → Formula J)
    (hd : ∀ t, value u (d t) = ∑ a ∈ s, value v (rows j w t a)) :
    value u (fold j d) = value v (inject s j w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hb (b : Fin (j+1)) : value u (fold j (fun t => d (child b t))) =
        value v (inject s j (branch w b)) := by
      refine ih (branch w b) _ (fun t => ?_)
      rw [hd,rows_child]
    have hr := hd (root j)
    rw [rows_root] at hr
    have ht := hb 0
    simp only [branch,Fin.cons_zero] at ht
    have hc (i : Fin j) : value u (fold j (fun t => d (child i.succ t))) =
        value v (inject s j (combine w i)) := by
      rw [hb,branch,Fin.cons_succ]
    simp only [fold,inject,value,ite_true,Bool.false_eq_true,ite_false,hr,ht,
      value_collect,value_gather,hc]
    rw [← List.sum_toFinset _ (List.nodup_finRange j),ids]

end DyadicRank.StoredChain
