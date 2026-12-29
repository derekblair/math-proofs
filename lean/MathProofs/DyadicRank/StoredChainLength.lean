import MathProofs.DyadicRank.StoredChainFold

/-! A difference of two saved values costs seven gates.
All arcs have the same instruction count, including empty intervals. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula Tape.Ram
open Sieve.Pinned.Discovery (ids)
variable {J : Type}

def width : ℕ → ℕ
  | 0 => 1
  | j+1 => 7 + width j + 1 + (1 + j*(width j+1) + 1 + 1) + 1

theorem fold_spec (j : ℕ) (d : Fin (boxes j) → Formula J)
    (hd : ∀ t, SimpleFormula (d t) ∧ (d t).size = 7) :
    SimpleFormula (fold j d) ∧ (fold j d).size = width j := by
  induction j with
  | zero => exact ⟨Or.inr (Or.inl rfl),rfl⟩
  | succ j ih =>
    let f := fun b : Fin (j+1) => fold j (fun t => d (child b t))
    have hf (b : Fin (j+1)) : SimpleFormula (f b) ∧ (f b).size = width j := ih _ (fun t => hd (child b t))
    let c := collect (fun i : Fin j => f i.succ) (List.finRange j)
    have hc : SimpleFormula c :=
      (collect_simple_iff _ _).mpr fun i _ => (hf i.succ).1
    have he : c.size = 1 + j*(width j+1) := by
      rw [show c = collect (fun i : Fin j => f i.succ) (List.finRange j) from rfl,
        size_collect,← List.sum_toFinset _ (List.nodup_finRange j),ids]
      simp only [fun b => (hf b).2,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
    refine ⟨⟨⟨(hd _).1,(hf 0).1⟩,hc,Or.inr (Or.inr rfl)⟩,?_⟩
    change (d (root j)).size + (f 0).size + 1 + (c.size+1+1)+1 = _
    rw [(hd _).2,(hf 0).2,he,width]

end DyadicRank.StoredChain
