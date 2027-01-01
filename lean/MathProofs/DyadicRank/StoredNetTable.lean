import MathProofs.DyadicRank.StoredNetRows

/-! Lay out each output once in its declared order. No search
through previous expressions or candidate programs is used. -/
namespace DyadicRank.StoredNet
open Tape (Formula)
open Tape.Formula (size value)
open Tape.Ram (SimpleFormula)
variable {O I K : Type} [Layout O]

def flatten (f : O → Formula I) :=
  List.ofFn (fun i => f ((Layout.number (X := O)).symm i))

def table (f : O → Formula I) : Net I O where
  cost := weight (flatten f)
  pos i := ((Layout.number (X := O)) i).val
  emit := fun _ s g => rows g (flatten f) s
  eval := fun v o => value v (f o)

theorem table_eval [CommRing K] (f : O → Formula I) (v : I → K) (o : O) :
    (table f).eval v o = value v (f o) := rfl

theorem table_cost [Fintype O] (f : O → Formula I) :
    (table f).cost = ∑ i, (f i).size := by
  change weight (flatten f) = _
  rw [weight,flatten,List.map_ofFn,Fin.sum_ofFn]
  exact (Layout.number (X := O)).symm.sum_comp (fun i => (f i).size)

theorem table_valid (K : Type) [CommRing K] (f : O → Formula I)
    (hf : ∀ i, SimpleFormula (f i)) : (table f).Valid K := by
  let e := Layout.number (X := O)
  have hl (o : O) : (e o).val < (flatten f).length := by
    rw [flatten,List.length_ofFn]
    exact (e o).isLt
  refine ⟨fun o => (hl o).trans_le (length_le _),?_⟩
  intro J _ k s g hg hs x
  obtain ⟨y,hr,hk,he⟩ := rows_run g (flatten f) s hg hs x
  refine ⟨rows_size g (flatten f) s ?_,y,hr,hk,?_⟩
  · intro a ha
    rw [flatten] at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hf _
  · intro o
    refine (he _ (hl o)).trans ?_
    simp only [flatten,List.getElem_ofFn,e,Fin.eta,Equiv.symm_apply_apply,table_eval]

theorem table_spec (K : Type) [CommRing K] [Fintype O] {d : ℕ} (f : O → Formula I)
    (hf : ∀ i, StoredBuild.Small d (f i)) :
    (table f).Valid K ∧ (table f).cost ≤ Fintype.card O * d := by
  refine ⟨table_valid K f (fun i => (hf i).1),?_⟩
  rw [table_cost]
  exact (Finset.sum_le_sum (fun i _ => (hf i).2)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul])

end DyadicRank.StoredNet
