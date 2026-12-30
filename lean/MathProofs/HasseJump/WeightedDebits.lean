import MathProofs.HasseJump.WeightedTight
import MathProofs.HasseJump.SignedDecisions

/-! # Detecting signed optima without storing signed scores

Charge the negative part only to test for zero. A nonzero debit can
never be repaired, even if all the positive weight is still collected.
Both scores use the very same script, name map and key.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Finset SignedDecisions HasseTreedepth

variable {V K : Type}

def debit (w : V × V → ℤ) (e : V × V) := (-(w e)).toNat

theorem score_split [Fintype V] (w : V × V → ℤ) (S : Selection V) :
    score w S = (selectionWeight (clip w) S : ℤ) - (selectionWeight (debit w) S : ℤ) := by
  rw [score,selectionWeight,selectionWeight,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  unfold clip debit
  omega

variable [DecidableEq V] [DecidableEq K] [Fintype K]
  {xs : List V} {w : V × V → ℤ} {t : Term V K}
  {X : Type} {f : X → V} {s : Script K X} {z : Row V K} {d : ℕ}

structure Charges (xs : List V) (w : V × V → ℤ) (t : Term V K)
    (X : Type) (f : X → V) (s : Script K X) (z : Row V K) (d : ℕ) : Prop where
  gain : Draw xs (clip w) t X f s z
  loss : Draw xs (debit w) t X f s (z.1,d)

variable [Fintype V] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {D : V → V → Prop} {S : Selection V}

omit [IsStrictOrder V lt] in
theorem winner_iff (w : V × V → ℤ) (ok : Feasible (coversB lt) S) :
    S ∈ winners w lt ↔
      selectionWeight (clip w) S = maxSel (clip w) (coversB lt) ∧
      selectionWeight (debit w) S = 0 := by
  classical
  obtain ⟨a,ha⟩ := ok.2.2.2
  have le : selectionWeight (clip w) S ≤ maxSel (clip w) (coversB lt) :=
    le_maxSel _ (lam := a) ⟨ok.1,ok.2.1,ok.2.2.1,ha⟩
  rw [winners,mem_filter,score_split]
  simp only [mem_univ,true_and,ok]
  omega

theorem Charges.winner (h : Charges xs w t X f s z d) (all : ∀ x, x ∈ xs)
    (term : t.Presents true D) (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (ok : Feasible (coversB lt) S) (legal : Script.Legal s)
    (inside : Inside S f (Script.graph s)) (flags : Boundary S t f (Script.graph s)) :
    S ∈ winners w lt ↔ z.2 = value xs (clip w) t ∧ d = 0 := by
  have gain := (h.gain.payload all term.context reach ok legal inside flags).2
  have loss : d = bill (debit w) t.verts t.verts S :=
    (h.loss.payload all term.context reach ok legal inside flags).2
  rw [eq_univ_of_forall term.2.1,bill_univ] at gain loss
  rw [winner_iff w ok,gain,loss,value_eq _ all term reach]

end HasseJump.Clique.Verifier.Weighted.Ties
