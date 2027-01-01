import MathProofs.HasseJump.AnnotationScript

/-! # Reading acceptance as existence of a single realizing order

No order or selection is supplied separately. Both relations are read
from the annotated expression, even on a cyclic presentation.
-/

namespace HasseJump.Clique.Verifier
open Relation

variable {V K : Type} [Fintype V]

/-- The positions form a permutation, respect reachability and place
each selected pair consecutively in the required direction. -/
def Realized (g : Graph V K) : Prop :=
  ∃ pos : V → ℕ, Dense (Fintype.card V) pos ∧
    (∀ x y, TransGen (g.edge false) x y → pos x < pos y) ∧
    ∀ x y, g.edge true x y → pos x + 1 = pos y ∧ TransGen (g.edge false) x y

theorem accept_realized (g : Graph V K) : Accept (machine.view g) ↔ Realized g := by
  classical
  let S := fun x y => decide (g.edge true x y)
  have sel (x y : V) : g.edge true x y ↔ S x y = true := decide_eq_true_iff.symm
  by_cases dag : ∀ x, ¬ TransGen (g.edge false) x x
  · let R := TransGen (g.edge false)
    letI : IsStrictOrder V R :=
      { irrefl := dag
        trans := fun _ _ _ a b => TransGen.trans a b }
    have reach (x y : V) : R x y ↔ TransGen (g.edge false) x y := Iff.rfl
    rw [accept_iff g sel reach]
    constructor
    · intro ok
      obtain ⟨w,hw,adj,_⟩ := feasible_witness ok
      have pos := pos_of_mem_exts hw
      exact ⟨posUnder w,pos.1,pos.2,
        fun x y e => (selOf_eq_true R).mp (adj x y ((sel x y).mp e))⟩
    · rintro ⟨pos,dense,inc,adj⟩
      exact subset_selOf_feasible (lt := R) dense.1 dense.2.1 dense.2.2 inc
        (fun x y e => adj x y ((sel x y).mpr e))
  · constructor
    · intro ok
      exact (dag ((acyclic_iff _).mp ((accept_sound g sel).mp ok).1)).elim
    · rintro ⟨pos,_,inc,_⟩
      exact (dag (fun x h => (lt_irrefl (pos x)) (inc x x h))).elim

namespace Script

theorem pass_realized (t : Script K V) :
    Pass (run t) ↔ Legal t ∧ (∀ out x, slot out ((graph t).color x) = false) ∧
      Realized (graph t) := by
  obtain ⟨eq,legal⟩ := run_spec t
  rw [Pass,eq,legal,closed_iff,accept_realized]

end Script
end HasseJump.Clique.Verifier
