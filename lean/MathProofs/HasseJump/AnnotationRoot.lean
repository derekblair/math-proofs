import MathProofs.HasseJump.AnnotationPairs

/-! # A deterministic finite-state test for the final two relations

The input need not be transitively reduced. The predicate on states sees
only colours, singleton tests, arc tests and the four layers of choices.
-/

namespace HasseJump.Clique.Verifier
open Relation

variable {V K : Type}

def Accept (s : State K) : Prop :=
  allPoints s fun t => allPoints t fun u => checkPair u (fun i => i.1.2) Prod.snd

theorem accept_pairs (g : Graph V K) :
    Accept (machine.view g) ↔ ∀ x y, PairRule g x y := by
  rw [Accept,machine,allPoints_iff tests.layer.layer]
  refine forall_congr' fun x => ?_
  rw [allPoints_iff tests.layer]
  refine forall_congr' fun y => ?_
  exact checkPair_iff ((newest g x).keep y) (newest (point g x) y)

def Acyclic (D : V → V → Prop) := ∀ x y, D x y → ¬ CutPath D y x

private theorem first_arc {D : V → V → Prop} {x z : V} (path : TransGen D x z) :
    ∃ y, D x y ∧ CutPath D y z := by
  induction path with
  | single e => exact ⟨_,e,fun _ h _ => h⟩
  | tail _ e ih =>
    obtain ⟨y,first,rest⟩ := ih
    exact ⟨y,first,fun U h closed => closed _ _ e (rest U h closed)⟩

theorem acyclic_iff (D : V → V → Prop) :
    Acyclic D ↔ ∀ x, ¬ TransGen D x x := by
  constructor
  · intro h x walk
    obtain ⟨y,first,rest⟩ := first_arc walk
    exact h x y first rest
  · intro h x y e back
    rcases cutPath_iff.mp back with eq | path
    · exact h x (.single (eq ▸ e))
    · exact h x (TransGen.trans (.single e) path)

/-- No promise on either relation is needed to read the state. -/
theorem accept_sound (g : Graph V K) {S : V → V → Bool}
    (sel : ∀ x y, g.edge true x y ↔ S x y = true) :
    Accept (machine.view g) ↔ Acyclic (g.edge false) ∧ Sound (g.edge false) S := by
  rw [accept_pairs]
  simp only [PairRule,sel]
  constructor
  · intro h
    refine ⟨fun x y => (h x y).1,fun x y => (h x y).2.1,
      fun x y z => ((h x y).2.2.1 z).1,fun x y z => ((h x y).2.2.1 z).2,?_⟩
    intro x y c e
    exact (h x y).2.2.2 c (Bool.eq_false_iff.mp e)
  · rintro ⟨dag,sub,out,enter,back⟩ x y
    exact ⟨dag x y,sub x y,fun z => ⟨out x y z,enter x y z⟩,
      fun c e => back x y c (Bool.eq_false_iff.mpr e)⟩

theorem accept_iff [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
    [IsStrictOrder V lt] (g : Graph V K) {S : V → V → Bool}
    (sel : ∀ x y, g.edge true x y ↔ S x y = true)
    (reach : ∀ x y, lt x y ↔ TransGen (g.edge false) x y) :
    Accept (machine.view g) ↔ Feasible (coversB lt) S := by
  have dag : Acyclic (g.edge false) :=
    (acyclic_iff _).mpr fun x h => irrefl_of lt x ((reach x x).mpr h)
  rw [accept_sound g sel,sound_iff reach]
  exact and_iff_right dag

end HasseJump.Clique.Verifier
