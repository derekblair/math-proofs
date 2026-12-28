import MathProofs.HasseJump.ExpressionMinimum
import MathProofs.HasseJump.LinearPins
import MathProofs.HasseJump.OrientRepresentatives

/-! # Two minimum palettes for one Hasse diagram -/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax

local instance undDecidable {V : Type} (D : V → V → Prop) [DecidableRel D] :
    DecidableRel (und D) := fun x y => inferInstanceAs (Decidable (D x y ∨ D y x))

variable (P : Poset)

def directedWidth := least true (Covers P.code.rel)

def coverWidth := least false (und (Covers P.code.rel))

def directedTape := minimum true (Covers P.code.rel)

def coverTape := minimum false (und (Covers P.code.rel))

theorem directed_spec :
    directedWidth P ≤ P.code.N+1 ∧
      (∀ j, Admits true (Covers P.code.rel) j ↔ directedWidth P ≤ j) ∧
      ∃ t : Term (Fin P.code.N) (Fin (directedWidth P)),
        t.Presents true (Covers P.code.rel) ∧ directedTape P = source t ∧
        (named t).length ≤ horizon P.code.N ∧
        ∀ u : Term (Fin P.code.N) (Fin (directedWidth P)),
          u.Presents true (Covers P.code.rel) → t.nodes ≤ u.nodes := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  exact minimum_spec true (Covers P.code.rel) (fun x h => irrefl_of P.code.rel x h.1)
    (fun e => Bool.noConfusion e)

theorem cover_spec :
    coverWidth P ≤ P.code.N+1 ∧
      (∀ j, Admits false (und (Covers P.code.rel)) j ↔ coverWidth P ≤ j) ∧
      ∃ t : Term (Fin P.code.N) (Fin (coverWidth P)),
        t.Presents false (und (Covers P.code.rel)) ∧ coverTape P = source t ∧
        (named t).length ≤ horizon P.code.N ∧
        ∀ u : Term (Fin P.code.N) (Fin (coverWidth P)),
          u.Presents false (und (Covers P.code.rel)) → t.nodes ≤ u.nodes := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  refine minimum_spec false (und (Covers P.code.rel)) ?_ ?_
  · intro x h
    rcases h with h | h <;> exact irrefl_of P.code.rel x h.1
  · exact fun _ _ _ h => Or.symm h

theorem width_comparison :
    coverWidth P ≤ directedWidth P ∧ directedWidth P ≤ 4 * coverWidth P := by
  obtain ⟨_,lower,t,pt,_⟩ := directed_spec P
  obtain ⟨_,upper,u,pu,_⟩ := cover_spec P
  constructor
  · refine (upper _).mp ⟨t,pt.1,pt.2.1,fun x y => ?_⟩
    exact (symmetric_read t x y).trans (or_congr (pt.2.2 x y) (pt.2.2 y x))
  · exact (lower _).mp ⟨_,(Orientation.translated (P := P) pu).2⟩

/-- The orientation pass receives the order and the shortest tape for
the minimum undirected palette. The order is the only input to synthesis. -/
def prepare : Orientation.Data := (P.code,(coverTape P).1,(coverTape P).2.2)

theorem prepare_spec :
    ∃ t : Term (Fin P.code.N) (Fin (coverWidth P)),
      t.Presents false (und (Covers P.code.rel)) ∧ prepare P = Orientation.input P t ∧
        (named t).length ≤ horizon P.code.N := by
  obtain ⟨_,_,t,p,e,len,_⟩ := cover_spec P
  exact ⟨t,p,by rw [prepare,e]; rfl,len⟩

end HasseJump.Clique.Search
