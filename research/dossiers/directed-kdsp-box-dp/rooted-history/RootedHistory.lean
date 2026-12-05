import Mathlib.Tactic.Linarith

namespace RootedHistory

/-- A marked set includes every site with an uncovered ownership pair. -/
def marked {I V : Type*} (owns : I → V → Prop) (kept : I → I → Prop)
    (v : V) : Prop :=
  ∃ i j, i ≠ j ∧ owns i v ∧ owns j v ∧ ¬ kept i j

theorem collision_accounted {I V : Type*} (owns : I → V → Prop)
    (kept : I → I → Prop) {i j : I} {v : V}
    (diff : i ≠ j) (left : owns i v) (right : owns j v) :
    kept i j ∨ marked owns kept v := by
  classical
  by_cases h : kept i j
  · exact Or.inl h
  · exact Or.inr ⟨i,j,diff,left,right,h⟩

/-- A reversing child cannot anchor another shared comparison at that site. -/
theorem no_cross_port {I V : Type*} (owns : I → V → Prop)
    (p : I → I → Prop) {i j h : I} {v : V}
    (admissible : ∀ {a b c u}, p a b → p b c →
      owns a u → owns b u → owns c u → False)
    (ji : p j i) (ih : p i h) (oj : owns j v) (oi : owns i v) :
    ¬ owns h v :=
  admissible ji ih oj oi

#print axioms collision_accounted
#print axioms no_cross_port

end RootedHistory
