import Mathlib.Tactic.Linarith

namespace TreeLanguage

/-- Projection to the parent word commutes with combining independent witness fibers.
This checks the logical composition, not construction of the path automata. -/
theorem independent_gluing {ι Parent : Type*} {Witness : ι → Type*}
    (ok : (i : ι) → Parent → Witness i → Prop) (p : Parent) :
    (∀ i, ∃ w, ok i p w) ↔ (∃ w : (i : ι) → Witness i, ∀ i, ok i p (w i)) := by
  constructor
  · intro h
    exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩
  · rintro ⟨w, hw⟩ i
    exact ⟨w i, hw i⟩

/-- Reversing a sequence of allowed transitions reverses their relation. -/
theorem reverse_segment {Q : Type*} (E : Q → Q → Prop) :
    ∀ {x y : Q}, Relation.ReflTransGen E x y →
      Relation.ReflTransGen (fun a b => E b a) y x := by
  intro x y h
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep ih

/-- A reversed plateau reassembles into a forward run with exactly the
original guessed state boundaries, and its verified exit. -/
theorem splice_plateau {Q : Type*} (E : Q → Q → Prop) {a v u z b : Q}
    (pre : Relation.ReflTransGen E a v)
    (plateau : Relation.ReflTransGen (fun a b => E b a) u v)
    (next : E u z) (post : Relation.ReflTransGen E z b) :
    Relation.ReflTransGen E a b := by
  have mid : Relation.ReflTransGen E v u := reverse_segment (fun a b => E b a) plateau
  exact ((pre.trans mid).tail next).trans post

#print axioms independent_gluing
#print axioms reverse_segment
#print axioms splice_plateau

end TreeLanguage
