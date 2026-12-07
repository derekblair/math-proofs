import Lean

namespace ReleaseWordCoupling

def ins {α : Type} (A : α → Prop) (x : α) : α → Prop :=
  fun z => A z ∨ z=x

def incl {α : Type} (A B : α → Prop) : Prop :=
  ∀ z, A z → B z

theorem base_insert {α : Type} (A : α → Prop) (a : α) :
    incl A (ins A a) := by
  intro z hz
  exact Or.inl hz

theorem retained_insert {α : Type} (A : α → Prop) (d b : α) :
    incl (ins A b) (ins (ins A d) b) := by
  intro z hz
  rcases hz with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem extra_insert {α : Type} (A : α → Prop) (d e : α) :
    incl (ins A d) (ins (ins A d) e) :=
  base_insert (ins A d) e

theorem extra_extra_lower_alone {α : Type} (A : α → Prop) (d e : α) :
    incl (ins A e) (ins (ins A d) e) :=
  retained_insert A d e

theorem extra_extra_upper_alone {α : Type} (A : α → Prop) (d f : α) :
    incl (ins A d) (ins (ins A d) f) :=
  extra_insert A d f

theorem shifted_release_iff (r r' i : Nat)
    (hi : 1 ≤ i) (h : r'=r+1 ∨ (r=1 ∧ r'=1)) :
    r ≤ i ↔ r' ≤ i+1 := by
  rcases h with h | ⟨h1,h2⟩ <;> omega

theorem shifted_release_earlier (r r' i : Nat)
    (h : r ≤ r') (h' : r' ≤ i) : r ≤ i :=
  Nat.le_trans h h'

#print axioms retained_insert
#print axioms extra_insert
#print axioms extra_extra_lower_alone
#print axioms extra_extra_upper_alone
#print axioms shifted_release_iff

end ReleaseWordCoupling
