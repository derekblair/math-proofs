import Mathlib

namespace TreedepthColorPlans
set_option linter.unusedSectionVars false
open scoped BigOperators

variable {V C E : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]

def balanced (s : ℕ) (c : V → C) : Prop :=
  ∀ i, (Finset.univ.filter fun v => c v = i).card = s

def proper (left right : E → V) (c : V → C) : Prop :=
  ∀ e, c (left e) ≠ c (right e)

structure Good (left right : E → V) (s : ℕ) where
  lower : Finset (V × C)
  upper : V → C
  pair : E → C × C
  lower_size : ∀ c, (lower.filter fun x => x.2 = c).card = s
  forced_lower : ∀ v, (v, upper v) ∈ lower
  forced_pair : ∀ e, pair e = (upper (left e), upper (right e))
  proper_pair : ∀ e, (pair e).1 ≠ (pair e).2

def lowerOf (c : V → C) : Finset (V × C) :=
  Finset.univ.image fun v => (v, c v)

theorem lowerOf_card (c : V → C) : (lowerOf c).card = Fintype.card V := by
  classical
  rw [lowerOf, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro a b h
    exact congrArg Prod.fst h

theorem lowerOf_fiber_card (c : V → C) (a : C) :
    ((lowerOf c).filter fun x => x.2 = a).card =
      (Finset.univ.filter fun v => c v = a).card := by
  classical
  have he :
      (lowerOf c).filter (fun x => x.2 = a) =
      (Finset.univ.filter fun v => c v = a).image (fun v => (v,c v)) := by
    ext p
    rcases p with ⟨v,k⟩
    simp only [lowerOf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u,hu⟩, hk⟩
      exact ⟨u,(congrArg Prod.snd hu).trans hk,hu⟩
    · rintro ⟨u,hu,he⟩
      exact ⟨⟨u,he⟩,(congrArg Prod.snd he).symm.trans hu⟩
  rw [he, Finset.card_image_of_injective]
  intro x y h
  exact congrArg Prod.fst h

theorem good_lower_eq {left right : E → V} {s : ℕ}
    (size_eq : Fintype.card V = Fintype.card C * s)
    (P : Good (C := C) left right s) : P.lower = lowerOf P.upper := by
  classical
  have sub : lowerOf P.upper ⊆ P.lower := by
    intro x hx
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hx
    exact hv ▸ P.forced_lower v
  have card : P.lower.card = Fintype.card V := by
    rw [Finset.card_eq_sum_card_fiberwise (s := P.lower)
      (t := (Finset.univ : Finset C)) (f := Prod.snd)]
    · simp [P.lower_size, size_eq]
    · simp
  exact (Finset.eq_of_subset_of_card_le sub (by rw [card,lowerOf_card])).symm

/-- The normalized surviving plan of one selected vertex petal and
one selected edge petal per source object is exactly an equitable
proper coloring, including uniqueness of every consistency choice. -/
def plansEquiv (left right : E → V) (s : ℕ)
    (size_eq : Fintype.card V = Fintype.card C * s) :
    Good (C := C) left right s ≃ {c : V → C // balanced s c ∧ proper left right c} where
  toFun P := ⟨P.upper, ⟨fun a => by
    rw [← lowerOf_fiber_card, ← good_lower_eq size_eq P]
    exact P.lower_size a, fun e => by
      have h := P.proper_pair e
      rw [P.forced_pair e] at h
      exact h⟩⟩
  invFun c :=
    { lower := lowerOf c.val
      upper := c.val
      pair := fun e => (c.val (left e),c.val (right e))
      lower_size := fun a => (lowerOf_fiber_card c.val a).trans (c.prop.1 a)
      forced_lower := fun v => Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩
      forced_pair := fun _ => rfl
      proper_pair := c.prop.2 }
  left_inv P := by
    cases P with
    | mk L U J hL hu hj hp =>
      dsimp only
      have eL := good_lower_eq size_eq (⟨L,U,J,hL,hu,hj,hp⟩ : Good (C := C) left right s)
      have eJ : J = fun e => (U (left e),U (right e)) := funext hj
      change L = lowerOf U at eL
      subst L
      subst J
      rfl
  right_inv c := by exact Subtype.ext rfl

#print axioms plansEquiv
end TreedepthColorPlans
