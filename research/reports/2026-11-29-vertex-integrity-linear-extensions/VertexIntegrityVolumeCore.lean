import Mathlib

namespace VertexIntegrityVolumeCore
open Relation

variable {V : Type*}

/-- Every cover of a reachability order is a generating arc. -/
theorem cover_is_generator {R : V → V → Prop} {x y : V}
    (path : TransGen R x y)
    (cover : ∀ z, TransGen R x z → TransGen R z y → False) : R x y := by
  cases path with
  | single h => exact h
  | tail h e => exact (cover _ h (.single e)).elim

def AddArc (R : V → V → Prop) (a b x y : V) : Prop :=
  R x y ∨ (x = a ∧ y = b)

theorem lift {R S : V → V → Prop} (h : ∀ {x y}, R x y → S x y)
    {x y : V} (p : ReflTransGen R x y) : ReflTransGen S x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h e)

/-- Reachability after adding one directed generator needs at most one
use of it, even if the added generator creates a cycle. -/
theorem addArc_reach_iff {R : V → V → Prop} {a b x y : V} :
    ReflTransGen (AddArc R a b) x y ↔
      ReflTransGen R x y ∨ (ReflTransGen R x a ∧ ReflTransGen R b y) := by
  constructor
  · intro p
    induction p with
    | refl => exact Or.inl .refl
    | tail _ e ih =>
      rcases e with e | ⟨rfl,rfl⟩
      · rcases ih with hx | ⟨ha,hb⟩
        · exact Or.inl (hx.tail e)
        · exact Or.inr ⟨ha,hb.tail e⟩
      · rcases ih with ha | ⟨ha,_⟩
        · exact Or.inr ⟨ha,.refl⟩
        · exact Or.inr ⟨ha,.refl⟩
  · rintro (h | ⟨ha,hb⟩)
    · exact lift Or.inl h
    · exact ((lift Or.inl ha).tail (Or.inr ⟨rfl,rfl⟩)).trans (lift Or.inl hb)

/-- Any new cover after inserting the arc is that very arc, or was
already a cover before: a previously existing intermediate survives. -/
theorem cover_after_addArc {R : V → V → Prop} {a b x y : V}
    (p : TransGen (AddArc R a b) x y)
    (hc : ∀ z, TransGen (AddArc R a b) x z →
      TransGen (AddArc R a b) z y → False) :
    (x = a ∧ y = b) ∨
      (TransGen R x y ∧ ∀ z, TransGen R x z → TransGen R z y → False) := by
  rcases cover_is_generator p hc with h | h
  · right
    refine ⟨.single h, ?_⟩
    intro z hx hy
    have aux : ∀ {u v}, TransGen R u v → TransGen (AddArc R a b) u v := by
      intro u v hp
      induction hp with
      | single e => exact .single (Or.inl e)
      | tail _ e ih => exact ih.tail (Or.inl e)
    exact hc z (aux hx) (aux hy)
  · exact Or.inl h

/-- A strict numerical order extends all old comparabilities and the
new comparability iff it extends the new reachability relation. -/
theorem position_addArc_iff {W : Type*} [Preorder W] {R : V → V → Prop}
    {a b : V} (p : V → W) :
    (∀ x y, TransGen (AddArc R a b) x y → p x < p y) ↔
      (∀ x y, TransGen R x y → p x < p y) ∧ p a < p b := by
  constructor
  · intro h
    refine ⟨?_,h a b (.single (Or.inr ⟨rfl,rfl⟩))⟩
    intro x y he
    apply h x y
    induction he with
    | single e => exact .single (Or.inl e)
    | tail _ e ih => exact ih.tail (Or.inl e)
  · rintro ⟨h,hab⟩
    have edge : ∀ {x y}, AddArc R a b x y → p x < p y := by
      rintro x y (he | ⟨rfl,rfl⟩)
      · exact h x y (.single he)
      · exact hab
    intro x y hp
    induction hp with
    | single e => exact edge e
    | tail _ e ih => exact ih.trans (edge e)

#print axioms cover_is_generator
#print axioms addArc_reach_iff
#print axioms cover_after_addArc
#print axioms position_addArc_iff

def Ext [Fintype V] (R : V → V → Prop) :=
  {p : V ≃ Fin (Fintype.card V) // ∀ x y, TransGen R x y → p x < p y}

def extAfterArcEquiv [Fintype V] (R : V → V → Prop) (a b : V) :
    Ext (AddArc R a b) ≃ {p : Ext R // p.val a < p.val b} where
  toFun p := ⟨⟨p.val, ((position_addArc_iff p.val).mp p.property).1⟩,
    ((position_addArc_iff p.val).mp p.property).2⟩
  invFun p := ⟨p.val.val, (position_addArc_iff p.val.val).mpr ⟨p.val.property,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-arc extension counting returns the exact numerator of the
uniform pair ordering probability, without assuming the denominator positive. -/
theorem card_after_arc [Fintype V] (R : V → V → Prop) (a b : V) :
    Nat.card (Ext (AddArc R a b)) =
      Nat.card {p : Ext R // p.val a < p.val b} :=
  Nat.card_congr (extAfterArcEquiv R a b)

#print axioms extAfterArcEquiv
#print axioms card_after_arc
end VertexIntegrityVolumeCore
