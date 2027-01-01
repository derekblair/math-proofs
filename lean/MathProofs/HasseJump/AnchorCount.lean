import MathProofs.HasseJump.AnchorQuery
import Mathlib.SetTheory.Cardinal.Finite

/-! # Ordered bijections for the reflexive generator closure

This is the counting convention of the interval-star oracle. The
bijection uses every position, including when there are no vertices.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Relation Finset

variable {X : Type} [Fintype X]

abbrev Numberings (R : X → X → Prop) :=
  {f : X ≃ Fin (Fintype.card X) // ∀ a b, ReflTransGen R a b → f a ≤ f b}

private abbrev Positions (R : X → X → Prop) :=
  {p : X → ℕ // Dense (Fintype.card X) p ∧ ∀ a b, TransGen R a b → p a < p b}

variable (R : X → X → Prop)

private noncomputable def numbering (p : Positions R) : Numberings R := by
  let f : X → Fin (Fintype.card X) := fun a => ⟨p.val a,p.property.1.2.2 a⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ eq => p.property.1.1 (congrArg Fin.val eq),?_⟩
    intro k
    obtain ⟨a,ha⟩ := p.property.1.2.1 k.val k.isLt
    exact ⟨a,Fin.ext ha⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  intro a b path
  induction path with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (p.property.2 _ _ (.single e)).le

private def positions (acyclic : ∀ a, ¬ TransGen R a a) (f : Numberings R) : Positions R := by
  refine ⟨fun a => (f.val a).val,⟨fun _ _ h => f.val.injective (Fin.ext h),?_,
    fun a => (f.val a).isLt⟩,?_⟩
  · intro k hk
    obtain ⟨a,e⟩ := f.val.surjective ⟨k,hk⟩
    exact ⟨a,congrArg Fin.val e⟩
  · intro a b path
    have walk : ReflTransGen R a b := by
      induction path with
      | single e => exact .single e
      | tail _ e ih => exact ih.tail e
    have ne : f.val a ≠ f.val b := by
      intro h
      have eq := f.val.injective h
      subst b
      exact acyclic a path
    have strict : f.val a < f.val b := lt_of_le_of_ne (f.property a b walk) ne
    exact strict

/-- No linear order is supplied and the labels of distinct vertices
are necessarily distinct, even though the oracle uses weak inequalities. -/
theorem numberings_count [DecidableEq X] (acyclic : ∀ a, ¬ TransGen R a a) :
    Nat.card (Numberings R) = extCount (TransGen R) univ := by
  letI : Std.Irrefl (TransGen R) := ⟨acyclic⟩
  let e : Numberings R ≃ Positions R :=
    { toFun := positions R acyclic
      invFun := numbering R
      left_inv := fun f => Subtype.ext (Equiv.ext fun _ => Fin.ext rfl)
      right_inv := fun p => Subtype.ext (funext fun _ => rfl) }
  rw [Nat.card_congr (e.trans (extPosEquiv (TransGen R))),Nat.card_eq_fintype_card,
    Fintype.card_coe,extCount]

theorem query_numberings (q : Data) :
    Modulator.countTarget (query q) = Nat.card (Numberings (edge q)) := by
  rw [query_count,numberings_count (edge q) (fun _ p => lt_irrefl _ (path_level q p))]

end HasseJump.AnchorOrder
