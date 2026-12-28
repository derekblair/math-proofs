import MathProofs.HasseJump.ExpressionQuotient

/-! # The fewest classes for describing all directed covers

Comparing rows and columns of the full order gives exactly the same
partition as comparing rows and columns of the directed cover matrix.
-/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param

variable (P : Poset)

private theorem move (a b : Fin P.code.N) (ab : P.code.rel a b) :
    ∀ x, (∀ z, Covers P.code.rel a z → Covers P.code.rel x z) →
    ∀ y, (∀ z, Covers P.code.rel z b → Covers P.code.rel z y) → P.code.rel x y := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have path := transGen_covers ab
  clear ab
  induction path using Relation.TransGen.trans_induction_on with
  | single e =>
    intro x hx y hy
    exact (hy x (hx _ e)).1
  | trans _ _ left right =>
    intro x hx y hy
    exact trans_of P.code.rel (left x hx _ (fun _ e => e)) (right _ (fun _ e => e) y hy)

theorem directed_twins (x y : Fin P.code.N) :
    project P x = project P y ↔ ∀ z : Fin P.code.N,
      (Covers P.code.rel x z ↔ Covers P.code.rel y z) ∧
      (Covers P.code.rel z x ↔ Covers P.code.rel z y) := by
  constructor
  · intro e z
    constructor
    · rw [← covers_iff P x z,← covers_iff P y z,e]
    · rw [← covers_iff P z x,← covers_iff P z y,e]
  · intro h
    refine (same_class P x y).mpr fun z => ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
    · exact ⟨fun e => move P x z e y (fun i => (h i).1.mp) z (fun _ t => t),
        fun e => move P y z e x (fun i => (h i).1.mpr) z (fun _ t => t)⟩
    · exact ⟨fun e => move P z x e z (fun _ t => t) y (fun i => (h i).2.mp),
        fun e => move P z y e z (fun _ t => t) x (fun i => (h i).2.mpr)⟩

theorem class_minimum {m : ℕ} {q : Fin P.code.N → Fin m} {G : Fin m → Fin m → Prop}
    (eq : ∀ x y, G (q x) (q y) ↔ Covers P.code.rel x y) :
    (quotient P).code.N ≤ m := by
  let f := fun i : Fin (quotient P).code.N => q (embed P i)
  have inj : Function.Injective f := by
    intro i j h
    have e : q (embed P i) = q (embed P j) := h
    have twin : project P (embed P i) = project P (embed P j) := by
      apply (directed_twins P _ _).mpr
      intro z
      constructor
      · rw [← eq (embed P i) z,← eq (embed P j) z,e]
      · rw [← eq z (embed P i),← eq z (embed P j),e]
    exact (project_embed P i).symm.trans (twin.trans (project_embed P j))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

theorem size_twice : (quotient (quotient P)).code.N = (quotient P).code.N := by
  apply Nat.le_antisymm (size_le (quotient P))
  apply class_minimum P (q := fun x => project (quotient P) (project P x))
    (G := Covers (quotient (quotient P)).code.rel)
  exact fun x y => (covers_iff (quotient P) _ _).trans (covers_iff P x y)

end HasseJump.Clique.Search.Profiles
