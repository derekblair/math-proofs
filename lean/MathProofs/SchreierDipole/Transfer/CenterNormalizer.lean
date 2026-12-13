import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.EquivFin

/- Adapted from the PR 155 checkpoint CenterNormalizer.lean. -/
namespace SchreierDipole.Transfer
namespace CenterNormalizer

variable {G X : Type*} [Group G]

def orbital (S : G →* Equiv.Perm X) : Setoid X where
  r x y := ∃ z : Subgroup.center G, S z x = y
  iseqv := by
    constructor
    · intro x; exact ⟨1, by simp⟩
    · rintro x y ⟨z, hz⟩
      refine ⟨z⁻¹, ?_⟩
      rw [← hz, Subgroup.coe_inv, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    · rintro x y w ⟨z, hz⟩ ⟨a, ha⟩
      refine ⟨a*z, ?_⟩
      rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, hz, ha]

abbrev Q (S : G →* Equiv.Perm X) := Quotient (orbital S)
def q (S : G →* Equiv.Perm X) (x : X) : Q S := Quotient.mk _ x

lemma commute_apply (S : G →* Equiv.Perm X) (z : Subgroup.center G)
    (g : G) (x : X) : S g (S z x) = S z (S g x) := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, (Subgroup.mem_center_iff.mp z.property g),
    map_mul, Equiv.Perm.mul_apply]

def qmap (S : G →* Equiv.Perm X) (f : X → X)
    (h : ∀ x y, (orbital S).r x y → (orbital S).r (f x) (f y)) : Q S → Q S :=
  Quotient.map f h

def qperm (S : G →* Equiv.Perm X) (f : Equiv.Perm X)
    (h : ∀ x y, (orbital S).r x y → (orbital S).r (f x) (f y))
    (h' : ∀ x y, (orbital S).r x y → (orbital S).r (f.symm x) (f.symm y)) :
    Equiv.Perm (Q S) where
  toFun := qmap S f h
  invFun := qmap S f.symm h'
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h x => change q S (f.symm (f x)) = q S x; rw [Equiv.symm_apply_apply]
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h x => change q S (f (f.symm x)) = q S x; rw [Equiv.apply_symm_apply]

def action (S : G →* Equiv.Perm X) : G →* Equiv.Perm (Q S) where
  toFun g := qperm S (S g)
    (by rintro x y ⟨z, rfl⟩; exact ⟨z, (commute_apply S z g x).symm⟩)
    (by
      rintro x y ⟨z, rfl⟩
      change ∃ z' : Subgroup.center G, S z' ((S g).symm x) = (S g).symm (S z x)
      refine ⟨z, ?_⟩
      apply (S g).injective
      rw [commute_apply S z g, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  map_one' := by
    ext z
    induction z using Quotient.inductionOn with
    | h x => change q S ((S 1) x) = q S x; rw [map_one]; rfl
  map_mul' g h := by
    ext z
    induction z using Quotient.inductionOn with
    | h x => change q S ((S (g*h)) x) = q S (S g (S h x)); rw [map_mul]; rfl

theorem quotient_transitive (S : G →* Equiv.Perm X)
    (trans : ∀ x y, ∃ g, S g x = y) (x y : Q S) :
    ∃ g : G, action S g x = y := by
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      obtain ⟨g, hg⟩ := trans a b
      exact ⟨g, congrArg (q S) hg⟩

theorem quotient_image_pgroup (p : Nat) (hp : IsPGroup p G)
    (S : G →* Equiv.Perm X) : IsPGroup p (action S).range :=
  hp.of_surjective (action S).rangeRestrict (action S).rangeRestrict_surjective

lemma mem_center_equiv (T : G ≃* G) (z : G) (hz : z ∈ Subgroup.center G) :
    T z ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨a, rfl⟩ := T.surjective g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz a]

def descend (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) : Equiv.Perm (Q S) :=
  qperm S F
    (by
      rintro x y ⟨z, rfl⟩
      exact ⟨⟨T z, mem_center_equiv T z z.property⟩, (norm z x).symm⟩)
    (by
      rintro x y ⟨z, rfl⟩
      refine ⟨⟨T.symm z, mem_center_equiv T.symm z z.property⟩, ?_⟩
      apply F.injective
      rw [norm, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

theorem descend_mk (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x)) (x : X) :
    descend S F T norm (q S x) = q S (F x) := rfl

theorem descend_norm (S : G →* Equiv.Perm X) (F : Equiv.Perm X) (T : G ≃* G)
    (norm : ∀ g x, F (S g x) = S (T g) (F x))
    (g : G) (x : Q S) :
    descend S F T norm (action S g x) = action S (T g) (descend S F T norm x) := by
  induction x using Quotient.inductionOn with
  | h x => exact congrArg (q S) (norm g x)

theorem quotient_card_lt [Finite X] (S : G →* Equiv.Perm X)
    (faith : Function.Injective S) (p : Nat) [Fact p.Prime] [Nontrivial G] [Finite G]
    (hp : IsPGroup p G) : Nat.card (Q S) < Nat.card X := by
  classical
  have surj : Function.Surjective (q S) := by
    intro z
    induction z using Quotient.inductionOn with
    | h x => exact ⟨x,rfl⟩
  have : Finite (Q S) := Finite.of_surjective _ surj
  have := hp.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center G)
  have notInj : ¬Function.Injective (q S) := by
    intro hi
    have H : S z = 1 := by
      ext x
      have he : q S x = q S (S z x) := Quotient.sound ⟨z, rfl⟩
      exact (hi he).symm
    have Hz := faith (H.trans (map_one S).symm)
    exact hz (Subtype.ext Hz)
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Q S)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective _ surj notInj

end CenterNormalizer
end SchreierDipole.Transfer
