import Mathlib

namespace FoldOrbitParity

variable {A : Type*} [Fintype A] [LinearOrder A]

theorem fixed_free_even (f : A → A) (hf : Function.Involutive f)
    (hne : ∀ x, f x ≠ x) : Even (Fintype.card A) := by
  let S := Finset.univ.filter (fun x => x < f x)
  let T := Finset.univ.filter (fun x => f x < x)
  have hT : T = S.image f := by
    ext x
    simp only [S,T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      exact ⟨f x, by simpa only [hf x] using h, hf x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [hf y] using hy
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hu : S ∪ T = Finset.univ := by
    ext x
    simp only [S,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    exact lt_or_gt_of_ne (hne x).symm
  have hc : T.card = S.card := by
    rw [hT,Finset.card_image_of_injective S hf.injective]
  have hh := Finset.card_union_of_disjoint hd
  rw [hu,Finset.card_univ,hc] at hh
  exact ⟨S.card,hh⟩

/-- A parity-preserving involution acts without fixed points separately
on each active parity class if it has no fixed active labels. -/
theorem restricted_parity_even {B : Type*} [DecidableEq B] (parity : A → B)
    (f : A → A) (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x)
    (hpres : ∀ x, parity (f x) = parity x) (b : B) :
    Even (Fintype.card {x : A // parity x = b}) := by
  let F : {x : A // parity x = b} → {x : A // parity x = b} :=
    fun x => ⟨f x.1, (hpres x.1).trans x.2⟩
  exact fixed_free_even F (fun x => Subtype.ext (hf x.1))
    (fun x h => hne x.1 (congrArg Subtype.val h))

#print axioms fixed_free_even
#print axioms restricted_parity_even
end FoldOrbitParity
