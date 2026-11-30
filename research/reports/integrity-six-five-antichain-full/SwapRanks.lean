import Mathlib

namespace SwapRanks

variable {P : Type*} [DecidableEq P]

def valid (R : P → P → Prop) (f : P → ℕ) : Prop :=
  ∀ x y, R x y → f x < f y

def minimal (R : P → P → Prop) (x : P) : Prop := ∀ y, ¬ R y x
def maximal (R : P → P → Prop) (x : P) : Prop := ∀ y, ¬ R x y

theorem swap_min_max {R : P → P → Prop} {f : P → ℕ} {a b : P}
    (ha : minimal R a) (hb : maximal R b)
    (h : valid R f) (hf : f b < f a) :
    valid R (f ∘ Equiv.swap a b) := by
  intro x y hr
  have hxy := h x y hr
  have hx : x ≠ b := fun e => hb y (e ▸ hr)
  have hy : y ≠ a := fun e => ha x (e ▸ hr)
  simp only [Function.comp_apply]
  by_cases hxa : x=a
  · subst x
    rw [Equiv.swap_apply_left]
    by_cases hyb : y=b
    · subst y
      rw [Equiv.swap_apply_right]
      exact hf
    · rw [Equiv.swap_apply_of_ne_of_ne hy hyb]
      omega
  · rw [Equiv.swap_apply_of_ne_of_ne hxa hx]
    by_cases hyb : y=b
    · subst y
      rw [Equiv.swap_apply_right]
      omega
    · rwa [Equiv.swap_apply_of_ne_of_ne hy hyb]

theorem swap_two_min {R : P → P → Prop} {f : P → ℕ} {u v : P}
    (hu : minimal R u) (hv : minimal R v)
    (h : valid R f) (hf : f u < f v)
    (hClear : ∀ y, R u y → f v < f y) :
    valid R (f ∘ Equiv.swap u v) := by
  intro x y hr
  have hxy := h x y hr
  have hyu : y ≠ u := fun e => hu x (e ▸ hr)
  have hyv : y ≠ v := fun e => hv x (e ▸ hr)
  simp only [Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
  by_cases hxu : x=u
  · subst x
    rw [Equiv.swap_apply_left]
    exact hClear y hr
  · by_cases hxv : x=v
    · subst x
      rw [Equiv.swap_apply_right]
      omega
    · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Every successor of u factors through a support anchor of u, and any
anchor also above v would already be after v. Thus a rank-clear differing
support suffices for the swap. The argument allows non-anchor successors. -/
theorem differing_support_suffices {R : P → P → Prop} {f : P → ℕ}
    {u v : P} {A : P → Prop} (h : valid R f) (hinj : Function.Injective f)
    (hu : minimal R u) (hv : minimal R v) (hbefore : f u < f v)
    (factor : ∀ y, R u y → ∃ a, A a ∧ R u a ∧ (a=y ∨ R a y))
    (clear : ∀ a, A a → R u a → ¬ R v a → ¬ f a < f v) :
    valid R (f ∘ Equiv.swap u v) := by
  apply swap_two_min hu hv h hbefore
  intro y hy
  obtain ⟨a,hA,hua,hab⟩ := factor y hy
  have hva : f v < f a := by
    by_cases hr : R v a
    · exact h v a hr
    · have hne : a ≠ v := fun e => hv u (e ▸ hua)
      have heq : f a ≠ f v := fun e => hne (hinj e)
      have hnlt := clear a hA hua hr
      omega
  rcases hab with rfl|hr
  · exact hva
  · exact hva.trans (h a y hr)

theorem blocker_strictly_over_third {wins losses blocked total : ℕ}
    (partition : wins+losses = total)
    (swapInjection : wins ≤ losses+blocked)
    (strongWin : 2*total < 3*wins) :
    total < 3*blocked := by omega

theorem minimum_before_maximum {wins losses total : ℕ}
    (partition : wins+losses = total)
    (swapInjection : losses ≤ wins) :
    total ≤ 2*wins := by omega

/-- The union bound underlying strong-majority transitivity, in exact
finite counts rather than floating-point probabilities. -/
theorem intersection_strictly_over_third {Ω : Type*} [DecidableEq Ω]
    (L A B C : Finset Ω) (hA : A ⊆ L) (hB : B ⊆ L)
    (hC : A ∩ B ⊆ C)
    (strongA : 2*L.card < 3*A.card)
    (strongB : 2*L.card < 3*B.card) :
    L.card < 3*C.card := by
  have hU := Finset.card_le_card (Finset.union_subset hA hB)
  have hI := Finset.card_le_card hC
  have h := Finset.card_union_add_card_inter A B
  omega

#print axioms swap_min_max
#print axioms swap_two_min
#print axioms differing_support_suffices
#print axioms blocker_strictly_over_third
#print axioms intersection_strictly_over_third
end SwapRanks
