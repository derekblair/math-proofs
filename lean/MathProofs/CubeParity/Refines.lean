import Mathlib.Tactic

/-!
# Integer weights and their refinements

We use multisets to make coordinate permutations implicit. A pair of
weights of the same parity is parametrized by its half-sum and
half-difference. A zero weight can be discarded by restriction to a facet.
-/

namespace CubeParity

/-- Squared Euclidean norm of a finite family of natural weights. -/
def weightSq (s : Multiset ℕ) : ℕ := (s.map fun w => w ^ 2).sum

@[simp] theorem weightSq_cons (a : ℕ) (s : Multiset ℕ) :
    weightSq (a ::ₘ s) = a ^ 2 + weightSq s := by
  simp [weightSq]

@[simp] theorem weightSq_zero : weightSq 0 = 0 := by
  simp [weightSq]

/-- Finite sequences of Wang's four-way and pair refinements and deletion of zeros. -/
inductive Refines : Multiset ℕ → Multiset ℕ → Prop
  | refl (s) : Refines s s
  | trans {s t u} : Refines s t → Refines t u → Refines s u
  | four (b : ℕ) (s : Multiset ℕ) (hb : 0 < b) :
      Refines ((2 * b) ::ₘ s) (b ::ₘ b ::ₘ b ::ₘ b ::ₘ s)
  | pair (u v : ℕ) (s : Multiset ℕ) (hv : 0 < v) (hu : v < u) :
      Refines ((u + v) ::ₘ (u - v) ::ₘ s) (u ::ₘ u ::ₘ v ::ₘ v ::ₘ s)
  | drop (s : Multiset ℕ) : Refines (0 ::ₘ s) s

theorem Refines.sq_eq {s t : Multiset ℕ} (h : Refines s t) : weightSq s = weightSq t := by
  induction h with
  | refl => rfl
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | four => simp only [weightSq_cons]; ring
  | pair u v s _ hu =>
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hu.le
    simp only [weightSq_cons, Nat.add_sub_cancel_left]
    ring
  | drop => simp

end CubeParity
