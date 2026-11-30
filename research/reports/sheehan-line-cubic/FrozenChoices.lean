import Mathlib

namespace FrozenChoices

variable {V : Type*} [Fintype V] [DecidableEq V]

def Frozen (locked : Finset V) (t : V → Bool) :=
  { f : V → Bool // ∀ i ∈ locked, f i = t i }

def freeEquiv (locked : Finset V) (t : V → Bool) :
    Frozen locked t ≃ ({i : V // i ∉ locked} → Bool) where
  toFun f i := f.val i.val
  invFun g := ⟨fun i => if h : i ∈ locked then t i else g ⟨i,h⟩, by
    intro i hi
    simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ locked
    · simpa [hi] using (f.property i hi).symm
    · simp [hi]
  right_inv g := by
    funext i
    simp [i.property]

theorem frozen_count (locked : Finset V) (t : V → Bool) :
    Nat.card (Frozen locked t) = 2^(Fintype.card V - locked.card) := by
  rw [Nat.card_congr (freeEquiv locked t), Nat.card_eq_fintype_card]
  rw [Fintype.card_fun]
  have h : Fintype.card {i : V // i ∉ locked} = Fintype.card V - locked.card := by
    simpa using Fintype.card_subtype_compl (fun i : V => i ∈ locked)
  simp [h]

theorem free_two_choices (m d : Nat) (h : d < m) :
    2 ≤ 2^(m-d) := by
  have hn : 1 ≤ m-d := by omega
  simpa using Nat.pow_le_pow_right (by decide : 0<2) hn

#print axioms frozen_count
#print axioms free_two_choices
end FrozenChoices
