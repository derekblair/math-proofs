import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators
namespace ShadowBound

/-- Weighted pointwise mass bound for a fixed Fourier support. All units
can be scaled to integers; no use of quantum Hilbert spaces in this lemma. -/
theorem support_mass {I : Type} (s : Finset I) (ω : I → ℕ)
    (level cap : ℕ) (hs : s.card ≤ level)
    (hw : ∀ i ∈ s, ω i ≤ cap) :
    (∑ i ∈ s, ω i) ≤ level * cap := by
  calc
    (∑ i ∈ s, ω i) ≤ ∑ _ ∈ s, cap := Finset.sum_le_sum hw
    _ = s.card * cap := by simp
    _ ≤ level * cap := Nat.mul_le_mul_right _ hs

/-- Mixture of sparse Fourier supports with weights after conditioning a
classical transcript, and an independent hidden-address distribution. -/
theorem sparse_mixture {I L : Type} (labels : Finset L)
    (support : L → Finset I) (ω : I → ℕ) (w : L → ℕ) (Q cap : ℕ)
    (hs : ∀ a ∈ labels, (support a).card ≤ Q)
    (hw : ∀ i, ω i ≤ cap) :
    (∑ a ∈ labels, w a * (∑ i ∈ support a, ω i)) ≤
      (∑ a ∈ labels, w a) * (Q * cap) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun a ha => Nat.mul_le_mul_left _
    (support_mass (support a) ω Q cap (hs a ha) (fun i _ => hw i)))

/-- Adding (possibly cancelling) one Fourier excitation at a chosen cell
never increases support by more than one. -/
theorem one_excitation {I : Type} [DecidableEq I] (before after : Finset I)
    (x : I) (h : ∀ i ∈ after, i = x ∨ i ∈ before) :
    after.card ≤ before.card + 1 := by
  have hinc : after ⊆ insert x before := by
    intro i hi
    simpa only [Finset.mem_insert] using h i hi
  calc
    after.card ≤ (insert x before).card := Finset.card_le_card hinc
    _ ≤ before.card + 1 := Finset.card_insert_le _ _

/-- Dynamic union bound: the changed-address set is contained in the union
of all active shadow map images plus a challenge set. -/
theorem active_union {I J : Type} [DecidableEq I]
    (maps : Finset J) (sets : J → Finset I) (challenge : Finset I)
    (cap : ℕ) (h : ∀ j ∈ maps, (sets j).card ≤ cap) :
    ((maps.biUnion sets) ∪ challenge).card ≤ maps.card * cap + challenge.card := by
  have hu : (maps.biUnion sets).card ≤ maps.card * cap := by
    calc
      (maps.biUnion sets).card ≤ ∑ j ∈ maps, (sets j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ maps, cap := Finset.sum_le_sum h
      _ = _ := by simp
  calc
    ((maps.biUnion sets) ∪ challenge).card ≤ (maps.biUnion sets).card + challenge.card := Finset.card_union_le _ _
    _ ≤ maps.card * cap + challenge.card := Nat.add_le_add_right hu _

#print axioms support_mass
#print axioms sparse_mixture
#print axioms one_excitation
#print axioms active_union
end ShadowBound
