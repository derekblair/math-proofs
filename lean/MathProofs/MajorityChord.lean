import MathProofs.MajorityChord.Probability
import MathProofs.MajorityChord.Module
import MathProofs.MajorityChord.Six
import MathProofs.MajorityChord.Nine
import MathProofs.MajorityChord.Ten

/-! # Majority order, balance and the failure of adjacent maximization -/

namespace MajorityChord

/-- The swap inequality holds for every strict poset. At width at most two a
strict total majority order has an adjacent maximizer, provided a pair exists.
The last two conjuncts give a strict-majority counterexample in general. -/
theorem headline {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [IsStrictOrder α r] :
    (∀ x y z, Inc r x y → z ≠ x → z ≠ y →
      2 * prob r y x ≤ prob r z x + prob r y z + share r (loss r x y z)) ∧
    (∀ M, Majority r M → 2 ≤ Fintype.card α → WidthLE2 r → HasAdjacentMax r M) ∧
    Obstruction Nine.rel Nine.order 2 5 566 282 280 ∧
    ¬HasAdjacentMax Nine.rel Nine.order := by
  refine ⟨fun _ _ _ => exchange_probability r, ?_, Nine.witness, Nine.failure⟩
  intro M h hn hw
  have hlen : M.length = Fintype.card α := by
    have hs : M.toFinset = Finset.univ := by ext x; simp [h.full x]
    rw [← List.toFinset_card_of_nodup h.nodup, hs, Finset.card_univ]
  exact width_two h (hlen.symm ▸ hn) hw

end MajorityChord
