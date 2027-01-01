import MathProofs.DyadicRank.StoredBuildLimits
import MathProofs.DyadicRank.StoredBuildBodySize

/-! Decide using both constructor counts before emitting the
chosen body. The local table is the same in both alternatives. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Tape.Ram (SimpleFormula)
variable {n R : ℕ}

theorem cheaper (s t : Finset (Fin n)) (p j R : ℕ) :
    SimpleFormula (body s t p j R) ∧ (body s t p j R).size+2 ≤
      min (tupleFee s.card t.card j R) (pairFee s.card t.card j R) := by
  unfold body
  split
  next h =>
    rw [min_eq_left h]
    obtain ⟨hs,hl⟩ := expand_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans_eq (by unfold tupleFee; ring)⟩
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    obtain ⟨hs,hl⟩ := direct_small s t p j R
    exact ⟨hs,(Nat.add_le_add_right hl 2).trans_eq (by unfold pairFee; ring)⟩

theorem fee_limit (a b j : ℕ) (hr : 1 ≤ R) :
    min (tupleFee a b j R) (pairFee a b j R) ≤
      4*((a+b+1)*StoredCut.volume (a+b) j R*(4*j+10)) := by
  unfold StoredCut.volume
  rcases le_total (R^j) ((a+b+1)*R) with h | h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans (le_trans ?_ (tuple_limit a b (le_refl j) hr))
    exact le_of_eq (by unfold tupleFee; ring)
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans (le_trans ?_ (direct_limit a b (le_refl j) hr))
    exact le_of_eq (by unfold pairFee; ring)

end DyadicRank.StoredBuild
