import MathProofs.Erdos151.RamseyOppositeCover

/-! For blocks of four and five vertices the charge depends only
on the order and internal degree sum. Use the exact cutoffs on
both sides, including the smaller cutoff for three copies. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen WalkDeficit.Five

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

private theorem prices : ∀ a ≤ 5, ∀ b ≤ 5, 1 ≤ a → 1 ≤ b →
    (a+b = 4 → cutoff (6-a) + cutoff (6-b) + a*(b*2) ≤ 36) ∧
    (a+b = 5 → cutoff (6-a) + cutoff (6-b) + a*(b*2) ≤ 35) :=
  by decide +kernel

theorem outside_cost (h : Rows A L) (k : K.card = 3)
    (size : (block L K).card = 4 ∨ (block L K).card = 5)
    (pos : 0 < mass A (block L K)) :
    mass A (block L K) ≤ (outside L K).card + 4 := by
  have left {J : Label} (j : J.card = 3) (m : 0 < mass A (block L J)) :
      1 ≤ (cls L J).card := by
    have := block_bridges h j
    by_contra! bad
    rw [show (cls L J).card = 0 by omega,zero_mul] at this
    omega
  have a := left k pos
  have b := left (other_three k) (by rw [block_other]; exact pos)
  have eq := block_size L K
  have := side_places h k a (by omega)
  have r := side_places h (other_three k) b (by omega)
  have := block_bridges h k
  have := side_union h k
  obtain ⟨four,five⟩ := prices (cls L K).card (by omega) (cls L (other K)).card (by omega) a b
  rcases size with u|u
  · have := four (by omega)
    omega
  have := five (by omega)
  omega

end Erdos151.MarkSums.TripleBlocks
