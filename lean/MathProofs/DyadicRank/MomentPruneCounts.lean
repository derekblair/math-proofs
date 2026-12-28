import MathProofs.DyadicRank.MomentPruneEnvelope

/-! A mask-only bound in six cardinalities. The four terms allow
arbitrary overlap between the three supports. -/
noncomputable section
namespace DyadicRank.MomentPrune
open Finset
variable {n : ℕ}

theorem block_sum (A B C D : Finset (Fin n)) :
    ∑ a, (block A B a).card * (block C D a).card = (B ∩ D).card * (A.card*C.card) := by
  have h (a : Fin n) :
      (block A B a).card * (block C D a).card =
        if a ∈ B ∩ D then A.card*C.card else 0 := by
    by_cases hb : a ∈ B <;> by_cases hd : a ∈ D <;> simp [block,hb,hd]
  simp only [h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,Nat.nsmul_eq_mul]

def crossCount (s : Masks n) :=
  let X := s.src
  let U := s.mid
  let Y := s.dst
  ((U ∩ X).card*(X.card*U.card) + U.card*(X.card*Y.card)) +
    ((Y ∩ X).card*(U.card*U.card) + (Y ∩ U).card*(U.card*Y.card))

theorem envelope_le (s : Masks n) : envelope s ≤ crossCount s := by
  calc
    _ ≤ ∑ a, ((block s.src s.mid a).card + (block s.mid s.dst a).card) *
        ((block s.mid s.src a).card + (block s.dst s.mid a).card) := by
      unfold envelope
      exact sum_le_sum fun a _ => Nat.mul_le_mul
        ((card_le_card (erase_subset a _)).trans (card_union_le _ _))
        ((card_le_card (erase_subset a _)).trans (card_union_le _ _))
    _ = _ := by
      simp only [add_mul]
      simp only [mul_add,sum_add_distrib,block_sum]
      simp [crossCount]

theorem disjoint_le (s : Masks n) (hl : Disjoint s.mid s.src) (hr : Disjoint s.dst s.mid)
    (ht : Disjoint s.dst s.src) : envelope s ≤ s.mid.card*(s.src.card*s.dst.card) := by
  simpa [crossCount,disjoint_iff_inter_eq_empty.mp hl,disjoint_iff_inter_eq_empty.mp hr,
    disjoint_iff_inter_eq_empty.mp ht] using envelope_le s

end DyadicRank.MomentPrune
