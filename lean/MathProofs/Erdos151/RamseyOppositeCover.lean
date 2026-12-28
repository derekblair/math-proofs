import MathProofs.Erdos151.RamseyOppositePairs
import MathProofs.Erdos151.RamseyWalkSquare

/-! A complementary block uses up places on both sides. Count the
union of the two sets that can be extended by all copies on one side.
A blank outside both sets must witness a missing opposite pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen WalkDeficit.Five

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

theorem side_places (h : Rows A L) (k : K.card = 3)
    (_lo : 1 ≤ (cls L K).card) (hi : (cls L K).card ≤ 4) :
    (kept A L K).card < cutoff (6 - (cls L K).card) :=
  (edge_bounds _ (by omega) (adjoin_class (U := kept A L K) h k
    (show 6 ≤ 6 - (cls L K).card + (cls L K).card by omega)
    (fun _ i => (mem_filter.mp i).2))).1

theorem side_union (h : Rows A L) (k : K.card = 3) :
    34 ≤ (outside L K).card + (block L K).card +
      ((kept A L K).card + (kept A L (other K)).card) +
      (bridges A (cls L K) (cls L (other K))).card := by
  let U := kept A L K ∪ kept A L (other K)
  let B := bridges A (cls L K) (cls L (other K))
  have cover : univ ⊆ ((outside L K ∪ block L K) ∪ U) ∪ B := by
    intro x _
    by_cases out : ¬ OnSide (L x) K
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,out⟩)))
    have side := not_not.mp out
    by_cases small : (L x).card ≤ 2
    · by_cases pos : 0 < (L x).card
      · exact mem_union_left _ (mem_union_right _ (mem_union.mpr
          (side.imp (kept_nonblank h small pos) (kept_nonblank h small pos))))
      have sub (J : Label) : L x ⊆ J := by
        rw [card_eq_zero.mp (show (L x).card = 0 by omega)]
        exact empty_subset _
      by_cases left : ∀ y ∈ cls L K, ¬ A.Adj x y
      · exact mem_union_left _ (mem_union_right _ (mem_union_left _
          (mem_filter.mpr ⟨mem_univ _,small,sub _,left⟩)))
      by_cases right : ∀ y ∈ cls L (other K), ¬ A.Adj x y
      · exact mem_union_left _ (mem_union_right _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ _,small,sub _,right⟩)))
      push Not at left right
      obtain ⟨a,i,u⟩ := left
      obtain ⟨b,j,v⟩ := right
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,i,mem_biUnion.mpr
        ⟨b,j,mem_label.mpr ⟨mem_univ _,u.symm,v.symm⟩⟩⟩)
    apply mem_union_left
    apply mem_union_left
    apply mem_union_right
    rw [mem_block]
    have := other_three k
    exact side.imp (fun i => eq_of_subset_of_card_le i (by omega))
      (fun i => eq_of_subset_of_card_le i (by omega))
  have total := card_le_card cover
  rw [card_univ,Fintype.card_fin] at total
  have := card_union_le ((outside L K ∪ block L K) ∪ U) B
  have := card_union_le (outside L K ∪ block L K) U
  have := card_union_le (outside L K) (block L K)
  have bound : U.card ≤ (kept A L K).card + (kept A L (other K)).card := card_union_le _ _
  omega

end Erdos151.MarkSums.TripleBlocks
