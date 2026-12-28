import MathProofs.Erdos151.RamseyHighSixCross

/-! The six crossing doubles would need at least six edges into the two fitting doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem cross_cap (p : Full A L) (k : K.card = 3) (all : block L K = triples L)
    (six : (cross L K).card = 6) (i : x ∈ fit L K) :
    (neighborsIn A (cross L K) x).card ≤ 2 := by
  have side {J : Label} (j : J.card = 3) (inc : L x ⊆ J)
      (miss : ∀ z ∈ cross L K, ¬ OnSide (L z) J) :
      (neighborsIn A (cross L K) x).card ≤ 2 := by
    have one : (J \ L x).card = 1 := by
      rw [card_sdiff_of_subset inc,j,mem_two.mp (mem_filter.mp i).1]
    obtain ⟨a,m⟩ := card_pos.mp (show 0 < (J \ L x).card by omega)
    refine le_trans (card_le_card ?_) (p.cross_count k all six a)
    intro z n
    obtain ⟨c,e⟩ := mem_neighbors.mp n
    obtain ⟨b,u,v⟩ := not_subset.mp (show ¬ L z ⊆ other J from fun h => miss z c (.inr h))
    have w : b ∈ J \ L x := mem_sdiff.mpr ⟨by simpa using v,
      fun t => disjoint_left.mp (p.rows.apart _ _ e) t u⟩
    exact mem_filter.mpr ⟨c,by rw [card_le_one_iff.mp one.le m w]; exact u⟩
  rcases (mem_filter.mp i).2 with u|u
  · exact side k u fun _ n => p.cross_miss n
  exact side (other_three k) u fun _ n s => p.cross_miss n (by simpa using s.flip)

theorem no_one (p : Full A L) (k : K.card = 3) (big : (block L K).card = 6)
    (size : (fit L K).card = 2) : False := by
  have all := eq_of_subset_of_card_le (block_sub (L := L) k) (by rw [big,p.six])
  let F := fit L K
  let C := cross L K
  have sub : F ⊆ twice L := filter_subset _ _
  have six : C.card = 6 := by
    change (twice L \ fit L K).card = 6
    rw [card_sdiff_of_subset sub,p.eight,size]
  have low (x) (i : x ∈ C) : 4 ≤ (neighborsIn A (twice L) x).card := by
    have zero : neighborsIn A (triples L) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y m
      obtain ⟨t,e⟩ := mem_neighbors.mp m
      exact p.cross_miss i (side_opposite p.rows e (all.symm ▸ t : y ∈ block L K))
    have := p.need x
    rw [zero,card_empty,mem_two.mp (mem_sdiff.mp i).1] at this
    omega
  have l := sum_le_sum low
  rw [sum_const,smul_eq_mul,six] at l
  change 6*4 ≤ links A C (twice L) at l
  have r := sum_le_sum (s := F) fun _ i => p.cross_cap k all six i
  rw [sum_const,smul_eq_mul,show F.card = 2 from size] at r
  change links A F C ≤ 2*2 at r
  have join : C ∪ F = twice L := sdiff_union_of_subset sub
  have eq := links_split (G := A) (U := C) (show Disjoint C F from sdiff_disjoint)
  rw [join,links_self,links_flip A C F] at eq
  have cap := LowPairs.mass_bound p.rows.thin.tf C
  rw [six] at cap
  omega

end Full

end Erdos151.MarkSums.HighSix
