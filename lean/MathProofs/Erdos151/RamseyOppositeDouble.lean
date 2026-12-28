import MathProofs.Erdos151.RamseyOppositeDistinct

/-! Count doubles meeting just one block, separating those with
one contact from those with two. No more than five doubles are
possible for a three plus two split with short intersections. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full HighSix.Tight

def extra (A : SimpleGraph Point) (L : Point → Label) (K : Label) :=
  (repeated A L K).filter fun d => (neighborsIn A (triples L) d).card ≤ 2

theorem extra_cost (p : Five A L) (k : K.card = 3) :
    2*(extra A L K).card ≤ (block L K).card ∧
    ((block L K).card ≤ 3 → (extra A L K).card = 0 ∨
      ((block L K).card = 3 ∧ (sixes A).card ≠ 6)) := by
  refine ⟨(Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _))).trans (p.repeated_le k),?_⟩
  intro small
  by_cases z : (extra A L K).card = 0
  · exact .inl z
  obtain ⟨x,i⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨u,n⟩ := mem_filter.mp i
  have h := p.distinct_small k small u
  exact .inr ⟨h.1,fun six => by have := h.2 six; omega⟩

private theorem unique_side (p : Five A L) (k : K.card = 3)
    (cover : block L K ∪ block L J = triples L) {d : Point}
    (i : d ∈ twice L) (many : 2 ≤ (neighborsIn A (triples L) d).card)
    (out : d ∉ fit L J) : d ∈ extra A L K := by
  have inc : neighborsIn A (triples L) d ⊆ neighborsIn A (block L K) d := by
    intro x m
    obtain ⟨j,e⟩ := mem_neighbors.mp m
    exact mem_neighbors.mpr ⟨(mem_union.mp (cover.symm.subset j)).resolve_right
      (fun t => out (mem_filter.mpr ⟨i,side_opposite p.rows e t⟩)),e⟩
  have rep := p.twice_inside i (many.trans (card_le_card inc))
  refine mem_filter.mpr ⟨rep,?_⟩
  obtain ⟨a,u⟩ := card_pos.mp (show 0 < (L d).card by rw [mem_two.mp i]; decide)
  have away (x) (m : x ∈ neighborsIn A (triples L) d) : a ∉ L x :=
    disjoint_left.mp (p.rows.apart _ _ (mem_neighbors.mp m).2) u
  by_cases l : a ∈ K
  · refine (card_le_card ?_).trans (p.copies (other_three k))
    intro x m
    exact mem_cls.mpr ((mem_block.mp (mem_neighbors.mp (inc m)).1).resolve_left
      (fun e => away x m (by rw [e]; exact l)))
  refine (card_le_card ?_).trans (p.copies k)
  intro x m
  exact mem_cls.mpr ((mem_block.mp (mem_neighbors.mp (inc m)).1).resolve_right
    (fun e => away x m (by rw [e,mem_other]; exact l)))

theorem account_doubles (p : Five A L) (g : Grid L K J) :
    (twice L).card ≤ (singles A L).card + (fit L K ∩ fit L J).card +
      (extra A L K).card + (extra A L J).card := by
  let U := singles A L ∪ (fit L K ∩ fit L J)
  have sub : twice L ⊆ (U ∪ extra A L K) ∪ extra A L J := by
    intro d i
    by_cases one : (neighborsIn A (triples L) d).card = 1
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨i,one⟩)))
    have := card_pos.mpr (p.hit d (mem_two.mp i))
    by_cases j : d ∈ fit L J
    · by_cases k : d ∈ fit L K
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨k,j⟩)))
      exact mem_union_right _ (p.unique_side (J := K) g.j (by rw [union_comm,g.cover]) i (by omega) k)
    exact mem_union_left _ (mem_union_right _ (p.unique_side g.k g.cover i (by omega) j))
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le U (extra A L K)
  have : U.card ≤ (singles A L).card + (fit L K ∩ fit L J).card := card_union_le _ _
  omega

end Erdos151.MarkSums.WalkDeficit.Five
