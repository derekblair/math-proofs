import MathProofs.Erdos151.RamseyOppositeCount

/-! The two-vertex component has one copy on each side. At an
endpoint all but two of its neighboring doubles have to belong
to the opposite two-mark cell. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full HighSix.Tight

theorem one_copy (p : Five A L) (k : K.card = 3) (two : (block L K).card = 2) :
    (cls L K).card = 1 := by
  have le {V : Label} (v : V.card = 3) (n : (block L V).card = 2) : (cls L V).card ≤ 1 := by
    by_contra! big
    have sz := le_antisymm (p.copies v) big
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp sz
    obtain ⟨z,i,_⟩ := p.common_copy v ne eq
    have := card_pos.mpr (show (cls L (other V)).Nonempty from ⟨z,i⟩)
    rw [block_size] at n
    omega
  have := le k two
  have := le (other_three k) (by rwa [block_other])
  rw [block_size] at two
  omega

theorem endpoint_pool (p : Five A L) (g : Grid L K J) (two : (block L K).card = 2)
    {x : Point} (i : x ∈ cls L K) :
    (neighborsIn A univ x ∩ twice L).card ≤ 2 + (pool L (other K ∩ other J)).card := by
  let S := neighborsIn A univ x ∩ singles A L
  have few : S.card ≤ 2 := (p.few_independent (show S ⊆ singles A L from inter_subset_right)
    ((neighbors_independent p.rows.thin.tf (mem_univ x)).subset inter_subset_left)).1
  have sub : neighborsIn A univ x ∩ twice L ⊆ S ∪ pool L (other K ∩ other J) := by
    intro d m
    obtain ⟨adj,u⟩ := mem_inter.mp m
    have e := (mem_neighbors.mp adj).2
    have opp := near_triple p.rows e
    rw [mem_cls.mp i] at opp
    by_cases one : (neighborsIn A (triples L) d).card = 1
    · exact mem_union_left _ (mem_inter.mpr ⟨adj,mem_filter.mpr ⟨u,one⟩⟩)
    have many : 2 ≤ (neighborsIn A (triples L) d).card := by
      have := card_pos.mpr (p.hit d (mem_two.mp u))
      omega
    have side : OnSide (L d) J := by
      by_contra out
      have hit : neighborsIn A (triples L) d ⊆ neighborsIn A (block L K) d := by
        intro y n
        obtain ⟨j,t⟩ := mem_neighbors.mp n
        exact mem_neighbors.mpr ⟨(mem_union.mp (g.cover.symm.subset j)).resolve_right
          (fun b => out (side_opposite p.rows t b)),t⟩
      have r := p.twice_inside u (many.trans (card_le_card hit))
      have := (p.distinct_small g.k (by omega) r).1
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨u,(g.flip.cell (mem_two.mp u) opp side.flip).subset⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right few _)

theorem endpoint_need (p : Five A L) (k : K.card = 3) (two : (block L K).card = 2)
    {x : Point} (i : x ∈ cls L K) : 4 ≤ rest A L x := by
  have need := p.triple (block_sub k (mem_union_left _ i))
  rw [p.distribute] at need
  have := card_le_card (opposite_class p.rows k i)
  have := p.one_copy (other_three k) (by rwa [block_other])
  omega

end Erdos151.MarkSums.WalkDeficit.Five
