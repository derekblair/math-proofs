import MathProofs.Erdos151.RamseySixLonePool

/-! At equality a double crossing the larger block has at most one available double neighbor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks Full

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Tight

set_option maxHeartbeats 1000000 in
theorem Grid.lone (g : Grid L K J) (p : Tight A L) (b : (block L K).card = 5)
    (eq : L x = other J) (rest : triples L \ block L K = {x}) : False := by
  obtain ⟨five,all,one,⟨d,m,cross⟩,t,u,out⟩ := g.lone_pools p b eq rest
  obtain ⟨dt,tk⟩ := mem_filter.mp u
  obtain ⟨dd,dk⟩ := mem_filter.mp m
  have away : d ∉ fit L J := fun h => g.common_pool all h dk
  have hit := card_le_card (union_subset tk (show K ∩ J ⊆ K from inter_subset_left))
  have := card_union_add_card_inter (L t) (K ∩ J)
  have := mem_two.mp dt
  have := g.size
  have := g.k
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (L t ∩ (K ∩ J)).card by omega)
  obtain ⟨ta,h⟩ := mem_inter.mp i
  have emptyJ (w) (r : w ∈ triples L) (no : ¬ OnSide (L w) K) (q : a ∈ L w) : False := by
    have v : w ∈ triples L \ block L K := mem_sdiff.mpr ⟨r,fun n => no (side_of_block n)⟩
    rw [rest,mem_singleton] at v
    rw [v,eq] at q
    exact mem_other.mp q (mem_inter.mp h).2
  obtain ⟨z,j,miss,za⟩ := g.saturation p one h emptyJ
  have zj : z ∈ pool L J := by rw [all]; exact j
  obtain ⟨dz,inc⟩ := mem_filter.mp zj
  have off : ¬ OnSide (L z) K := fun s => miss (mem_filter.mpr ⟨dz,s⟩)
  have two : 2 ≤ (neighborsIn A (twice L) z).card := by
    have sub : neighborsIn A (triples L) z ⊆ {x} := by
      rw [← rest]
      intro w n
      obtain ⟨r,e⟩ := mem_neighbors.mp n
      exact mem_sdiff.mpr ⟨r,fun v => off (side_opposite p.rows e v)⟩
    have cap := card_le_card sub
    rw [card_singleton] at cap
    have := p.need z
    rw [mem_two.mp dz] at this
    omega
  have no : ¬ A.Adj z d := by
    obtain ⟨r,rz,rk⟩ := not_subset.mp (show ¬ L z ⊆ K from fun v => off (.inl v))
    obtain ⟨s,sd,sj⟩ := not_subset.mp cross
    have same := card_le_one_iff.mp g.small_cell (mem_inter.mpr ⟨mem_other.mpr rk,inc rz⟩)
      (mem_inter.mpr ⟨dk sd,by simpa using sj⟩)
    exact fun e => disjoint_left.mp (p.rows.apart _ _ e) rz (by rw [same]; exact sd)
  have sub : insert d (insert t (fit L J)) ⊆ twice L \ neighborsIn A (twice L) z := by
    refine insert_subset (mem_sdiff.mpr ⟨dd,fun n => no (mem_neighbors.mp n).2⟩)
      (insert_subset (mem_sdiff.mpr ⟨dt,fun n =>
        disjoint_left.mp (p.rows.apart _ _ (mem_neighbors.mp n).2) za ta⟩) ?_)
    rw [← all]
    intro w v
    obtain ⟨dw,l⟩ := mem_filter.mp v
    refine mem_sdiff.mpr ⟨dw,fun n => ?_⟩
    have cap := card_le_card (union_subset inc l)
    rw [card_union_of_disjoint (p.rows.apart _ _ (mem_neighbors.mp n).2),
      mem_two.mp dz,mem_two.mp dw,g.j] at cap
    omega
  have ne : d ≠ t := by
    rintro rfl
    exact mem_other.mp (dk ta) (tk ta)
  have diff : d ∉ insert t (fit L J) := fun r => (mem_insert.mp r).elim ne away
  have cap := card_le_card sub
  rw [card_insert_of_notMem diff,card_insert_of_notMem out,five,
    card_sdiff_of_subset (filter_subset _ _),p.eight] at cap
  omega

theorem no_lone (p : Tight A L) (k : K.card = 3) (b : (block L K).card = 5) : False := by
  have n : (triples L \ block L K).card = 1 := by
    rw [card_sdiff_of_subset (block_sub k),p.six,b]
  obtain ⟨x,rest⟩ := card_eq_one.mp n
  have i : x ∈ triples L \ block L K := by rw [rest]; simp
  have j := mem_triple.mp (mem_sdiff.mp i).1
  have cover : block L K ∪ block L (L x) = triples L := by
    refine Subset.antisymm (union_subset (block_sub k) (block_sub j)) ?_
    intro z m
    by_cases u : z ∈ block L K
    · exact mem_union_left _ u
    have v : z ∈ triples L \ block L K := mem_sdiff.mpr ⟨m,u⟩
    rw [rest,mem_singleton] at v
    rw [v]
    exact mem_union_right _ (self_block _ _)
  rcases orient j (outside_side k i) with a|a
  · have g : Grid L K (L x) := ⟨k,j,a,cover⟩
    exact g.flip.lone p (by rw [block_other,b]) (other_other (L x)).symm (by rw [block_other,rest])
  have g : Grid L (other K) (L x) := ⟨other_three k,j,a,by rw [block_other,cover]⟩
  have turn := g.flip
  rw [other_other] at turn
  exact turn.lone p b (other_other (L x)).symm rest

end Tight

end Erdos151.MarkSums.HighSix
