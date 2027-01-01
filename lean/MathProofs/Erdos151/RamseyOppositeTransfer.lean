import MathProofs.Erdos151.RamseyOppositeEndpoint

/-! At six blanks, a cell with four entries forces two doubles
in the opposite cell. Applying this in both directions would
require nine entries in eight places. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit.Five
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K J : Label}
open HighSix HighSix.Full HighSix.Tight

def loadCell (L : Point → Label) (K J : Label) :=
  (cls L K).card + (cls L J).card + (pool L (K ∩ J)).card

variable {X : Point → Finset Point}

set_option synthInstance.maxSize 2048 in
theorem send_two (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (p : Five r.graph L) (six : 6 ≤ (blank L).card)
    (g : Grid L K J) (two : (block L K).card = 2)
    (high : 4 ≤ loadCell L K J) :
    loadCell L K J ≤ 4 ∧ 2 ≤ (pool L (other K ∩ other J)).card := by
  obtain ⟨a,b,ne,u,v,bound⟩ := cell_places g
  change loadCell L K J ≤ _ at bound
  have le (w) (i : w ∈ K ∩ J) : (row L w).card ≤ 7 := by
    have := cell_row p.rows g.k g.j (p.cover g.cover) w i
    have := g.size
    omega
  have left := le a u
  have right := le b v
  obtain ⟨ten,few,low⟩ := ten_cut ok r ne left right (high.trans bound)
  have := card_union_add_card_inter (row L a) (row L b)
  refine ⟨by omega,?_⟩
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (cls L K).card by rw [p.one_copy g.k two]; decide)
  have both : x ∈ row L a ∩ row L b := by
    have t : K ⊆ L x := (mem_cls.mp i).symm.subset
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,t (mem_inter.mp u).1⟩,
      mem_filter.mpr ⟨mem_univ _,t (mem_inter.mp v).1⟩⟩
  have price := p.union_price _ _ (common_isolated p.rows both) (a := a) (b := b) rfl ten few low
  have need := p.endpoint_need g.k two i
  unfold rest at need
  have := p.endpoint_pool g two i
  omega

set_option synthInstance.maxSize 2048 in
theorem transfer (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (p : Five r.graph L) (six : 6 ≤ (blank L).card)
    (g : Grid L K J) (two : (block L K).card = 2) (three : (block L J).card = 3) :
    (fit L K ∩ fit L J).card ≤ 1 := by
  have k := p.one_copy g.k two
  have other : (block L (other K)).card = 2 := by rwa [block_other]
  have l := p.one_copy g.flip.k other
  have m := p.copies g.j
  have n := p.copies g.flip.j
  have left := send_two ok r p six g two
  have right := send_two ok r p six g.flip other
  rw [other_other,other_other] at right
  rw [block_size] at three
  unfold loadCell at left right
  have := cell_pools g
  omega

set_option synthInstance.maxSize 2048 in
theorem six_blanks (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (p : Five r.graph L) (six : 6 ≤ (blank L).card) :
    (∑ z, (L z).card) ≤ 43 := by
  obtain ⟨U,V,g,sep⟩ := p.grid
  have n := card_union_of_disjoint sep
  rw [g.cover,p.size] at n
  have := p.proper g.k
  have := p.proper g.j
  by_cases a : (block L U).card = 4
  · exact (p.four_block g.k a).1
  by_cases b : (block L V).card = 4
  · exact (p.four_block g.j b).1
  have overlap : (fit L U ∩ fit L V).card ≤ 1 := by
    by_cases two : (block L U).card = 2
    · exact transfer ok r p six g two (by omega)
    have rev : Grid L V U := ⟨g.j,g.k,by rw [inter_comm,g.size],by rw [union_comm,g.cover]⟩
    rw [inter_comm]
    exact transfer ok r p six rev (by omega) (by omega)
  have := p.double_count
  rcases p.tree_counts g sep with h|h <;> omega

end Erdos151.MarkSums.WalkDeficit.Five
