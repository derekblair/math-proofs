import MathProofs.Erdos151.RamseyCutMissTripleRows
import MathProofs.Erdos151.RamseyHits

/-! The union of the two rows contains both doubles. Each double
contributes ten to the sum of degree, label size and spare. Restoring
the other four marks then forces at least 45 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}
  {X : Point → Finset Point}

private theorem double_charge (p : Seven127 A L) (two : (twice L).card = 2)
    {U : Finset Point} (sub : twice L ⊆ U) (pos : ∀ y ∈ U, 0 < (L y).card)
    (ten : U.card = 10) (few : mass A U ≤ 18)
    (low : 186 ≤ mass A (univ \ U) + 2 * ∑ z ∈ univ \ U, (L z).card) :
    45 ≤ ∑ z, (L z).card := by
  have each (y) (j : y ∈ U) :
      9 + (if y ∈ twice L then 1 else 0) ≤
        (neighborsIn A univ y).card + (L y).card + spare A L y := by
    have := pos y j
    simp only [twice,mem_filter,mem_univ,true_and,spare,mem_triple]
    split_ifs <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter,filter_mem_eq_inter,
    inter_eq_right.mpr sub,ten,two,sum_add_distrib,sum_add_distrib,← links] at total
  have cap := sum_le_sum_of_subset (f := spare A L) (subset_univ U)
  rw [p.budget] at cap
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have whole := sdiff_union_of_subset (subset_univ U)
  have both := links_join (G := A) dis
  have left := links_split (G := A) (U := U) dis
  have labels := sum_sdiff (f := fun z => (L z).card) (subset_univ U)
  rw [whole,p.edge] at both
  rw [whole,links_self,links_flip A U (univ \ U)] at left
  omega

set_option synthInstance.maxSize 2048 in
theorem no_two_cut_layer (ok : layerTest 9 6 30 118 134 X L false = true)
    (g : ResidualGraph 118 134 X) (p : Seven127 g.graph L) (two : (twice L).card = 2)
    (floor : 40 ≤ ∑ z, (L z).card) (i : x ∈ triples L)
    (miss : ¬ (neighborsIn g.graph (triples L) x).Nonempty) : False := by
  have q : CutMissTriple.Two g.graph L x :=
    ⟨p,two,floor,CutMissTriple.no_cover_of_layer ok p floor,i,miss⟩
  obtain ⟨r,s,ne,left,right,many,sub⟩ := q.shared_rows
  obtain ⟨ten,few,low⟩ := ten_cut ok g ne left right many
  have pos (y) (j : y ∈ row L r ∪ row L s) : 0 < (L y).card := by
    rcases mem_union.mp j with m|m
    · exact card_pos.mpr ⟨r,(mem_filter.mp m).2⟩
    exact card_pos.mpr ⟨s,(mem_filter.mp m).2⟩
  have high := double_charge p two sub pos ten few low
  have := p.two_cut_private two high i miss
  have := count_triples p.small
  have := p.size
  have := double_count L
  omega

end Erdos151.MarkSums.TripleBlocks
