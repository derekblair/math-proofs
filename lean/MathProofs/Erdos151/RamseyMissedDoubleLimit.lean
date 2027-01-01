import MathProofs.Erdos151.RamseyMissCenters

/-! A double missing every triple pays one unit and sees all
remaining payments. At a second double, triangle freedom leaves
only that one unit in its neighborhood. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem Seven127.double_limit (p : Seven127 A L) (many : 2 ≤ (twice L).card)
    (two : (L x).card = 2) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    (∑ z, (L z).card) ≤ 46 := by
  by_contra! large
  obtain ⟨own,all⟩ := p.exhaust two.ge miss
  have hit (z) (hi : 2 ≤ (L z).card) (ne : x ≠ z) :
      ∃ w ∈ neighborsIn A (triples L) z, w ≠ x := by
    have pos : (neighborsIn A (triples L) z).Nonempty := by
      by_contra no
      have e := (p.exhaust hi no).2 x ne (double_spare p.rows two)
      have pay (w) (i : w ∈ neighborsIn A univ z) :
          spare A L w ≤ if w = x then 1 else 0 := by
        by_cases eq : w = x
        · rw [if_pos eq,eq]; omega
        rw [if_neg eq]
        by_contra! paid
        exact p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ _) e
          (mem_neighbors.mp i).2 (all w eq paid)
      have bound := sum_le_sum pay
      rw [← card_filter] at bound
      have sub : ((neighborsIn A univ z).filter fun w => w = x) ⊆ {x} :=
        fun _ i => mem_singleton.mpr (mem_filter.mp i).2
      have cap := card_le_card sub
      rw [card_singleton] at cap
      have need := spare_row p.rows p.edge z
      rw [not_nonempty_iff_eq_empty.mp no,card_empty] at need
      omega
    obtain ⟨w,j⟩ := pos
    refine ⟨w,j,?_⟩
    have := mem_triple.mp (mem_neighbors.mp j).1
    rintro rfl
    omega
  obtain ⟨a,b,c,d,_,cover⟩ := centers_of_miss p.rows p.size p.small many
    (p.missed_double two miss) (by omega) hit
  have bound := two_partitions_on (S := univ \ {x}) p.rows
    (fun z i => cover z (fun e => (mem_sdiff.mp i).2 (mem_singleton.mpr e)))
    (mem_triple.mp c.mem) (mem_triple.mp d.mem)
  have sum := sum_sdiff (f := fun z => (L z).card) (subset_univ {x})
  rw [sum_singleton] at sum
  omega

end Erdos151.MarkSums.TripleBlocks
