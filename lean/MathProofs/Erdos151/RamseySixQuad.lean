import MathProofs.Erdos151.RamseySixRoom
import MathProofs.Erdos151.RamseyQuadShortfall
import MathProofs.Erdos151.RamseyOuterGain

/-! At forty incidences the gain outside the positive support
is needed through 128 edges. Above that range the deletion at
a four-mark vertex would require a repeated pair. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem six_sparse_cost (p : SixBudget A L) (s : (∑ z, (L z).card) = 40)
    (ledger : SixLedger A L) (upper : mass A univ ≤ 256) :
    41 + 8*(quads L).card ≤ weighted A (fun z => extra (L z).card) := by
  have big (z) (i : z ∈ supportOf fun y => extra (L y).card) : 2 ≤ (L z).card := by
    have : 0 < (L z).card - 1 := (mem_filter.mp i).2
    omega
  have a := six_room p big
  have b := missed_gain p.toRows upper (by rw [p.six]; omega)
  have c := excess_charge p.toRows (by omega)
  have d := blank_deficit p.toRows upper
  rw [s,p.six,p.count] at c
  rw [p.six] at d
  have := ledger.1
  omega

private theorem at_most_one (p : SixBudget A L) (s : (∑ z, (L z).card) = 40)
    (i : x ∈ quads L) : (neighborsIn A (twice L) x).card ≤ 1 := by
  have count := exact_doubles p.toRows
  rw [p.six,p.count,s] at count
  have := card_pos.mpr (show (quads L).Nonempty from ⟨x,i⟩)
  apply card_le_one_iff.mpr
  intro d f a b
  by_contra ne
  apply six_pair_limit p (by omega) (mem_neighbors.mp a).1 (mem_neighbors.mp b).1 ne
  rw [quad_labels p.toRows i a,quad_labels p.toRows i b]

theorem six_small (p : SixBudget A L) (s : (∑ z, (L z).card) = 40)
    (ledger : SixLedger A L) (x : Point) : (L x).card ≤ 3 := by
  by_contra! high
  have h := p.toRows
  have four : (L x).card = 4 := by have := h.degree x; have := min_five h.thin x; omega
  have i : x ∈ quads L := mem_filter.mpr ⟨mem_univ _,four⟩
  have one := at_most_one p s i
  have cost := quad_shortfall h i
  rw [s,p.six] at cost
  obtain ⟨_,even⟩ := mass_even A univ
  have need := six_sparse_cost p s ledger (by omega)
  have := card_pos.mpr (show (quads L).Nonempty from ⟨x,i⟩)
  have bound := (quad_weight_count h four).2
  rw [extra_weight,s,p.six] at bound
  have sub : neighborsIn A ((supportOf fun y => extra (L y).card).erase x) x ⊆
      neighborsIn A (twice L) x := by
    intro y j
    obtain ⟨u,e⟩ := mem_neighbors.mp j
    have low : 0 < (L y).card - 1 := (mem_filter.mp (mem_erase.mp u).2).2
    have := quad_neighbor h i (y := y) (mem_neighbors.mpr ⟨mem_univ _,e⟩)
    exact mem_neighbors.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,e⟩
  have := card_le_card sub
  omega

end Erdos151.MarkSums.TripleBlocks
