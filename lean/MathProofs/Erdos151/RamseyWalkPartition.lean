import MathProofs.Erdos151.RamseyWalkCeiling
import MathProofs.Erdos151.RamseyBlockSplit
import MathProofs.Erdos151.RamseySideCover

/-! At excess six the triples coincide with the sixes. They span
too many edges to split into two blocks. Every double crossing
their unique partition must be a seven missing all sixes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem triples_are_sixes (h : Rows A L) (m : mass A univ = 252)
    (e : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) :
    Balance A ∧ triples L = sixes A := by
  have charge := deletion_charge h
  rw [m] at charge
  have small (x) : (L x).card ≤ 3 := by
    by_contra! big
    have := min_five h.thin x
    have := h.degree x
    have := card_pos.mpr (show (quads L).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    omega
  have size : (triples L).card = 6 := by have := count_triples small; omega
  have sub : triples L ⊆ low A := by
    intro y i
    have := h.degree y
    have := mem_triple.mp i
    exact mem_low.mpr (by omega)
  have p := balance h.thin m (size.ge.trans (card_le_card sub))
  refine ⟨p,eq_of_subset_of_card_le ?_ (p.six.le.trans size.ge)⟩
  intro y i
  exact mem_sixes.mpr (le_antisymm (mem_low.mp (sub i)) (p.floor y))

theorem single_block (h : Rows A L) (p : Balance A) (eq : triples L = sixes A) :
    ∃ K : Label, K.card = 3 ∧ block L K = triples L := by
  have six : (triples L).card = 6 := by rw [eq,p.six]
  have many : 12 ≤ mass A (triples L) := by rw [eq]; exact p.twelve
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < (triples L).card by omega)
  have k := mem_triple.mp i
  have sub := block_sub (L := L) k
  refine ⟨L x,k,eq_of_subset_of_card_le sub ?_⟩
  by_contra! short
  have := card_pos.mpr (show (block L (L x)).Nonempty from ⟨x,self_block L x⟩)
  have := card_sdiff_add_card_eq_card sub
  have := small_block h sub (by omega) (by omega)
  have := small_block h (show triples L \ block L (L x) ⊆ triples L from sdiff_subset)
    (by omega) (by omega)
  have := block_split h k (triples L) (Subset.refl _) sub
  omega

theorem partition_ceiling (h : Rows A L) (p : Balance A) (eq : triples L = sixes A) :
    (∑ x, (L x).card) ≤ 40 := by
  obtain ⟨K,k,all⟩ := single_block h p eq
  let C := univ.filter fun y => ¬ OnSide (L y) K
  have out (y) (i : y ∈ C) : (L y).card = 2 ∧ y ∈ sevens A := by
    have cross := (mem_filter.mp i).2
    have d := h.degree y
    have := p.floor y
    have size : (L y).card = 2 := by
      by_cases one : (L y).card ≤ 1
      · exact (cross (side_small K one)).elim
      by_contra ne
      have j : y ∈ triples L := mem_triple.mpr (by omega)
      exact cross (side_of_block (all.symm.subset j))
    have ne : (neighborsIn A univ y).card ≠ 6 := by
      intro six
      have := mem_triple.mp (eq.symm.subset (mem_sixes.mpr six))
      omega
    exact ⟨size,mem_sevens.mpr (by omega)⟩
  have miss (y) (i : y ∈ C) : (neighborsIn A (sixes A) y).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z j
    obtain ⟨s,a⟩ := mem_neighbors.mp j
    exact (mem_filter.mp i).2 (side_opposite h a (all.symm.subset (eq.symm.subset s)))
  have bound := p.misses (C := C) (fun y i => (out y i).2) miss
  have side (y) (j : y ∉ C) : OnSide (L y) K := by
    by_contra no
    exact j (mem_filter.mpr ⟨mem_univ _,no⟩)
  have t := one_partition h k C side
  rw [sum_congr (s₁ := C) rfl (fun y i => (out y i).1),sum_const,smul_eq_mul] at t
  omega

end Erdos151.MarkSums.WalkDeficit
