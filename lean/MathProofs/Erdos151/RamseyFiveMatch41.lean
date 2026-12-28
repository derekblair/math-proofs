import MathProofs.Erdos151.RamseyFiveFar

/-! With only six triples in the positive support, a center can
discount the gain by five but costs six units of blank load.
Equality therefore needs three disjoint edges on the triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem rate : ∀ i ≤ 3, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 → (2 ≤ i → i = 3) →
    24 ≤ gain i d + 3*d + 4*(if i = 3 then 1 else 0) +
      5*(if d = 5 ∧ 3 ≤ i then 1 else 0) := by decide +kernel

private theorem payment (h : Rows A L) (m : mass A univ = 256)
    (size : (triples L).card = 6)
    (eq : (supportOf fun z => extra (L z).card) = triples L) :
    24 ≤ gains A L + 5*(Five127.markedFives A L).card := by
  have each (x) (i : x ∈ univ) :
      24 ≤ gain (L x).card (neighborsIn A univ x).card + 3*(neighborsIn A univ x).card +
        4*(if x ∈ triples L then 1 else 0) +
        5*(if (neighborsIn A univ x).card = 5 ∧ 3 ≤ (L x).card then 1 else 0) := by
    have only (big : 2 ≤ (L x).card) : (L x).card = 3 := by
      apply mem_triple.mp
      rw [← eq]
      exact mem_filter.mpr ⟨i,show 0 < (L x).card - 1 by omega⟩
    have small : (L x).card ≤ 3 := by
      by_contra! big
      have := only (by omega)
      omega
    simp only [mem_triple]
    exact rate _ small _ (h.thin.deg i) (min_five h.thin x) (h.degree x) only
  have pay := sum_le_sum each
  simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,← mul_sum,
    ← card_filter,filter_mem_eq_inter,univ_inter] at pay
  change 34*24 ≤ gains A L + 3*mass A univ + 4*(triples L).card +
    5*(Five127.markedFives A L).card at pay
  omega

theorem matching41 (h : Rows A L) (m : mass A univ = 256)
    (t : (blank L).card = 5) (p : (once L).card = 23) (s : (∑ x, (L x).card) = 41)
    (need : 2*(blankLoad A L + gains A L) ≤ weighted A (fun z => extra (L z).card) + 24) :
    (supportOf fun z => extra (L z).card) = triples L ∧ (triples L).card = 6 ∧
    (∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) ∧ mass A (triples L) = 6 ∧
    weighted A (fun z => extra (L z).card) = 24 ∧ 24 ≤ gains A L := by
  obtain ⟨size,center⟩ := six_triples h m t p s
  have sub := triple_support L
  have eq := (eq_of_subset_of_card_le sub (by rw [LowPairs.extra_support,t,p,size]; decide)).symm
  have split := TripleWalks.split_weight (w := fun z => extra (L z).card) A sub (by
    intro z i
    rw [eq] at i
    rw [if_pos i,mem_triple.mp i]
    rfl)
  rw [Heavy.restrict_total,eq,links_self,Finset.sdiff_self] at split
  have empty : mass A ∅ = 0 := by simp [mass]
  rw [empty,add_zero] at split
  have upper := triple_cap h t p size
  have one : (Five127.markedFives A L).card ≤ 1 :=
    card_le_one_iff.mpr fun {x y} i j => unique_center h t p (center x i) (center y j)
  have pay := payment h m size eq
  have deg := light_degree h (by omega) (by omega) (by omega)
  have zero : (Five127.markedFives A L).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z i
    have := (center z i).deg
    have := deg z (center z i).mem
    omega
  exact ⟨eq,size,deg,by omega,by omega,by omega⟩

end Erdos151.MarkSums.Five128
