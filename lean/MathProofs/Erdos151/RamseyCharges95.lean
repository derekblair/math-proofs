import MathProofs.Erdos151.RamseyBudget95

/-! A mixed pair normally earns two edges. If the rows meet
at least twice, pay for one of these edges from the intersection.
A disjoint six and eight can instead use the miss of the eight. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Charges95
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label}

def missing (L : Point → Label) (a : Fin 6) :=
  (univ \ (row L a).biUnion L).image fun b => ({a,b} : Label)

def hits (L : Point → Label) (K : Label) :=
  (univ.filter fun x => K ⊆ L x).card

private theorem mixed (long : ∀ a, 6 ≤ (row L a).card) (i : K ∈ pairs)
    (u : K ∉ (longerRows L).powersetCard 2)
    (v : K ∉ (univ \ longerRows L).powersetCard 2) :
    hasSixRow L K ∧ 13 ≤ ∑ a ∈ K, (row L a).card := by
  have two := (mem_powersetCard.mp i).2
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
  rw [sum_insert (show a ∉ ({b} : Label) by simpa using ne),sum_singleton]
  have high : 7 ≤ (row L a).card ∨ 7 ≤ (row L b).card := by
    by_contra! small
    exact v (mem_powersetCard.mpr ⟨by
      simp [longerRows,not_le.mpr small.1,not_le.mpr small.2],two⟩)
  have ha := long a
  have hb := long b
  refine ⟨?_,by omega⟩
  by_cases six : (row L b).card = 6
  · exact ⟨a,b,ne,rfl,six⟩
  refine ⟨b,a,ne.symm,pair_comm a b,?_⟩
  by_contra no
  exact u (mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,by omega⟩)),two⟩)

private theorem cheap (h : Rows A L) (six : hasSixRow L K)
    (large : 13 ≤ ∑ a ∈ K, (row L a).card) (pos : pairBonus L K ≠ 0)
    (few : hits L K ≤ 1) : bonus95 L K = 2 := by
  unfold bonus95
  apply if_pos
  refine ⟨six,?_⟩
  obtain ⟨a,b,ne,rfl,small⟩ := six
  rw [sum_insert (show a ∉ ({b} : Label) by simpa using ne),sum_singleton] at large
  have eq : hits L {a,b} = (row L a ∩ row L b).card := by
    unfold hits
    congr 1
    ext x
    simp [row]
  rw [eq] at few
  have high := h.thin.cap _ (subset_univ _) (h.row_ind a)
  have count := card_union_add_card_inter (row L a) (row L b)
  have range : 24 ≤ restoredOrder L {a,b} ∧ restoredOrder L {a,b} ≤ 26 := by
    rw [restoredOrder,TripleBlocks.row_complement,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    omega
  have no : restoredOrder L {a,b} ≠ 24 := by
    intro e
    apply pos
    simp [pairBonus,e,show DeepFloors.base 24 = 56 by decide]
  omega

theorem each (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (K : Label) (i : K ∈ pairs) :
    4 + 2*pairLoss L K ≤ 2*bonus95 L K + hits L K +
      4*(if K ∈ (longerRows L).powersetCard 2 then 1 else 0) +
      2*(if K ∈ (univ \ longerRows L).powersetCard 2 then 1 else 0) +
      4*(if K ∈ (tall L).biUnion (missing L) then 1 else 0) +
      2*(if K ∈ (tall L).powersetCard 2 then 1 else 0) := by
  have loss : pairLoss L K ≤ (if K ∈ (tall L).powersetCard 2 then 1 else 0) := by
    simp only [mem_powersetCard,(mem_powersetCard.mp i).2,and_true]
    unfold pairLoss
    split_ifs <;> omega
  by_cases u : K ∈ (longerRows L).powersetCard 2
  · rw [if_pos u]; omega
  by_cases zero : pairBonus L K = 0
  · obtain ⟨a,m,b,j,rfl⟩ := (bad_pair h p long i zero).resolve_left u
    have miss : ({a,b} : Label) ∈ (tall L).biUnion (missing L) :=
      mem_biUnion.mpr ⟨a,m,mem_image.mpr ⟨b,j,rfl⟩⟩
    rw [if_pos miss]; omega
  have base : 1 ≤ bonus95 L K := by unfold bonus95; split <;> omega
  by_cases v : K ∈ (univ \ longerRows L).powersetCard 2
  · rw [if_pos v]; omega
  by_cases few : hits L K ≤ 1
  · obtain ⟨six,large⟩ := mixed long i u v
    have := cheap h six large zero few
    omega
  omega

end Erdos151.MarkSums.Charges95
