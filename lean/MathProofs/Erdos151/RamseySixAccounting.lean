import MathProofs.Erdos151.RamseySixPlaces

/-! Charge each blank with a place left, then charge it again
if it misses every small group. At least three different blanks
with room would force six or eight internal incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixBlanks
open Frozen EightBlanks

variable {A : SimpleGraph Point} {L : Point → Label} {z : Point}

def missesAll (A : SimpleGraph Point) (L : Point → Label) :=
  (blank L).filter fun z => ∀ i ∈ smallMarks L, (neighborsIn A (group L i) z).card = 0

theorem places (p : SixBudget A L) :
    mass A (blank L) + links A (blank L) (once L) + (freeBlanks A L).card +
      (missesAll A L).card ≤ 48 := by
  have line (x) (m : x ∈ blank L) :
      used A L x + (if x ∈ freeBlanks A L then 1 else 0) +
        (if x ∈ missesAll A L then 1 else 0) ≤ 8 := by
    have cap : used A L x ≤ 8 := by
      rw [← used_eq]
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (p.thin.deg (mem_univ x))
    by_cases i : x ∈ missesAll A L
    · have := miss_all p (z := x) (mem_filter.mp i).2
      rw [if_pos i]
      split <;> omega
    rw [if_neg i]
    simp only [freeBlanks,mem_filter,m,true_and]
    split <;> omega
  have total := sum_le_sum line
  have sub : freeBlanks A L ⊆ blank L := filter_subset _ _
  have inc : missesAll A L ⊆ blank L := filter_subset _ _
  simp only [used,sum_add_distrib,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    inter_eq_right.mpr inc,sum_const,smul_eq_mul,p.six] at total
  exact total

theorem small_cost (p : SixBudget A L) :
    24 + (∑ i ∈ smallMarks L, cost A L i) ≤ links A (blank L) (once L) := by
  have line (i) (j : i ∈ univ \ smallMarks L) : 8 ≤ cost A L i := by
    have ne : (group L i).card ≠ 3 := fun eq =>
      (mem_sdiff.mp j).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have := p.low i
    have := p.six
    have := p.full_contacts (a := i) (by have := p.private_cap i; omega)
    unfold cost
    omega
  have total := sum_le_sum line
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    three_small p] at total
  have eq := sum_sdiff (f := cost A L) (subset_univ (smallMarks L))
  unfold cost at eq total ⊢
  rw [group_sum] at eq
  omega

structure Crowded (A : SimpleGraph Point) (L : Point → Label) : Prop extends SixBudget A L where
  many : 3 ≤ (freeBlanks A L).card

theorem Crowded.bounds (p : Crowded A L) :
    (mass A (blank L) = 6 ∧ (freeBlanks A L).card = 3 ∧
      (missesAll A L).card = 0 ∧ ∀ i ∈ smallMarks L, cost A L i = 5) ∨
    (mass A (blank L) = 8 ∧ (∑ i ∈ smallMarks L, cost A L i) +
      (freeBlanks A L).card + (missesAll A L).card ≤ 16) := by
  have := places p.toSixBudget
  have := small_cost p.toSixBudget
  have := p.many
  have low := (edge_bounds 3 (by decide) p.blanks).2
  rw [p.six] at low
  change 6 ≤ mass A (blank L) at low
  by_cases eq : mass A (blank L) = 6
  · have line (i) (j : i ∈ smallMarks L) : 5 ≤ cost A L i := by
      have := p.toRows.matching_line p.six eq i
      rw [(mem_filter.mp j).2] at this
      unfold cost
      omega
    have all := sum_le_sum line
    rw [sum_const,smul_eq_mul,three_small p.toSixBudget] at all
    refine .inl ⟨eq,by omega,by omega,?_⟩
    intro i j
    by_contra ne
    have strict := sum_lt_sum line ⟨i,j,lt_of_le_of_ne (line i j) ne.symm⟩
    rw [sum_const,smul_eq_mul,three_small p.toSixBudget] at strict
    omega
  have line (i) (j : i ∈ smallMarks L) : 4 ≤ cost A L i := by
    have := p.line i
    rw [(mem_filter.mp j).2] at this
    unfold cost
    omega
  have all := sum_le_sum line
  rw [sum_const,smul_eq_mul,three_small p.toSixBudget] at all
  obtain ⟨_,even⟩ := mass_even A (blank L)
  exact .inr ⟨by omega,by omega⟩

end Erdos151.MarkSums.SixBlanks
