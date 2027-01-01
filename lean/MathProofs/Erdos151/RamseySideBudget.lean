import MathProofs.Erdos151.RamseyOffBudget
import MathProofs.Erdos151.RamseySixBlanks
import MathProofs.Erdos151.RamseySevenCost

/-! Count the blank contacts left for an arbitrary set of vertices with
at least two marks, after paying for internal edges and all six groups. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {T : Finset Point}

private theorem side_line (h : Rows A L) (big : ∀ x ∈ T, 2 ≤ (L x).card) (a b : ℕ)
    (line : ∀ i, a * (group L i).card ≤ links A (blank L) (group L i) + b) :
    mass A (blank L) + a * (once L).card + links A (blank L) T ≤
      (blank L).card * 8 + 6 * b := by
  have cap := blank_contact_budget h big
  have each (i : Fin 6) (_ : i ∈ univ) :
      a * (group L i).card ≤ links A (group L i) (blank L) + b := by
    rw [links_flip]
    exact line i
  have cost := sum_le_sum each
  rw [← mul_sum,← Frozen.private_total,sum_add_distrib,← links_groups (group_partition L),
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at cost
  omega

theorem seven_sparse_line (h : Rows A L) (seven : (blank L).card = 7)
    (few : mass A (blank L) < 16) (i : Fin 6) :
    4 * (group L i).card ≤ links A (blank L) (group L i) + 6 := by
  have := h.private_cap i
  by_cases four : (group L i).card = 4
  · have := h.full_contacts four
    omega
  by_cases three : (group L i).card = 3
  · by_contra! low
    exact (not_le.mpr few) (h.two_misses seven three (by omega))
  by_cases two : (group L i).card = 2
  · have := h.miss_two two
    omega
  omega

theorem five_side_budget (h : Rows A L) (big : ∀ x ∈ T, 2 ≤ (L x).card)
    (five : (blank L).card = 5) :
    3*(once L).card + links A (blank L) T ≤ 72 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [five] at low
  change 4 ≤ mass A (blank L) at low
  have line (i) : 3*(group L i).card ≤ links A (blank L) (group L i) + 6 := by
    have := h.private_cap i
    by_cases four : (group L i).card = 4
    · have := h.full_contacts four
      omega
    by_cases three : (group L i).card = 3
    · have := h.miss_three three
      omega
    omega
  have := side_line h big 3 6 line
  omega

theorem tight_side_budget (h : Rows A L) (big : ∀ x ∈ T, 2 ≤ (L x).card)
    (lo : 5 ≤ (blank L).card) (high : 32 ≤ 2*(blank L).card + (once L).card) :
    links A (blank L) T ≤ 10 ∧
    ((blank L).card + 3 ≤ links A (blank L) T →
      (blank L).card = 7 ∧ (once L).card = 18) := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  by_cases five : (blank L).card = 5
  · have := five_side_budget h big five
    omega
  by_cases six : (blank L).card = 6
  · rw [six] at low
    change 6 ≤ mass A (blank L) at low
    by_cases eq : mass A (blank L) = 6
    · have := side_line h big 3 4 (h.matching_line six eq)
      omega
    obtain ⟨_,even⟩ := mass_even A (blank L)
    have := blank_contact_budget h big
    have := private_cost_six h six
    omega
  by_cases seven : (blank L).card = 7
  · rw [seven] at low
    change 12 ≤ mass A (blank L) at low
    by_cases few : mass A (blank L) < 16
    · have := side_line h big 4 6 (seven_sparse_line h seven few)
      omega
    have := side_line h big 5 10 (h.seven_line seven)
    omega
  have eight : (blank L).card = 8 := by
    have := h.blanks.excludes (ramsey_four _)
    omega
  rw [eight] at low
  change 20 ≤ mass A (blank L) at low
  have := side_line h big 4 5 (h.eight_line eight)
  omega

theorem side_budget (h : Rows A L) (big : ∀ x ∈ T, 2 ≤ (L x).card)
    (lo : 6 ≤ (blank L).card) (high : 32 ≤ 2*(blank L).card + (once L).card) :
    links A (blank L) T < (blank L).card + 6 := by
  have := (tight_side_budget h big (by omega) high).1
  omega

end Erdos151.MarkSums
