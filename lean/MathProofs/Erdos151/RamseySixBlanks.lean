import MathProofs.Erdos151.RamseyMarkWeights
import MathProofs.Erdos151.RamseyReserve

/-! Six blanks have at most 48 incidences. At least six are internal.
Twenty private vertices require at least another 32. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem private_cost_six (h : Rows A L) (six : (blank L).card = 6) :
    4 * (once L).card ≤ links A (once L) (blank L) + 48 := by
  have each (i : Fin 6) (_ : i ∈ univ) :
      4 * (group L i).card ≤ links A (group L i) (blank L) + 8 := by
    rw [links_flip]
    have := h.private_cap i
    by_cases four : (group L i).card = 4
    · have := h.full_contacts four
      omega
    by_cases three : (group L i).card = 3
    · have := h.miss_three three
      omega
    omega
  have cost := sum_le_sum each
  rw [← mul_sum,← Frozen.private_total,sum_add_distrib,← links_groups (group_partition L),
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at cost
  exact cost

theorem blank_contact_budget (h : Rows A L) {T : Finset Point}
    (big : ∀ x ∈ T, 2 ≤ (L x).card) :
    mass A (blank L) + links A (once L) (blank L) + links A (blank L) T ≤
      (blank L).card * 8 := by
  have sep : Disjoint (blank L) (once L) :=
    (disjoint_union_left.mp (Frozen.parts L).2).1
  have dis : Disjoint (blank L ∪ once L) T := by
    apply disjoint_left.mpr
    intro x i j
    have high := big x j
    rcases mem_union.mp i with b|u
    · have zero : (L x).card = 0 := (mem_filter.mp b).2
      omega
    have := mem_once.mp u
    omega
  have used : links A (blank L ∪ once L ∪ T) (blank L) ≤ links A univ (blank L) :=
    links_mono (subset_univ _)
  rw [links_add dis,links_add sep,links_self,links_flip A T,links_flip A univ] at used
  have cap := sum_le_sum (s := blank L) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at cap
  exact used.trans cap

/-- At six blanks and at least twenty singletons, any collection of
vertices carrying two or more marks receives at most ten blank contacts. -/
theorem six_blank_needs (h : Rows A L) (six : (blank L).card = 6)
    (p : 20 ≤ (once L).card) (T : Finset Point) (big : ∀ x ∈ T, 2 ≤ (L x).card) :
    links A (blank L) T ≤ 10 := by
  have cap := blank_contact_budget h big
  rw [six] at cap
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [six] at low
  change 6 ≤ mass A (blank L) at low
  have := private_cost_six h six
  omega

end Erdos151.MarkSums
