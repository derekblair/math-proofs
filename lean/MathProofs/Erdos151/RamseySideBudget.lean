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
  have sep : Disjoint (blank L) (once L) :=
    (disjoint_union_left.mp (Frozen.parts L).2).1
  have dis : Disjoint (blank L ∪ once L) T := by
    apply disjoint_left.mpr
    intro x i j
    have := big x j
    rcases mem_union.mp i with m|m
    · have := (mem_filter.mp m).2
      omega
    have := mem_once.mp m
    omega
  have used : links A (blank L ∪ once L ∪ T) (blank L) ≤ links A univ (blank L) :=
    links_mono (subset_univ _)
  rw [links_add dis,links_add sep,links_self,links_flip A T,links_flip A univ] at used
  have cap := sum_le_sum (s := blank L) fun x _ => h.thin.deg (mem_univ x)
  rw [sum_const,smul_eq_mul] at cap
  change links A (blank L) univ ≤ (blank L).card * 8 at cap
  have cost := sum_le_sum (s := univ) fun i _ => line i
  simp_rw [links_flip A (blank L)] at cost
  rw [← mul_sum,← Frozen.private_total,sum_add_distrib,← links_groups (group_partition L),
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at cost
  omega

private theorem seven_sparse_line (h : Rows A L) (seven : (blank L).card = 7)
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

theorem side_budget (h : Rows A L) (big : ∀ x ∈ T, 2 ≤ (L x).card)
    (lo : 6 ≤ (blank L).card) (high : 32 ≤ 2*(blank L).card + (once L).card) :
    links A (blank L) T < (blank L).card + 6 := by
  by_cases six : (blank L).card = 6
  · have := six_blank_needs h six (by omega) T big
    omega
  have low := (edge_bounds 3 (by decide) h.blanks).2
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

end Erdos151.MarkSums
