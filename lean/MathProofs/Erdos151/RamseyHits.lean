import MathProofs.Erdos151.RamseyReserve

/-! With eight empty labels and eighteen private labels each group
has at least three members. Every double must then meet the empty
part, since otherwise it would give a forbidden set of size 14. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}

theorem Frozen.Rows.reserve_caps (h : Rows A L) (c : CoversBlanks A L) :
    ((blank L).card = 6 → (once L).card ≤ 21) ∧
    ((blank L).card = 7 → (once L).card ≤ 20) ∧
    ((blank L).card = 8 → (once L).card ≤ 18) := by
  have key (t : 6 ≤ (blank L).card) : ∃ a, (group L a).card ≤ 3 :=
    small_group (by have := h.blank_many t; omega)
  refine ⟨fun six => ?_,fun seven => ?_,fun eight => ?_⟩
  · obtain ⟨a,u⟩ := key six.ge
    have := h.six_reserve c six a
    omega
  · obtain ⟨a,u⟩ := key (by omega)
    have := h.seven_reserve c seven a
    omega
  · obtain ⟨a,u⟩ := key (by omega)
    have := h.eight_reserve c eight a
    omega

theorem Frozen.double_count (L : Fin 34 → Finset (Fin 6)) :
    102 ≤ (∑ x, (L x).card) + 3 * (blank L).card + 2 * (once L).card + (twice L).card := by
  have each (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      3 ≤ (L x).card + (if x ∈ blank L then 3 else 0) +
        (if x ∈ once L then 2 else 0) + if x ∈ twice L then 1 else 0 := by
    simp only [twice,blank,mem_filter,mem_univ,true_and,mem_once]
    split_ifs <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at t
  simp only [filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at t
  omega

theorem Frozen.Rows.eight_hits (h : Rows A L) (c : CoversBlanks A L)
    (eight : (blank L).card = 8) (p : (once L).card = 18) :
    (twice L).card ≤ 2 ∧ mass A univ ≤ 258 := by
  have hit (z) (m : z ∈ twice L) : 1 ≤ (neighborsIn A (blank L) z).card := by
    by_contra! empty
    obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp m).2
    have r := h.lower ne lab (Subset.refl _) (fun x v e =>
      (not_le.mpr empty) (card_pos.mpr ⟨x,mem_neighbors.mpr ⟨v,e⟩⟩))
    have d := disjoint_union_right.mpr ⟨blank_disjoint L a,blank_disjoint L b⟩
    have u := (edge_bounds 4 (by decide) r).1
    rw [card_union_of_disjoint d,card_union_of_disjoint (groups_disjoint ne)] at u
    change _ < 14 at u
    have := h.eight_reserve c eight a
    have := h.eight_reserve c eight b
    omega
  have t := sum_le_sum hit
  rw [sum_const,smul_eq_mul,mul_one] at t
  change (twice L).card ≤ links A (twice L) (blank L) at t
  rw [links_flip] at t
  have l := sum_le_sum (s := univ) fun i _ => h.eight_line eight i
  rw [← mul_sum,← private_total,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at l
  have b := (edge_bounds 3 (by decide) h.blanks).2
  rw [eight] at b
  change 20 ≤ mass A (blank L) at b
  have := h.blank_space
  have := double_count L
  have := h.budget
  omega

end Erdos151
