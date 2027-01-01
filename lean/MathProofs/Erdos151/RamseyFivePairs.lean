import MathProofs.Erdos151.RamseyPartner

/-! Five blanks, 23 private vertices. Every silent double uses the
mark of the three-element group. The edges out of this group pay
for the distinct partners of all silent doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

structure Frozen.FiveBudget (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6))
    (w : Fin 6) : Prop extends Rows A L where
  covers : CoversBlanks A L
  five : (blank L).card = 5
  groups : oneSmall L w

variable (h : FiveBudget A L w)
include h

theorem Frozen.FiveBudget.six (d : a ≠ w) : 6 ≤ links A (blank L) (group L a) := by
  have := h.full_contacts (h.groups.2 a d)
  have := h.five
  omega

theorem Frozen.FiveBudget.four : mass A (blank L) = 4 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.five] at low
  change 4 ≤ mass A (blank L) at low
  have up := h.reserved h.covers w
  have t := sum_le_sum (s := univ.erase w) fun _ m => h.six (mem_erase.mp m).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  rw [h.five] at up
  obtain ⟨_,even⟩ := mass_even A (blank L)
  omega

theorem Frozen.FiveBudget.meet (x) (m : x ∈ twice L) (no : Silent A L x) : w ∈ L x := by
  obtain ⟨i,j,ne,lab⟩ := card_eq_two.mp (mem_filter.mp m).2
  by_contra miss
  rw [lab,mem_insert,mem_singleton,not_or] at miss
  have iw := Ne.symm miss.1
  have jw := Ne.symm miss.2
  have cost := (h.silent_cost ne lab no).2
  rw [h.five,h.groups.2 i iw,h.groups.2 j jw] at cost
  have im : i ∈ univ.erase w := mem_erase.mpr ⟨iw,mem_univ _⟩
  have jm : j ∈ (univ.erase w).erase i := mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨jw,mem_univ _⟩⟩
  have extra := sum_le_sum (s := ((univ.erase w).erase i).erase j)
    fun _ u => h.six (mem_erase.mp (mem_erase.mp (mem_erase.mp u).2).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem jm,card_erase_of_mem im,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at extra
  have t := h.reserved h.covers w
  rw [h.five,← add_sum_erase _ _ im,← add_sum_erase _ _ jm] at t
  omega

theorem Frozen.FiveBudget.room :
    links A (blank L) (group L w) + (∑ i ∈ univ.erase w, links A (blank L) (group L i)) +
      links A (blank L) (twice L) ≤ 36 := by
  have t := h.blank_space
  rw [h.four,h.five,← add_sum_erase _ _ (mem_univ w)] at t
  omega

theorem Frozen.FiveBudget.price (u : a ∈ partners A L w) :
    11 ≤ links A (blank L) (group L w) + links A (blank L) (group L a) ∧
    6 + links A (blank L) (twice L) ≤ links A (group L w) (group L a) ∧
    links A (blank L) (twice L) ≤ 1 := by
  obtain ⟨m,x,lab,no⟩ := mem_filter.mp u
  have d := (mem_erase.mp m).1
  have cost := (h.silent_cost d.symm lab no).2
  have three := h.groups.1
  have four := h.groups.2 a d
  have edge := h.twelve_edges d.symm lab no (by rw [three,four,h.five])
  rw [h.five,three,four,h.four] at cost
  rw [h.four] at edge
  have extra := sum_le_sum (s := (univ.erase w).erase a)
    fun _ v => h.six (mem_erase.mp (mem_erase.mp v).2).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin] at extra
  have r := h.room
  rw [← add_sum_erase _ _ m] at r
  omega

theorem Frozen.FiveBudget.sum_price (k : ℕ) (p : k ≤ links A (blank L) (twice L)) :
    links A (blank L) (group L w) + 10 + (partners A L w).card * (4 + k) ≤ 24 := by
  have each (i) (m : i ∈ univ.erase w) : 2 + (if i ∈ partners A L w then 4 + k else 0) ≤
      links A (group L w) (group L i) := by
    split
    · have := (h.price ‹_›).2.1
      omega
    · have t := h.pair_edges (mem_erase.mp m).1.symm
      rw [h.groups.1,h.groups.2 i (mem_erase.mp m).1] at t
      omega
  have t := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show partners A L w ⊆ univ.erase w from filter_subset _ _),sum_const,smul_eq_mul] at t
  have u := h.group_space w
  rw [h.groups.1] at u
  omega

theorem Frozen.FiveBudget.pairs : (twice L).card ≤ 3 := by
  have t := h.partner_count h.groups h.meet
  have r := h.miss_three h.groups.1
  rw [h.five] at r
  by_cases two : 2 ≤ links A (blank L) (twice L)
  · have none : (partners A L w).card = 0 := by
      by_contra! pos
      obtain ⟨i,m⟩ := card_pos.mp (by omega : 0 < (partners A L w).card)
      have := (h.price m).2.2
      omega
    have u := h.room
    have extra := sum_le_sum (s := univ.erase w) fun _ m => h.six (mem_erase.mp m).1
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at extra
    omega
  by_cases one : 1 ≤ links A (blank L) (twice L)
  · have := h.sum_price 1 (by omega)
    omega
  have := h.sum_price 0 (by omega)
  omega

end Erdos151
