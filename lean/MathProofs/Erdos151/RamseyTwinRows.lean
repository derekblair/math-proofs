import MathProofs.Erdos151.RamseyOffBudget

/-! Four doubles outside a row with two private vertices would
all have to use the same second short group. They fill that row
and miss every blank, so its private part must cover every blank. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}


variable (h : SixTwenty A L)
include h

theorem Frozen.SixTwenty.second (two : (group L w).card = 2) :
    ∃ i, i ≠ w ∧ (group L i).card ≤ 3 := by
  by_contra! no
  have t := sum_le_sum (s := univ.erase w) fun i u =>
    (show 4 ≤ (group L i).card from no i (mem_erase.mp u).1)
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have p := h.count
  rw [private_total,← add_sum_erase _ _ (mem_univ w)] at p
  omega

theorem Frozen.SixTwenty.all_off (two : (group L w).card = 2) : ∀ z ∈ offRow L w, Silent A L z := by
  obtain ⟨y,t,no⟩ := off_silent (lt_of_le_of_lt (h.off_bound two)
    (lt_of_lt_of_le (by decide : 2 < 4) (h.off_many two)))
  obtain ⟨i,j,ne,iw,jw,lab⟩ := off_pair t
  have total := (h.tight two ne iw jw lab no).2
  intro x m
  have k := single_le_sum (f := fun u => (neighborsIn A (blank L) u).card)
    (fun _ _ => Nat.zero_le _) m
  exact Nat.eq_zero_of_le_zero (k.trans total.le)

theorem Frozen.SixTwenty.uses (two : (group L w).card = 2) (aw : a ≠ w) (small : (group L a).card ≤ 3)
    (m : z ∈ offRow L w) : a ∈ L z := by
  obtain ⟨i,j,d,iw,jw,lab⟩ := off_pair m
  have t := (h.tight two d iw jw lab (h.all_off two z m)).1
  by_contra out
  rw [lab,mem_insert,mem_singleton,not_or] at out
  have im : i ∈ univ.erase w := mem_erase.mpr ⟨iw,mem_univ _⟩
  have jm : j ∈ (univ.erase w).erase i :=
    mem_erase.mpr ⟨d.symm,mem_erase.mpr ⟨jw,mem_univ _⟩⟩
  have am : a ∈ ((univ.erase w).erase i).erase j :=
    mem_erase.mpr ⟨out.2,mem_erase.mpr ⟨out.1,mem_erase.mpr ⟨aw,mem_univ _⟩⟩⟩
  have u := sum_le_sum (s := (((univ.erase w).erase i).erase j).erase a)
    fun k _ => h.private_cap k
  rw [sum_const,smul_eq_mul,card_erase_of_mem am,card_erase_of_mem jm,card_erase_of_mem im,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
  have p := h.count
  rw [private_total,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ im,
    ← add_sum_erase _ _ jm,← add_sum_erase _ _ am] at p
  omega

theorem Frozen.SixTwenty.twin (two : (group L w).card = 2) (aw : a ≠ w) (small : (group L a).card ≤ 3) :
    (group L a).card = 2 ∧ 6 ≤ links A (blank L) (group L a) := by
  have sub : group L a ∪ offRow L w ⊆ row L a := by
    intro x m
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp m with p|p
    · rw [(mem_filter.mp p).2]
      exact mem_singleton_self _
    exact h.uses two aw small p
  have d : Disjoint (group L a) (offRow L w) := by
    apply disjoint_left.mpr
    intro x p q
    have u := (mem_filter.mp (mem_filter.mp q).1).2
    rw [(mem_filter.mp p).2,card_singleton] at u
    omega
  have upper := card_le_card sub
  rw [card_union_of_disjoint d,h.length] at upper
  have := h.off_many two
  have := h.low a
  have eq := eq_of_subset_of_card_le sub (by rw [h.length,card_union_of_disjoint d]; omega)
  have each (x) (m : x ∈ blank L) : 1 ≤ (neighborsIn A (group L a) x).card := by
    obtain ⟨y,u⟩ := h.covers a x m
    obtain ⟨v,e⟩ := mem_neighbors.mp u
    rw [← eq] at v
    rcases mem_union.mp v with p|p
    · exact card_pos.mpr ⟨y,mem_neighbors.mpr ⟨p,e⟩⟩
    have no := h.all_off two y p
    have pos := card_pos.mpr (show (neighborsIn A (blank L) y).Nonempty from
      ⟨x,mem_neighbors.mpr ⟨m,e.symm⟩⟩)
    unfold Silent at no
    omega
  have r := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,h.six] at r
  exact ⟨by omega,r⟩

theorem Frozen.SixTwenty.groups (i) : 3 ≤ (group L i).card := by
  by_contra! bad
  have two : (group L i).card = 2 := by have := h.low i; omega
  obtain ⟨j,ne,s⟩ := h.second two
  obtain ⟨size,cost⟩ := h.twin two ne s
  have jm : j ∈ univ.erase i := mem_erase.mpr ⟨ne,mem_univ _⟩
  have u := sum_le_sum (s := (univ.erase i).erase j) fun k _ => h.line k
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem jm,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
  have p := h.count
  rw [private_total,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ jm] at p
  have bd := h.reserved h.covers i
  rw [h.six,← add_sum_erase _ _ jm] at bd
  have lo := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.six] at lo
  change 6 ≤ mass A (blank L) at lo
  omega

end Erdos151
