import MathProofs.Erdos151.RamseyFiveSilent

/-! The only possible silent double would join the smaller groups.
The resulting eleven vertices force seven edges between them.
Two other partners and coverage of a third row then exceed the
degree budget of a smaller group. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

variable {v : Fin 6} (h : TwoSmall A L w v)
include h

theorem Frozen.TwoSmall.label (m : z ∈ twice L) (no : Silent A L z) : L z = {w,v} := by
  have p : v ∈ L z := by
    by_contra u
    exact h.only_shared (mem_filter.mpr ⟨m,u⟩) no
  have q : w ∈ L z := by
    by_contra u
    exact h.flip.only_shared (mem_filter.mpr ⟨m,u⟩) no
  exact (eq_of_subset_of_card_le (insert_subset q (singleton_subset_iff.mpr p))
    (by rw [(mem_filter.mp m).2,card_pair_eq_two_iff.mpr h.ne])).symm

theorem Frozen.TwoSmall.alone (m : z ∈ twice L) (no : Silent A L z) (x) (u : x ∈ (twice L).erase z) :
    1 ≤ (neighborsIn A (blank L) x).card := by
  by_contra! bad
  have silent : Silent A L x := by unfold Silent; omega
  have r := h.repeated (mem_erase.mp u).1 (h.label (mem_erase.mp u).2 silent) (h.label m no)
  unfold Silent at no
  omega

theorem Frozen.TwoSmall.six_hits : 6 ≤ links A (twice L) (blank L) := by
  by_cases all : ∀ x ∈ twice L, ¬ Silent A L x
  · have t := all_hits all
    rw [links_flip,h.pairs7] at t
    omega
  push Not at all
  obtain ⟨x,u,no⟩ := all
  have r := sum_le_sum (h.alone u no)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem u,h.pairs7] at r
  rw [links,← add_sum_erase _ _ u]
  omega

theorem Frozen.TwoSmall.exact_hits :
    mass A (blank L) = 4 ∧ links A (blank L) (group L w) = 3 ∧
    links A (twice L) (blank L) = 6 ∧ ∀ i ∈ rest w v, links A (blank L) (group L i) = 6 := by
  have := h.room
  have := h.low
  have := h.three
  have := h.flip.three
  have := h.full_sum
  have := h.six_hits
  refine ⟨by omega,by omega,by omega,?_⟩
  intro i m
  have r := sum_le_sum (s := (rest w v).erase i) fun k u => h.six k (mem_erase.mp u).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,h.size] at r
  have t := h.room
  rw [← add_sum_erase _ _ m] at t
  have := h.six i m
  omega

theorem Frozen.TwoSmall.seven_edges (m : z ∈ twice L) (no : Silent A L z) :
    7 ≤ links A (group L w) (group L v) := by
  have r := h.lower h.ne (h.label m no) (Subset.refl _) (fun x t e =>
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp no)) ⟨x,mem_neighbors.mpr ⟨t,e⟩⟩)
  have d := disjoint_union_right.mpr ⟨blank_disjoint L w,blank_disjoint L v⟩
  have ab := groups_disjoint (L := L) h.ne
  have low := (edge_bounds 4 (by decide) r).2
  rw [card_union_of_disjoint d,card_union_of_disjoint ab,h.blanks5,h.first,h.second] at low
  change 30 ≤ _ at low
  rw [links_join d,links_join ab,← links_self A (group L w),← links_self A (group L v),
    links_independent (h.private_part w).2,links_independent (h.private_part v).2,links_split ab,
    h.exact_hits.1,h.exact_hits.2.1,h.flip.exact_hits.2.1] at low
  omega

theorem Frozen.TwoSmall.partner (m : z ∈ twice L) (no : Silent A L z)
    {x} (p : x ∈ (through L w).erase z) :
    ∃ i ∈ rest w v, L x = {w,i} ∧ 5 ≤ links A (group L w) (group L i) := by
  obtain ⟨d,u⟩ := mem_erase.mp p
  obtain ⟨t,r⟩ := mem_filter.mp u
  have xm : x ∈ (twice L).erase z := mem_erase.mpr ⟨d,t⟩
  have upper : (neighborsIn A (blank L) x).card ≤ 1 := by
    have q := sum_le_sum (s := ((twice L).erase z).erase x) fun i e =>
      h.alone m no i (mem_erase.mp e).2
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem xm,card_erase_of_mem m,h.pairs7] at q
    have k := h.exact_hits.2.2.1
    rw [links,← add_sum_erase _ _ m,← add_sum_erase _ _ xm] at k
    omega
  obtain ⟨i,e⟩ := card_eq_one.mp (show ((L x).erase w).card = 1 by
    rw [card_erase_of_mem r,(mem_filter.mp t).2])
  have lab : L x = {w,i} := by rw [← e,insert_erase r]
  have iw := (mem_erase.mp (show i ∈ (L x).erase w by rw [e]; simp)).1
  have iv : i ≠ v := by
    rintro rfl
    have := h.repeated d lab (h.label m no)
    unfold Silent at no
    omega
  have im : i ∈ rest w v := mem_erase.mpr ⟨iv,mem_erase.mpr ⟨iw,mem_univ _⟩⟩
  have cost := h.full_price iw.symm lab (h.full i im)
  rw [h.blanks5,h.first,h.exact_hits.2.2.2 i im] at cost
  exact ⟨i,im,lab,by omega⟩

theorem Frozen.TwoSmall.impossible : False := by
  obtain ⟨z,m,no⟩ : ∃ z ∈ twice L, Silent A L z := by
    by_contra! hit
    have t := all_hits hit
    rw [h.pairs7,links_flip,h.exact_hits.2.2.1] at t
    omega
  have zm : z ∈ through L w := mem_filter.mpr ⟨m,by rw [h.label m no]; simp⟩
  obtain ⟨x,p,y,q,ne⟩ := one_lt_card.mp (show 1 < ((through L w).erase z).card by
    rw [card_erase_of_mem zm,h.through_size]; decide)
  obtain ⟨i,im,ex,ei⟩ := h.partner m no p
  obtain ⟨j,jm,ey,ej⟩ := h.partner m no q
  have d : i ≠ j := by
    rintro rfl
    have t := h.duplicate ne (ex.trans ey.symm)
      (mem_filter.mp (mem_filter.mp (mem_erase.mp p).2).1).2 (a := i) (by rw [ex]; simp)
    rw [h.full _ im] at t
    omega
  have j' : j ∈ (rest w v).erase i := mem_erase.mpr ⟨d.symm,jm⟩
  obtain ⟨a,t⟩ := card_pos.mp (show 0 < (((rest w v).erase i).erase j).card by
    rw [card_erase_of_mem j',card_erase_of_mem im,h.size]; decide)
  have am := (mem_erase.mp (mem_erase.mp t).2).2
  have aw := (mem_erase.mp (mem_erase.mp am).2).1
  have r := h.row_space h.cover aw
  have rem := sum_le_sum (s := (((rest w v).erase i).erase j).erase a) fun k u =>
    h.gap k (mem_erase.mp (mem_erase.mp (mem_erase.mp u).2).2).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem t,card_erase_of_mem j',card_erase_of_mem im,h.size] at rem
  have a' : a ∈ univ.erase w := (mem_erase.mp am).2
  have eq := add_sum_erase (univ.erase w) (fun k => links A (group L w) (group L k)) a'
  rw [← add_sum_erase _ _ h.vm] at eq
  change _ + _ = _ + ∑ k ∈ rest w v, links A (group L w) (group L k) at eq
  rw [← add_sum_erase _ _ im,← add_sum_erase _ _ j',← add_sum_erase _ _ t] at eq
  have := h.seven_edges m no
  rw [h.first,h.exact_hits.2.1] at r
  omega

end Erdos151
