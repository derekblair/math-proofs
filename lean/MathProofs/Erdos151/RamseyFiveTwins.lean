import MathProofs.Erdos151.RamseyFullPartners

/-! A single private group below four cannot support the double
counts at either of the two remaining five-blank endpoints. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.Rows.five_out (h : Rows A L) (c : CoversBlanks A L)
    (five : (blank L).card = 5) (full : ∀ i, i ≠ w → (group L i).card = 4) :
    (offRow L w).card ≤ links A (offRow L w) (blank L) ∧
      links A (offRow L w) (blank L) ≤ 1 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [five] at low
  change 4 ≤ mass A (blank L) at low
  have bd := h.reserved_off c w
  rw [five] at bd
  have per (a) (u : a ∈ univ.erase w) : 6 ≤ links A (blank L) (group L a) := by
    have := h.full_contacts (full a (mem_erase.mp u).1)
    omega
  have t := sum_le_sum per
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  refine ⟨?_,by omega⟩
  by_contra! bad
  obtain ⟨x,m,no⟩ := off_silent bad
  obtain ⟨i,j,ne,iw,jw,lab⟩ := off_pair m
  have cost := (h.silent_cost ne lab no).2
  rw [five,full _ iw,full _ jw] at cost
  have im : i ∈ univ.erase w := mem_erase.mpr ⟨iw,mem_univ _⟩
  have jm : j ∈ (univ.erase w).erase i :=
    mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨jw,mem_univ _⟩⟩
  have r := sum_le_sum (s := ((univ.erase w).erase i).erase j) fun k u =>
    per k (mem_erase.mp (mem_erase.mp u).2).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem jm,card_erase_of_mem im,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at r
  rw [← add_sum_erase _ _ im,← add_sum_erase _ _ jm] at bd
  omega

theorem Frozen.Rows.five_star (h : Rows A L) (c : CoversBlanks A L)
    (five : (blank L).card = 5) (full : ∀ i, i ≠ w → (group L i).card = 4) :
    (twice L).card ≤ 6 ∧ ((group L w).card = 2 → (twice L).card ≤ 5) := by
  obtain ⟨off,one⟩ := h.five_out c five full
  obtain ⟨size,cost⟩ := h.full_star full
  obtain ⟨eq,d⟩ := split_twice L w
  have n := card_union_of_disjoint d
  rw [eq] at n
  refine ⟨by omega,?_⟩
  intro two
  by_contra! large
  have many : (through L w).card = 5 := by omega
  have q := (edge_bounds 4 (by decide) (h.private_part w).1).2
  rw [card_union_of_disjoint (blank_disjoint L w),five,two] at q
  change 6 ≤ _ at q
  rw [links_join (blank_disjoint L w),← links_self A (group L w),
    links_independent (h.private_part w).2] at q
  have room := h.blank_space
  rw [five,← add_sum_erase _ _ (mem_univ w),links_flip A (blank L) (twice L),← eq,
    links_add d] at room
  have g := h.group_space w
  rw [two] at g
  rw [many,two,five] at cost
  omega

theorem Frozen.Rows.five_groups (h : Rows A L) (c : CoversBlanks A L)
    (five : (blank L).card = 5) (small : (∑ x, (L x).card) ≤ 37)
    (p : (once L).card ≤ 22) (w : Fin 6) :
    (once L).card ≤ 19 + (group L w).card := by
  by_contra! bad
  have full (i) (ne : i ≠ w) : (group L i).card = 4 := by
    have m : i ∈ univ.erase w := mem_erase.mpr ⟨ne,mem_univ _⟩
    have u := sum_le_sum (s := (univ.erase w).erase i) fun k _ => h.private_cap k
    rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at u
    rw [private_total,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ m] at bad
    have := h.private_cap i
    omega
  have n := Frozen.private_total L
  rw [← add_sum_erase _ _ (mem_univ w),sum_congr rfl (fun _ m => full _ (mem_erase.mp m).1),
    sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at n
  have := double_count L
  have := h.five_star c five full
  omega

end Erdos151
