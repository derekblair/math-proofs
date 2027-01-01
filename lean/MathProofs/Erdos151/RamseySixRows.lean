import MathProofs.Erdos151.RamseySixCost

/-! Each full group needs two more incidences in its row. With a
missed double, only two incidences can come from all the doubles
together. Charge a label of size at least three to its excess. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.group_mass (L : Fin 34 → Finset (Fin 6)) :
    ((rich L).biUnion (group L)).card = (rich L).card * 4 := by
  have part : (↑(rich L) : Set (Fin 6)).PairwiseDisjoint (group L) :=
    fun _ _ _ _ ne => groups_disjoint ne
  have four (i) (u : i ∈ rich L) : (group L i).card = 4 := (mem_filter.mp u).2
  rw [card_biUnion part,sum_congr rfl four,sum_const,smul_eq_mul]

theorem Frozen.rich_rows (L : Fin 34 → Finset (Fin 6)) :
    (∑ a ∈ rich L, (row L a).card) = ∑ z, (L z ∩ rich L).card := by
  simp only [row,card_filter]
  rw [sum_comm]
  simp only [← card_filter,filter_mem_eq_inter,inter_comm]

theorem Frozen.excess_rows
    (long : ∀ i, 6 ≤ (row L i).card)
    (bound : ∀ z ∈ twice L, (L z ∩ rich L).card ≤ (neighborsIn A (blank L) z).card) :
    2 * (rich L).card + 204 ≤ 3 * (∑ z, (L z).card) + 6 * (blank L).card +
      3 * (once L).card + links A (blank L) (twice L) := by
  have rows := sum_le_sum (s := rich L) fun i _ => long i
  rw [sum_const,smul_eq_mul,rich_rows] at rows
  have each (x : Fin 34) (_ : x ∈ (univ : Finset (Fin 34))) :
      (L x ∩ rich L).card + 6 ≤ 3 * (L x).card +
        (if x ∈ blank L then 6 else 0) + (if x ∈ once L then 3 else 0) +
        (if x ∈ (rich L).biUnion (group L) then 1 else 0) +
        if x ∈ twice L then (neighborsIn A (blank L) x).card else 0 := by
    have := card_le_card (inter_subset_left (s₁ := L x) (s₂ := rich L))
    by_cases one : x ∈ once L
    · obtain ⟨a,eq⟩ := card_eq_one.mp (mem_once.mp one)
      by_cases big : a ∈ rich L
      · have inr : x ∈ (rich L).biUnion (group L) := mem_biUnion.mpr
          ⟨a,big,mem_filter.mpr ⟨mem_univ x,eq⟩⟩
        have := mem_once.mp one
        rw [ite_eq_left one,ite_eq_left inr]
        omega
      · have em : L x ∩ rich L = ∅ := by rw [eq]; simp [big]
        have := mem_once.mp one
        rw [em,card_empty,ite_eq_left one]
        omega
    by_cases two : x ∈ twice L
    · have := bound x two
      have := (mem_filter.mp two).2
      rw [ite_eq_left two]
      omega
    simp only [mem_once,twice,blank,mem_filter,mem_univ,true_and] at one two ⊢
    split_ifs <;> omega
  have t := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    smul_eq_mul,mul_one,card_univ,Fintype.card_fin,group_mass] at t
  rw [links_flip,links]
  omega

theorem Frozen.SixBudget.shortfall (h : SixBudget A L) (long : ∀ i, 6 ≤ (row L i).card)
    (ne : a ≠ b) (lab : L z = {a,b}) (no : Silent A L z) :
    37 ≤ ∑ z, (L z).card := by
  obtain ⟨_,_,budget,w,size,empty⟩ := h.miss ne lab no
  have each (x) (v : x ∈ twice L) :
      (L x ∩ rich L).card ≤ (neighborsIn A (blank L) x).card := by
    obtain ⟨i,j,d,e⟩ := card_eq_two.mp (mem_filter.mp v).2
    by_cases miss : Silent A L x
    · obtain ⟨p,q,_⟩ := h.miss d e miss
      have dis : Disjoint (L x) (rich L) := by
        rw [e]
        simp [rich,p,q]
      rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
      exact Nat.zero_le _
    have u : w ∈ L x := by
      by_contra out
      have t := single_le_sum (f := fun y => (neighborsIn A (blank L) y).card)
        (fun _ _ => Nat.zero_le _) (show x ∈ offRow L w from mem_filter.mpr ⟨v,out⟩)
      unfold links at empty
      apply miss
      unfold Silent
      omega
    have sub : L x ∩ rich L ⊆ (L x).erase w := by
      intro y m
      obtain ⟨i',j'⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨fun eq => by subst y; have := (mem_filter.mp j').2; omega,i'⟩
    have t := card_le_card sub
    rw [card_erase_of_mem u,(mem_filter.mp v).2] at t
    unfold Silent at miss
    omega
  have r := excess_rows long each
  have per (i) (_ : i ∈ (univ : Finset (Fin 6))) :
      (group L i).card ≤ 3 + if (group L i).card = 4 then 1 else 0 := by
    have := h.private_cap i
    split <;> omega
  have n := sum_le_sum per
  rw [← Frozen.private_total,h.count,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin,← card_filter] at n
  rw [h.six,h.count] at r
  unfold rich at *
  omega

theorem Frozen.SixBudget.min_rows (h : SixBudget A L) (long : ∀ i, 6 ≤ (row L i).card) :
    37 ≤ ∑ z, (L z).card := by
  by_cases all : ∀ z ∈ twice L, ¬ Silent A L z
  · have := all_hits all
    have := h.five
    have t := double_count L
    rw [h.six,h.count] at t
    omega
  push Not at all
  obtain ⟨x,v,no⟩ := all
  obtain ⟨i,j,d,e⟩ := card_eq_two.mp (mem_filter.mp v).2
  exact h.shortfall long d e no

end Erdos151
