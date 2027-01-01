import MathProofs.Erdos151.RamseyBoundary

/-! At six blanks and twenty private labels, reserve a row with
two private labels. At most two contacts remain for doubles off it.
One silent double there then exhausts the entire budget. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

theorem Frozen.off_size (L : Fin 34 → Finset (Fin 6)) (a : Fin 6) :
    (twice L).card + (group L a).card ≤ (offRow L a).card + (row L a).card := by
  have per (x) (_ : x ∈ (univ : Finset (Fin 34))) :
      (if x ∈ twice L then 1 else 0) + (if x ∈ group L a then 1 else 0) ≤
        (if x ∈ offRow L a then 1 else 0) + if x ∈ row L a then 1 else 0 := by
    by_cases g : x ∈ group L a
    · have v : x ∈ row L a := mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp g).2]; simp⟩
      have out : x ∉ twice L := by simp [twice,(mem_filter.mp g).2]
      simp [v,out,g]
    simp only [offRow,row,mem_filter,mem_univ,true_and,ite_eq_right g]
    split_ifs <;> grind
  have t := sum_le_sum per
  simpa only [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter] using t

theorem Frozen.off_silent (few : links A (offRow L w) (blank L) < (offRow L w).card) :
    ∃ z ∈ offRow L w, Silent A L z := by
  by_contra! all
  have t := sum_le_sum (s := offRow L w) fun i u =>
    (show 1 ≤ (neighborsIn A (blank L) i).card from Nat.one_le_iff_ne_zero.mpr (all i u))
  rw [sum_const,smul_eq_mul,mul_one] at t
  exact (not_le.mpr few) t

theorem Frozen.off_pair (u : z ∈ offRow L w) :
    ∃ a b, a ≠ b ∧ a ≠ w ∧ b ≠ w ∧ L z = {a,b} := by
  obtain ⟨v,n⟩ := mem_filter.mp u
  obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_filter.mp v).2
  rw [lab,mem_insert,mem_singleton,not_or] at n
  exact ⟨a,b,ne,Ne.symm n.1,Ne.symm n.2,lab⟩

structure Frozen.SixTwenty (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) :
    Prop extends Rows A L where
  covers : CoversBlanks A L
  six : (blank L).card = 6
  count : (once L).card = 20
  long : ∀ i, 6 ≤ (row L i).card
  total : (∑ i, (L i).card) = 36


variable (h : SixTwenty A L)
include h

theorem Frozen.SixTwenty.low (i) : 2 ≤ (group L i).card := by
  have := h.six_reserve h.covers h.six i
  have := h.count
  omega

theorem Frozen.SixTwenty.length (i) : (row L i).card = 6 := by
  have t := sum_le_sum (s := univ.erase i) fun j _ => h.long j
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at t
  have n := h.total
  rw [← sum_rows,← add_sum_erase _ _ (mem_univ i)] at n
  have := h.long i
  omega

theorem Frozen.SixTwenty.off_many (two : (group L w).card = 2) : 4 ≤ (offRow L w).card := by
  have t := double_count L
  rw [h.six,h.count,h.total] at t
  have := off_size L w
  have := h.length w
  omega

theorem Frozen.SixTwenty.line (i) : 4 * (group L i).card ≤ links A (blank L) (group L i) + 8 := by
  have := h.six
  have := h.private_cap i
  by_cases big : (group L i).card = 4
  · have := h.full_contacts big
    omega
  by_cases med : (group L i).card = 3
  · have := h.miss_three med
    omega
  omega

omit h in
theorem Frozen.Rows.matching_line (rows : Rows A L) (six : (blank L).card = 6)
    (eq : mass A (blank L) = 6) (i) :
    3 * (group L i).card ≤ links A (blank L) (group L i) + 4 := by
  have := rows.private_cap i
  by_cases big : (group L i).card = 4
  · have := rows.full_contacts big
    omega
  have upper (x) (m : x ∈ blank L) : (neighborsIn A (blank L) x).card ≤ 1 := by
    have t := mass_erase A m
    have same : @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b))
        (blank L) x = (blank L).erase x := by ext; simp only [mem_erase]
    rw [same] at t
    have y := (edge_bounds 3 (by decide) (rows.blanks.restrict (erase_subset x _))).2
    rw [card_erase_of_mem m,six] at y
    change 4 ≤ mass A ((blank L).erase x) at y
    omega
  by_cases med : (group L i).card = 3
  · rcases rows.three_contacts med with r|⟨x,m,r⟩
    · omega
    have := upper x m
    omega
  by_cases tiny : (group L i).card ≤ 1
  · omega
  obtain ⟨D,s,r,k⟩ := rows.missed i
  by_contra! bad
  have t : Thin A D 2 := ⟨(rows.blanks.restrict s).tf,fun I sub ind => by
    have := k I sub ind
    omega⟩
  obtain ⟨sz,lo⟩ := edge_bounds 2 (by decide) t
  change D.card < 6 at sz
  rw [show D.card = 5 by omega] at lo
  change 10 ≤ mass A D at lo
  have small := sum_le_sum (s := D) fun x m =>
    (card_le_card (filter_subset_filter (A.Adj x) s)).trans (upper x (s m))
  rw [sum_const,smul_eq_mul,mul_one] at small
  change mass A D ≤ D.card at small
  omega

theorem Frozen.SixTwenty.matching (eq : mass A (blank L) = 6) (i) :
    3 * (group L i).card ≤ links A (blank L) (group L i) + 4 :=
  h.toRows.matching_line h.six eq i

theorem Frozen.SixTwenty.off_bound (two : (group L w).card = 2) : links A (offRow L w) (blank L) ≤ 2 := by
  have low := (edge_bounds 3 (by decide) h.blanks).2
  rw [h.six] at low
  change 6 ≤ mass A (blank L) at low
  obtain ⟨_,ev⟩ := mass_even A (blank L)
  have bd := h.reserved_off h.covers w
  rw [h.six] at bd
  have p := h.count
  rw [private_total,← add_sum_erase _ _ (mem_univ w)] at p
  by_cases eq : mass A (blank L) = 6
  · have t := sum_le_sum (s := univ.erase w) fun i _ => h.matching eq i
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at t
    omega
  have t := sum_le_sum (s := univ.erase w) fun i _ => h.line i
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at t
  omega

theorem Frozen.SixTwenty.tight (two : (group L w).card = 2) (ne : a ≠ b) (aw : a ≠ w) (bw : b ≠ w)
    (lab : L z = {a,b}) (no : Silent A L z) :
    (group L a).card + (group L b).card = 6 ∧ links A (offRow L w) (blank L) = 0 := by
  have t := h.other_rows h.covers ne aw bw 4 8 h.line
  have cost := (h.silent_cost ne lab no).2
  rw [h.six,h.count,two] at t
  rw [h.six] at cost
  have am : a ∈ univ.erase w := mem_erase.mpr ⟨aw,mem_univ _⟩
  have bm : b ∈ (univ.erase w).erase a :=
    mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨bw,mem_univ _⟩⟩
  have u := sum_le_sum (s := ((univ.erase w).erase a).erase b) fun i _ => h.private_cap i
  rw [sum_const,smul_eq_mul,card_erase_of_mem bm,card_erase_of_mem am,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at u
  have p := h.count
  rw [private_total,← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ _ am,
    ← add_sum_erase _ _ bm] at p
  constructor <;> omega

end Erdos151
