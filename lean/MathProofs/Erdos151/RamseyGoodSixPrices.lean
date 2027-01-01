import MathProofs.Erdos151.RamseyGoodSixRows

/-! At a good six, compare the total price of the two partners
and the other three private groups with the five restored floors. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.GoodSix
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a : Fin 6}

private theorem split_row (small : ∀ x, (L x).card ≤ 2) (a : Fin 6) :
    group L a ∪ through L a = row L a ∧ Disjoint (group L a) (through L a) := by
  constructor
  · ext x
    simp only [through,group,twice,row,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro (p|p)
      · rw [p]; simp
      exact p.2
    intro m
    by_cases b : (L x).card = 2
    · exact .inr ⟨b,m⟩
    exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by
      rw [card_singleton]; have := small x; omega)).symm
  apply disjoint_left.mpr
  intro x p q
  have t := (mem_filter.mp (mem_filter.mp q).1).2
  rw [(mem_filter.mp p).2,card_singleton] at t
  omega

private theorem contacts (A : SimpleGraph Point) (small : ∀ x, (L x).card ≤ 2)
    (U : Finset Point) :
    (∑ i, links A U (row L i)) + links A U (blank L) =
      links A U univ + links A U (twice L) := by
  rw [row_contacts]
  unfold links
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have each (v) (_ : v ∈ neighborsIn A univ z) :
      (L v).card + (if v ∈ blank L then 1 else 0) = 1 + if v ∈ twice L then 1 else 0 := by
    have := small v
    simp only [blank,twice,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have eq (S : Finset Point) :
      (neighborsIn A univ z).filter (· ∈ S) = neighborsIn A S z := by
    ext v
    simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  have total := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,eq,eq,sum_const,
    smul_eq_mul,mul_one] at total
  exact total

private theorem upper (h : Rows A L) (small : ∀ x, (L x).card ≤ 2)
    (full : (group L a).card = 4) (two : (through L a).card = 2) :
    2*links A (blank L) (group L a) + links A (group L a) (once L) +
      links A (through L a) (blank L) + (∑ b ∈ univ.erase a, links A (row L a) (row L b)) ≤
        78 + links A (through L a) (twice L) := by
  have total := contacts A small (row L a)
  rw [← add_sum_erase _ _ (mem_univ a),links_independent (h.row_ind a)] at total
  obtain ⟨eq,dis⟩ := split_row small a
  have split (S) : links A (row L a) S =
      links A (group L a) S + links A (through L a) S := by rw [← eq,links_add dis]
  rw [split (blank L),split univ,split (twice L),links_flip A (group L a) (blank L)] at total
  have bound := sum_le_sum (s := group L a) fun z _ => h.thin.deg (mem_univ z)
  rw [sum_const,smul_eq_mul,full] at bound
  change links A (group L a) univ ≤ 4*8 at bound
  have limit := sum_le_sum (s := through L a) fun z m =>
    show (neighborsIn A univ z).card ≤ 7 by
      have := h.degree z
      have := (mem_filter.mp (mem_filter.mp m).1).2
      omega
  rw [sum_const,smul_eq_mul,two] at limit
  change links A (through L a) univ ≤ 2*7 at limit
  have cover : univ = blank L ∪ twice L ∪ once L := by
    ext z
    have := small z
    simp only [mem_union,mem_once,blank,twice,mem_filter,mem_univ,true_and,true_iff]
    omega
  have part := congrArg (links A (group L a)) cover
  rw [links_split (Frozen.parts L).2,links_split (Frozen.parts L).1,
    links_flip A (group L a) (blank L)] at part
  omega

private theorem lower (h : Rows A L) (t : (blank L).card = 2)
    (full : ∀ i, (group L i).card = 4) (two : (through L a).card = 2) :
    25 ≤ 2*links A (blank L) (group L a) + links A (group L a) (once L) +
      links A (through L a) (blank L) := by
  obtain ⟨f,inj,data⟩ := h.full_partners (w := a) (fun i _ => full i)
  have sub : (through L a).image f ⊆ univ.erase a :=
    image_subset_iff.mpr fun x j => (data x j).1
  let e := fun b => links A (group L a) (group L b)
  have partner (x) (j : x ∈ through L a) :
      8 ≤ links A (blank L) (group L a) + e (f x) + (neighborsIn A (blank L) x).card := by
    have price := h.full_price (mem_erase.mp (data x j).1).1
      ((data x j).2.trans (pair_comm _ _)) (full a)
    rw [t,full (f x),links_flip A (group L (f x)) (group L a)] at price
    unfold e
    omega
  have other (b) (j : b ∈ univ.erase a \ (through L a).image f) : 3 ≤ e b := by
    have price := h.pair_edges (mem_erase.mp (mem_sdiff.mp j).1).1.symm
    rw [full a,full b] at price
    unfold e
    omega
  have left := sum_le_sum partner
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,two] at left
  have right := sum_le_sum other
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card_image_of_injOn inj,two,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at right
  have counted := sum_sdiff (f := e) sub
  rw [sum_image inj] at counted
  have grouped : links A (group L a) (once L) = ∑ b ∈ univ.erase a, e b := by
    have eq : links A (group L a) (once L) = ∑ b, e b := by
      rw [links_flip,once,links_groups (group_partition L)]
      exact sum_congr rfl fun b _ => links_flip A (group L b) (group L a)
    have zero : e a = 0 := links_independent (h.private_part a).2
    rw [eq,← add_sum_erase _ _ (mem_univ a),zero,zero_add]
  rw [grouped]
  change 2*8 ≤ 2*links A (blank L) (group L a) +
    (∑ x ∈ through L a, e (f x)) + links A (through L a) (blank L) at left
  omega

theorem contact_sum (h : Rows A L) (small : ∀ x, (L x).card ≤ 2)
    (t : (blank L).card = 2) (n : (once L).card = 24) (size : (row L a).card = 6) :
    (∑ b ∈ univ.erase a, links A (row L a) (row L b)) ≤
      53 + links A (through L a) (twice L) := by
  obtain ⟨eq,dis⟩ := split_row small a
  have full := h.private_full n
  have two : (through L a).card = 2 := by
    rw [← eq,card_union_of_disjoint dis,full a] at size
    omega
  have hi := upper h small (full a) two
  have lo := lower h t full two
  omega

theorem two_contacts (h : Rows A L) (small : ∀ x, (L x).card ≤ 2)
    (t : (blank L).card = 2) (n : (once L).card = 24) (size : (row L a).card = 6)
    (low : ∀ b, b ≠ a → 11 ≤ links A (row L a) (row L b)) :
    2 ≤ links A (through L a) (twice L) := by
  have floor := sum_le_sum (s := univ.erase a) fun i m => low i (mem_erase.mp m).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at floor
  have := contact_sum h small t n size
  omega

end Erdos151.MarkSums.GoodSix
