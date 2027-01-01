import MathProofs.Erdos151.RamseyEnd132Rows

/-! For a six-row with four private entries, the five restoration
bounds pay for contacts between private groups. Every double on
the row must use another mark of row length six. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.End132
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6} {x y : Point}

private theorem Data.contacts (d : Data A L) (U : Finset Point) :
    (∑ i, links A U (row L i)) + links A U (blank L) =
      links A U univ + links A U (twice L) := by
  rw [row_contacts]
  unfold links
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have each (v) (_ : v ∈ neighborsIn A univ z) :
      (L v).card + (if v ∈ blank L then 1 else 0) = 1 + if v ∈ twice L then 1 else 0 := by
    have := d.small v
    simp only [blank,twice,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have eq (S : Finset Point) :
      (neighborsIn A univ z).filter (· ∈ S) = neighborsIn A S z := by
    ext v
    simp only [mem_filter,mem_neighbors,mem_univ,true_and,and_comm]
  have h := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,eq,eq,sum_const,
    smul_eq_mul,mul_one] at h
  exact h

private theorem Data.prices (d : Data A L)
    (six : (row L a).card = 6) (full : (group L a).card = 4) (good : a ∉ missed L) :
    2*links A (blank L) (group L a) + links A (group L a) (once L) +
      links A (through L a) (blank L) ≤ 18 + links A (through L a) (twice L) := by
  have few := d.size a
  have low := sum_le_sum (s := univ.erase a) fun i m => d.minimum six good (mem_erase.mp m).1
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at low
  have sum := d.contacts (row L a)
  rw [← add_sum_erase _ _ (mem_univ a),links_independent (d.rows.row_ind a)] at sum
  obtain ⟨eq,dis⟩ := d.join a
  have split (S) : links A (row L a) S =
      links A (group L a) S + links A (through L a) S := by rw [← eq,links_add dis]
  rw [split (blank L),split univ,split (twice L),links_flip A (group L a) (blank L)] at sum
  have bound := sum_le_sum (s := group L a) fun z _ => d.rows.thin.deg (mem_univ z)
  rw [sum_const,smul_eq_mul,full] at bound
  change links A (group L a) univ ≤ 4*8 at bound
  have limit := sum_le_sum (s := through L a) fun z m =>
    show (neighborsIn A univ z).card ≤ 7 by
      have := d.rows.degree z
      have := (mem_filter.mp (mem_filter.mp m).1).2
      omega
  rw [sum_const,smul_eq_mul,show (through L a).card = 2 by omega] at limit
  change links A (through L a) univ ≤ 2*7 at limit
  have partsEq := congrArg (links A (group L a)) d.partition
  rw [links_split (parts L).2,links_split (parts L).1,
    links_flip A (group L a) (blank L)] at partsEq
  omega

theorem pair_at (j : x ∈ through L a) : ∃ b, b ≠ a ∧ L x = {a,b} := by
  obtain ⟨m,i⟩ := mem_filter.mp j
  obtain ⟨b,eq⟩ := card_eq_one.mp (show ((L x).erase a).card = 1 by
    rw [card_erase_of_mem i,(mem_filter.mp m).2])
  have k : b ∈ (L x).erase a := by rw [eq]; simp
  exact ⟨b,(mem_erase.mp k).1,by rw [← eq,insert_erase i]⟩

theorem Data.overlap (d : Data A L) (ne : b ≠ a) :
    (through L a ∩ through L b).card ≤ 1 := by
  have same (z) (i : z ∈ through L a ∩ through L b) : L z = {a,b} := by
    obtain ⟨j,k⟩ := mem_inter.mp i
    apply Eq.symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mp j).2
      (singleton_subset_iff.mpr (mem_filter.mp k).2)) ?_
    rw [(mem_filter.mp (mem_filter.mp j).1).2,card_pair_eq_two_iff.mpr ne.symm]
  exact card_le_one_iff.mpr fun {u v} i j => d.inj (mem_filter.mp (mem_inter.mp i).1).1
    (mem_filter.mp (mem_inter.mp j).1).1 ((same u i).trans (same v j).symm)

private theorem Data.available (d : Data A L) (ne : b ≠ a) (label : L x = {a,b})
    (two : (through L a).card = 2) :
    (neighborsIn A (twice L) x).card + (row L b).card ≤ 7 + (group L b).card := by
  let S := through L a ∪ through L b
  have sub : S ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have inc : neighborsIn A (twice L) x ⊆ twice L \ S := by
    intro z m
    obtain ⟨i,e⟩ := mem_neighbors.mp m
    refine mem_sdiff.mpr ⟨i,fun j => ?_⟩
    have dis := d.rows.apart _ _ e
    rw [label] at dis
    rcases mem_union.mp j with k|k
    · exact disjoint_left.mp dis (mem_insert_self _ _) (mem_filter.mp k).2
    exact disjoint_left.mp dis (by simp : b ∈ ({a,b} : Label)) (mem_filter.mp k).2
  have count := card_le_card inc
  rw [card_sdiff_of_subset sub,d.eight] at count
  have := card_le_card sub
  have := d.eight
  have := d.size b
  have := d.overlap ne
  have parts := card_union_add_card_inter (through L a) (through L b)
  unfold S at *
  omega

set_option maxHeartbeats 600000 in
theorem Data.partner (d : Data A L) (six : (row L a).card = 6) (full : (group L a).card = 4)
    (good : a ∉ missed L) (i : x ∈ through L a) (ne : b ≠ a) (lab : L x = {a,b}) :
    (row L b).card = 6 := by
  have two : (through L a).card = 2 := by have := d.size a; omega
  obtain ⟨y,j,out⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset Point).card < (through L a).card by rw [card_singleton,two]; decide)
  have diff : y ≠ x := fun eq => out (mem_singleton.mpr eq)
  have eq : through L a = {x,y} := by
    exact (eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr j))
      (by rw [two,card_pair_eq_two_iff.mpr diff.symm])).symm
  obtain ⟨c,ca,lc⟩ := pair_at j
  have cb : c ≠ b := by
    intro e
    exact diff (d.inj (mem_filter.mp j).1 (mem_filter.mp i).1 (by rw [lc,lab,e]))
  have bm : b ∈ univ.erase a := mem_erase.mpr ⟨ne,mem_univ _⟩
  have cm : c ∈ (univ.erase a).erase b := mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,mem_univ _⟩⟩
  have rest := sum_le_sum (s := ((univ.erase a).erase b).erase c) fun k m =>
    d.rows.pair_edges (mem_erase.mp (mem_erase.mp (mem_erase.mp m).2).2).1.symm
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_erase_of_mem cm,card_erase_of_mem bm,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,full] at rest
  have count := d.singles
  rw [private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ bm,
    ← add_sum_erase _ _ cm,full] at count
  have grouped : links A (group L a) (once L) = ∑ k, links A (group L a) (group L k) := by
    rw [links_flip,once,links_groups (group_partition L)]
    exact sum_congr rfl fun k _ => links_flip A (group L k) (group L a)
  have pair (D : Finset Point) : links A {x,y} D =
      (neighborsIn A D x).card + (neighborsIn A D y).card := by rw [links,sum_pair diff.symm]
  have budget := d.prices six full good
  rw [grouped,← add_sum_erase _ _ (mem_univ a),
    links_independent (d.rows.private_part a).2,← add_sum_erase _ _ bm,
    ← add_sum_erase _ _ cm,eq,pair (blank L),pair (twice L)] at budget
  have first := d.rows.full_price ne (lab.trans (pair_comm _ _)) full
  have second := d.rows.full_price ca (lc.trans (pair_comm _ _)) full
  rw [d.blanks,links_flip A (group L b)] at first
  rw [d.blanks,links_flip A (group L c)] at second
  have := d.available ne lab two
  have := d.available ca lc two
  have := d.long b
  have := d.long c
  omega

end Erdos151.MarkSums.End132
