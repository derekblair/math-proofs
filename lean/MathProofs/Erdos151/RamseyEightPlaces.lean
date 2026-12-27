import MathProofs.Erdos151.RamseyEightRepeats

/-! At sixteen private vertices there are four blanks of degree
two among the blanks. Count the contacts from these four first. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.EightBlanks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Finset Point} {x : Point}

structure LowSet (A : SimpleGraph Point) (L : Point → Label) (X : Finset Point) : Prop where
  rows : Rows A L
  cover : CoversBlanks A L
  eight : (blank L).card = 8
  sixteen : (once L).card = 16
  sub : X ⊆ blank L
  low : ∀ x ∈ X, (neighborsIn A (blank L) x).card = 2
  high : ∀ x ∈ blank L \ X, (neighborsIn A (blank L) x).card = 3
  count : mass A (blank L) + X.card = 24
  few : X.card ≤ 4

theorem low_set (h : Rows A L) (c : CoversBlanks A L) (t : (blank L).card = 8)
    (p : (once L).card = 16) : ∃ X, LowSet A L X := by
  let X := (blank L).filter fun x => (neighborsIn A (blank L) x).card = 2
  have sub : X ⊆ blank L := filter_subset _ _
  have lo (x) (i : x ∈ X) : (neighborsIn A (blank L) x).card = 2 := (mem_filter.mp i).2
  have hi (x) (i : x ∈ blank L \ X) : (neighborsIn A (blank L) x).card = 3 := by
    obtain ⟨m,out⟩ := mem_sdiff.mp i
    have := h.blanks.deg m
    have := dual_size (G := A) m
    have bound := (edge_bounds 2 (by decide) (h.blanks.away m)).1
    change (dual A (blank L) x).card < 6 at bound
    have ne : (neighborsIn A (blank L) x).card ≠ 2 := fun e => out (mem_filter.mpr ⟨m,e⟩)
    omega
  have eq := links_add (G := A) (U := blank L) (show Disjoint (blank L \ X) X from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_self] at eq
  unfold links at eq
  rw [sum_congr rfl hi,sum_congr rfl lo,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul] at eq
  have := card_sdiff_add_card_eq_card sub
  have floor := (edge_bounds 3 (by decide) h.blanks).2
  rw [t] at floor
  change 20 ≤ mass A (blank L) at floor
  exact ⟨X,h,c,t,p,sub,lo,hi,by omega,by omega⟩

theorem group_degree (h : Rows A L) (m : x ∈ blank L) (a : Fin 6) :
    (neighborsIn A (blank L) x).card + (neighborsIn A (group L a) x).card ≤ 4 := by
  have deg := (h.private_part a).1.deg (mem_union_left _ m)
  have eq := links_split (G := A) (U := {x}) (blank_disjoint L a)
  simp only [links,sum_singleton] at eq
  omega

theorem LowSet.three_cost (u : LowSet A L X) {a : Fin 6} (three : (group L a).card = 3) :
    X.card + 1 ≤ links A X (group L a) := by
  obtain ⟨y,m,rep⟩ := repeat_three u.rows u.eight three
  have i : y ∈ X := by
    by_contra out
    have := u.high y (mem_sdiff.mpr ⟨m,out⟩)
    have := group_degree u.rows m a
    omega
  have each (z) (j : z ∈ X) : 1 ≤ (neighborsIn A (group L a) z).card := by
    have := low_hits u.rows u.eight a (u.sub j) (u.low z j)
    omega
  have strict := sum_lt_sum each ⟨y,i,rep⟩
  rw [sum_const,smul_eq_mul,mul_one] at strict
  exact strict

private theorem LowSet.reserve (u : LowSet A L X)
    (small : ∀ i, (group L i).card ≤ 3) {a b : Fin 6} (ne : a ≠ b)
    (sa : (group L a).card ≤ 2) (sb : (group L b).card ≤ 2) :
    X.card = 4 ∧ links A X (group L b) = 0 := by
  have j : b ∈ univ.erase a := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have cost (i) (_ : i ∈ (univ.erase a).erase b) :
      5 * (group L i).card + X.card ≤ links A X (group L i) + 14 := by
    by_cases three : (group L i).card = 3
    · have := u.three_cost three
      omega
    have := small i
    have := u.few
    omega
  have rest := sum_le_sum cost
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_erase_of_mem j,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at rest
  have budget := u.rows.row_budget_on a X
  have cover := sum_le_sum (s := X) fun x i =>
    show 1 ≤ (neighborsIn A (row L a) x).card from card_pos.mpr (u.cover a x (u.sub i))
  rw [sum_const,smul_eq_mul,mul_one] at cover
  change X.card ≤ links A X (row L a) at cover
  have internal : links A X (blank L) = X.card * 2 := by
    rw [links,sum_congr rfl u.low,sum_const,smul_eq_mul]
  have p := u.sixteen
  rw [Frozen.private_total,← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ j] at p
  rw [← add_sum_erase _ _ j] at budget
  have := u.few
  omega

theorem LowSet.places (u : LowSet A L X) :
    X.card = 4 ∧ ((∃ a, (group L a).card = 4) ∨ ∃ b, links A X (group L b) = 0) := by
  by_cases full : ∃ a, (group L a).card = 4
  · refine ⟨?_,.inl full⟩
    obtain ⟨a,g⟩ := full
    have lower := u.rows.full_contacts g
    have cap := sum_le_sum (s := blank L) fun x i => group_degree u.rows i a
    rw [sum_add_distrib,sum_const,smul_eq_mul] at cap
    change mass A (blank L) + links A (blank L) (group L a) ≤ _ at cap
    have := u.eight
    have := u.few
    have := u.count
    omega
  push Not at full
  have small (i) : (group L i).card ≤ 3 := by have := u.rows.private_cap i; have := full i; omega
  obtain ⟨a,_,least⟩ := exists_min_image (univ : Finset (Fin 6))
    (fun i => (group L i).card) univ_nonempty
  have first : (group L a).card ≤ 2 := by
    have total := sum_le_sum least
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Frozen.private_total,u.sixteen] at total
    omega
  obtain ⟨b,j,second⟩ : ∃ b ∈ univ.erase a, (group L b).card ≤ 2 := by
    by_contra! big
    have cost := sum_le_sum (s := univ.erase a) fun i m =>
      u.three_cost (show (group L i).card = 3 by have := small i; have := big i m; omega)
    rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cost
    have budget := u.rows.row_budget_on a X
    have internal : links A X (blank L) = X.card * 2 := by
      rw [links,sum_congr rfl u.low,sum_const,smul_eq_mul]
    have := u.few
    omega
  obtain ⟨four,zero⟩ := u.reserve small (mem_erase.mp j).1.symm first second
  exact ⟨four,.inr ⟨b,zero⟩⟩

end Erdos151.MarkSums.EightBlanks
