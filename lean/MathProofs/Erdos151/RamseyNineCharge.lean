import MathProofs.Erdos151.RamseySlopeNine

/-! Sum the slope-nine bounds. The two alternatives for the cost
of blanks are useful at different numbers of blanks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem label_limit (L : Point → Label) (x : Point) :
    66 + (L x).card ≤ (∑ y, (L y).card) + 2*(blank L).card + (once L).card := by
  have each (v : Point) (_ : v ∈ univ) :
      2 + (if v = x then (L x).card - 2 else 0) ≤
        (L v).card + 2 * zeroWt (L v).card + if v ∈ once L then 1 else 0 := by
    by_cases e : v = x
    · subst v
      simp only [if_pos rfl,mem_once,zeroWt]
      split_ifs <;> omega
    simp only [if_neg e,mem_once,zeroWt]
    split_ifs <;> omega
  have total := sum_le_sum each
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    sum_add_distrib,sum_add_distrib,← mul_sum,empty_weight,← card_filter,
    filter_mem_eq_inter,univ_inter] at total
  simp only [sum_ite_eq',mem_univ,ite_true] at total
  omega

def nineRate (t p s : ℕ) :=
  if s+2*t+p = 68 then 7 else if s+2*t+p = 69 then 9 else 10

set_option maxHeartbeats 1000000 in
theorem nine_table : ∀ i ≤ 6, ∀ d ≤ 8, d + i ≤ 9 → ∀ r ≤ 10,
    (r = 10 ∨ (r = 7 ∧ i ≤ 2) ∨ (r = 9 ∧ i ≤ 3)) →
    129 + 6 * zeroWt i + 2 * (if i = 1 then 1 else 0) + copies i * i +
        r * (d + i + zeroWt i) ≤
      9 * copies i + d * charge i + 19 * i + r * 9 := by
  decide +kernel

theorem nine_vertex (h : Rows A L) {r : ℕ}
    (choice : ∀ x, r = 10 ∨ (r = 7 ∧ (L x).card ≤ 2) ∨ (r = 9 ∧ (L x).card ≤ 3)) :
    4386 + 6 * (blank L).card + 2 * (once L).card + (∑ x, copies (L x).card * (L x).card) +
      r * (mass A univ + (∑ x, (L x).card) + (blank L).card) ≤
    9 * (∑ x, copies (L x).card) + fees A L + 19 * (∑ x, (L x).card) + r * 306 := by
  have each (x : Point) (_ : x ∈ univ) :
      129 + 6 * zeroWt (L x).card + 2 * (if x ∈ once L then 1 else 0) +
        copies (L x).card * (L x).card +
        r * ((neighborsIn A univ x).card + (L x).card + zeroWt (L x).card) ≤
      9 * copies (L x).card + (neighborsIn A univ x).card * charge (L x).card +
        19 * (L x).card + r * 9 := by
    simp only [mem_once]
    exact nine_table _ (by simpa using card_le_univ (L x)) _ (h.thin.deg (mem_univ _))
      (h.degree x) r (by have := choice x; omega) (choice x)
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← card_filter,filter_mem_eq_inter,univ_inter,
    empty_weight,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold fees mass
  omega

def NinePass (m t p s : ℕ) : Prop :=
  4 * (2526 + 6*t + 2*p) ≤ 28*m + 76*s +
    4 * (nineRate t p s * (306 - (m+s+t))) + min (t^2) (4*t) + (s+t-34)^2

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem nine_necessary (long : ∀ a, 6 ≤ (row L a).card) (s : (∑ x, (L x).card) ≤ 39)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have blanks := weighted_bound h.thin.tf (fun x => zeroWt (L x).card)
  have many := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [empty_weight] at blanks
  rw [extra_weight] at many
  have first := edge_bound h
  have second := contact_bound h (covers_blanks ok)
  have lines := sum_nine ok g long s
  have budget := h.budget
  rw [← g.mass_eq]
  unfold NinePass nineRate
  split_ifs with a b
  · have := nine_vertex h (r := 7) fun x => Or.inr (Or.inl ⟨rfl,small_labels a x⟩)
    omega
  · have := nine_vertex h (r := 9) fun x =>
      Or.inr (Or.inr ⟨rfl,by have := label_limit L x; omega⟩)
    omega
  have := nine_vertex h (r := 10) fun _ => Or.inl rfl
  omega

end Erdos151.MarkSums
