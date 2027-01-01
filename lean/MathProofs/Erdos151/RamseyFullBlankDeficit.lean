import MathProofs.Erdos151.RamseyEightRepeats
import MathProofs.Erdos151.RamseyFullTripleWeight

/-! At the minimum row cost each blank sees each row once. A full
private group then sends at most one contact per member. This allows
two units of gain per deficient neighbor chosen by a blank. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem full_private_degree (h : Rows A L) (c : CoversBlanks A L)
    (p : (once L).card = 24)
    (tight : (∑ a, links A (blank L) (row L a)) ≤ 6 * (blank L).card)
    (y : Point) (one : (L y).card = 1) : (neighborsIn A (blank L) y).card ≤ 1 := by
  obtain ⟨a,eq⟩ := card_eq_one.mp one
  have each (b : Fin 6) (x) (i : x ∈ blank L) :
      1 ≤ (neighborsIn A (row L b) x).card := card_pos.mpr (c b x i)
  have low (b : Fin 6) (_ : b ∈ univ) : (blank L).card ≤ links A (blank L) (row L b) := by
    have bound := sum_le_sum (each b)
    rw [sum_const,smul_eq_mul,mul_one] at bound
    exact bound
  have few (x) (m : x ∈ blank L) : (neighborsIn A (group L a) x).card < 2 := by
    by_contra! many
    have sub : group L a ⊆ row L a := by
      intro z i
      exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
    have high := many.trans (card_le_card (filter_subset_filter (A.Adj x) sub))
    have more := sum_lt_sum (each a) ⟨x,m,high⟩
    rw [sum_const,smul_eq_mul,mul_one] at more
    have total := sum_lt_sum low ⟨a,mem_univ _,more⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
    omega
  have := EightBlanks.private_neighbors h few y (mem_filter.mpr ⟨mem_univ _,eq⟩)
  have := h.private_full p a
  omega

private theorem double_payment (i d n : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8)
    (cap : d+i ≤ 9) (few : n ≤ 3) (single : i = 1 → n ≤ 1) :
    2 * (n * (if d < 8 then 1 else 0)) + 2*surcharge i d ≤
      2 * (n * extra i) + gain i d := by
  have small : i ≤ 4 := by omega
  have price : 2*surcharge i d + (if d < 8 then
      (if i = 0 then 6 else if i = 1 then 2 else 0) else 0) ≤ gain i d := by
    interval_cases d <;> interval_cases i <;> first | decide | omega
  by_cases big : 2 ≤ i
  · have le := Nat.mul_le_mul_left n
      (show (if d < 8 then 1 else 0) ≤ extra i by unfold extra; split <;> omega)
    omega
  split_ifs at price ⊢ <;> simp only [mul_one,mul_zero] <;> omega

theorem full_blank_deficit (h : Rows A L) (c : CoversBlanks A L) (upper : mass A univ ≤ 256)
    (p : (once L).card = 24)
    (tight : (∑ a, links A (blank L) (row L a)) ≤ 6 * (blank L).card) :
    2*(blank L).card + 2*(∑ x, extraCost A L x) ≤ 2*blankLoad A L + gains A L := by
  have need := sum_le_sum (s := blank L) fun x _ => deficient_neighbor h.thin upper x
  rw [sum_const,smul_eq_mul,mul_one,TripleWalks.by_middle] at need
  have few (y) : (neighborsIn A (blank L) y).card ≤ 3 :=
    h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf (mem_univ y)).subset
      (filter_subset_filter _ (subset_univ _)))
  have pay := sum_le_sum (s := univ) fun y j =>
    double_payment _ _ _ (min_five h.thin y) (h.thin.deg j) (h.degree y) (few y)
      (full_private_degree h c p tight y)
  simp only [sum_add_distrib,← mul_sum] at pay
  unfold extraCost blankLoad gains
  omega

set_option synthInstance.maxSize 2048 in
theorem four_full39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 256) (s : (∑ x, (L x).card) = 39)
    (t : (blank L).card = 4) : (once L).card ≤ 23 := by
  let r := residual_of_layer ok
  have h := of_layer r ok
  have m : mass r.graph univ ≤ 256 := by rw [r.mass_eq]; exact upper
  have c := covers_blanks ok
  by_contra! many
  have p : (once L).card = 24 := by have := h.singleton_count; omega
  have cap := full_triple_weight h (by omega) s t p
  have need := gain39 long ok r s
  have paid := (packed_gain h (by omega)).2
  rw [LowPairs.extra_support,t,p] at paid
  have contacts := sum_le_sum (s := blank L) fun x i => six_contacts c i
  rw [sum_const,smul_eq_mul,← row_contacts] at contacts
  have := full_blank_deficit h c m p (by omega)
  omega

end Erdos151.MarkSums
