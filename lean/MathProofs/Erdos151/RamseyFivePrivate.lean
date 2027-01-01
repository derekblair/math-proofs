import MathProofs.Erdos151.RamseyFourDeficit
import MathProofs.Erdos151.RamseyFiveContacts
import MathProofs.Erdos151.RamseySilentTriples

/-! With five blanks and 24 singleton labels the matching bound
contradicts the four-mark restoration inequalities at every incidence
total. Use the slope-ten line once there are at least forty marks. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

private theorem full_table : ∀ i ≤ 4, i ≠ 2 → ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    132 + 18*zeroWt i + 9*(if i = 1 then 1 else 0) + 5*smallDeficit 8 i d +
      copies i * i + 9*(d + i + zeroWt i) ≤
    10*copies i + d*charge i + 19*i + 81 := by decide +kernel

private theorem full_fee (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24) :
    4794 + 5*(∑ x, smallDeficit 8 (L x).card (neighborsIn A univ x).card) +
      (∑ x, copies (L x).card * (L x).card) + 9*mass A univ ≤
    10*(∑ x, copies (L x).card) + fees A L + 10*(∑ x, (L x).card) + 2709 := by
  have each (x : Point) (_ : x ∈ univ) :
      132 + 18*zeroWt (L x).card + 9*(if x ∈ once L then 1 else 0) +
        5*smallDeficit 8 (L x).card (neighborsIn A univ x).card +
        copies (L x).card * (L x).card +
        9*((neighborsIn A univ x).card + (L x).card + zeroWt (L x).card) ≤
      10*copies (L x).card + (neighborsIn A univ x).card * charge (L x).card +
        19*(L x).card + 81 := by
    have low := min_five h.thin x
    have cap := h.degree x
    have no : (L x).card ≠ 2 := by
      intro eq
      have hit : x ∈ twice L := mem_filter.mpr ⟨mem_univ _,eq⟩
      rw [h.five_blanks t (h.private_full p)] at hit
      exact notMem_empty _ hit
    simp only [mem_once]
    exact full_table (L x).card (by omega) no _ (h.thin.deg (mem_univ x)) low cap
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,t,p] at total
  unfold fees mass
  omega

/-- The first four-mark label costs at least 133 - e. Each further
one costs at least two since five blanks already imply e ≤ 131 here. -/
private theorem full_deficit (h : Rows A L) (t : (blank L).card = 5) (p : (once L).card = 24)
    (many : 40 ≤ ∑ x, (L x).card) :
    266 - mass A univ + 4*((∑ x, (L x).card) - 40) ≤
      2 * ∑ x, smallDeficit 8 (L x).card (neighborsIn A univ x).card := by
  have bound := h.blank_five_bound t p
  have count := quad_count h
  have le : 1 + ((∑ x, (L x).card) - 40) ≤ (quads L).card := by omega
  have cost := quad_deficit h 8
  have first := Nat.mul_le_mul_right (266 - mass A univ) le
  rw [add_mul,one_mul,mul_comm _ (266 - mass A univ)] at first
  have more := Nat.mul_le_mul_right ((∑ x, (L x).card) - 40)
    (show 4 ≤ 266 - mass A univ by omega)
  change (quads L).card * (266 - mass A univ) ≤ _ at cost
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem five_private (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : (blank L).card = 5) : (once L).card ≤ 23 := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  by_contra! large
  have p : (once L).card = 24 := by have := h.singleton_count; omega
  have cap := matching_weight h t p
  have edge := five_charge h (covers_blanks ok) t
  by_cases small : (∑ x, (L x).card) ≤ 39
  · have fee := uniform_fee h
    have lines := sum_nine ok g long small
    omega
  have high := h.blank_five_bound t p
  have fee := full_fee h t p
  have cost := full_deficit h t p (by omega)
  have lines := sum_lines active_inputs ok g
  omega

end Erdos151.MarkSums
