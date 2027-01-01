import MathProofs.Erdos151.RamseyRounded

/-! Equality cases of the two degree estimates. The extremal excess
at 126, 127 or 128 edges can only come from degree-six triples. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private def penalty (lo i d : ℕ) :=
  if (i = 3 ∧ d = 6) ∨ (i ≤ 2 ∧ lo ≤ d) then 0 else 1

def TripleDegrees (A : SimpleGraph Point) (L : Point → Label) (lo : ℕ) : Prop :=
  ∀ x, ((L x).card = 3 ∧ (neighborsIn A univ x).card = 6) ∨
    ((L x).card ≤ 2 ∧ lo ≤ (neighborsIn A univ x).card)

private theorem degrees_of_zero {lo : ℕ}
    (zero : (∑ x, penalty lo (L x).card (neighborsIn A univ x).card) = 0) :
    TripleDegrees A L lo := by
  intro x
  have t := single_le_sum (f := fun y => penalty lo (L y).card (neighborsIn A univ y).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [zero] at t
  unfold penalty at t
  split at t
  next yes => exact yes
  omega

private theorem low_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    2*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + 3*(if i = 4 then 1 else 0) ≤
      cutCost d + 4 ∧
    9*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + d*rounded d + 7*d + penalty 7 i d ≤
      needed d + 72 + 6*(if i = 4 then 1 else 0) := by decide +kernel

set_option maxHeartbeats 1600000 in
theorem equality126 (h : Rows A L) (m : mass A univ = 252)
    (e : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 76) :
    TripleDegrees A L 7 ∧ ∀ x, (∑ y ∈ neighborsIn A univ x,
      rounded (neighborsIn A univ y).card) = needed (neighborsIn A univ x).card := by
  have each (x : Point) (u : x ∈ univ) :
      2*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        3*(if (L x).card = 4 then 1 else 0) ≤ cutCost (neighborsIn A univ x).card + 4 ∧
      9*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        (neighborsIn A univ x).card * rounded (neighborsIn A univ x).card +
        7*(neighborsIn A univ x).card + penalty 7 (L x).card (neighborsIn A univ x).card ≤
      needed (neighborsIn A univ x).card + 72 + 6*(if (L x).card = 4 then 1 else 0) := by
    have low := min_five h.thin x
    have cap := h.degree x
    simp only [mem_once]
    exact low_table (L x).card (by omega) _ (h.thin.deg u) low cap
  have a := sum_le_sum (fun x i => (each x i).1)
  have b := sum_le_sum (fun x i => (each x i).2)
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at a b
  have budget := cut_budget h
  have second := rounded_budget h.thin m
  have per := rounded_row_lower h.thin m
  unfold mass at m budget
  refine ⟨degrees_of_zero (by omega),?_⟩
  intro x
  by_contra ne
  have strict := sum_lt_sum per ⟨x,mem_univ _,lt_of_le_of_ne (per x (mem_univ _)) ne.symm⟩
  rw [TripleWalks.by_middle] at strict
  omega

private theorem high_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    4*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) + 2*d +
      smallDeficit 8 i d + penalty 8 i d ≤ 24 + 3*(if i = 4 then 1 else 0) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem equality127_128 (h : Rows A L) (m : mass A univ ≤ 256)
    (e : mass A univ + 2*((∑ x, (L x).card) + 2*(blank L).card + (once L).card) = 408) :
    TripleDegrees A L 8 := by
  have each (x : Point) (u : x ∈ univ) :
      4*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) +
        2*(neighborsIn A univ x).card + smallDeficit 8 (L x).card (neighborsIn A univ x).card +
        penalty 8 (L x).card (neighborsIn A univ x).card ≤
      24 + 3*(if (L x).card = 4 then 1 else 0) := by
    have low := min_five h.thin x
    have cap := h.degree x
    simp only [mem_once]
    exact high_table (L x).card (by omega) _ (h.thin.deg u) low cap
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have packed := (Nat.mul_le_mul_left (quads L).card
    (show 10 ≤ 186 + 10*8 - mass A univ by omega)).trans (quad_deficit h 8)
  unfold quads at packed
  unfold mass at e
  exact degrees_of_zero (by omega)

end Erdos151.MarkSums
