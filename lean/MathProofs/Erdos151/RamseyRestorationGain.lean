import MathProofs.Erdos151.RamseyDeletionCost
import MathProofs.Erdos151.RamseyPrivate39

/-! Retain the whole surplus of the slope-nine estimate. At the
126-edge floor, both a smaller degree and a larger label spend
some of the eighteen available units of deletion surplus. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

/-- The exact amount above the uniform vertex bound in §166. -/
def gain (i d : ℕ) :=
  9*copies i + d*charge i + 14*i - (70 + 9*zeroWt i + copies i*i + 7*d)

def gains (A : SimpleGraph Point) (L : Point → Label) :=
  ∑ x, gain (L x).card (neighborsIn A univ x).card

def aboveFive (A : SimpleGraph Point) (x : Point) :=
  (neighborsIn A univ x).card - 5

theorem gain_fee (h : Rows A L) :
    2380 + 9*(blank L).card + gains A L +
        (∑ x, copies (L x).card * (L x).card) + 7*mass A univ ≤
      9*(∑ x, copies (L x).card) + fees A L + 14*(∑ x, (L x).card) := by
  have each (x : Point) (_ : x ∈ univ) :
      70 + 9*zeroWt (L x).card + gain (L x).card (neighborsIn A univ x).card +
          copies (L x).card * (L x).card + 7*(neighborsIn A univ x).card ≤
        9*copies (L x).card + (neighborsIn A univ x).card * charge (L x).card +
          14*(L x).card := by
    have := uniform_table (L x).card (by simpa using card_le_univ (L x)) _
      (h.thin.deg (mem_univ x)) (min_five h.thin x) (h.degree x)
    unfold gain
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at total
  unfold gains fees mass
  omega

private theorem cost_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    54 + 10*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) ≤
      2*gain i d + 3*cutCost d + 6*(d + i + zeroWt i) + 20 := by decide +kernel

theorem gain126 (h : Rows A L) (m : mass A univ = 252) (s : (∑ x, (L x).card) = 39) :
    7*(blank L).card + 5*(once L).card ≤ gains A L + 127 := by
  have each (x : Point) (j : x ∈ univ) :
      54 + 10*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) ≤
        2*gain (L x).card (neighborsIn A univ x).card + 3*cutCost (neighborsIn A univ x).card +
          6*((neighborsIn A univ x).card + (L x).card + zeroWt (L x).card) + 20 := by
    have lo := min_five h.thin x
    have hi := h.degree x
    simp only [mem_once]
    exact cost_table _ (by omega) _ (h.thin.deg j) lo hi
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have cap := cut_budget h
  unfold mass at m cap
  unfold gains
  omega

private theorem positive_table : ∀ i ≤ 4, ∀ d ≤ 8, 5 ≤ d → d+i ≤ 9 →
    let u := if 0 < extra i then 1 else 0
    let q := if 0 < extra i then d-5 else 0
    (24 + 3*q + 2*surcharge i d ≤ gain i d + 3*d + 9*u) ∧
    (7*u ≤ cutCost d + 5*q) ∧
    (4*u + 3*(i + 2*zeroWt i + (if i = 1 then 1 else 0)) ≤
      cutCost d + 2*q + 3*surcharge i d + 6) := by decide +kernel

/-- The last two inequalities bound the sum of the ambient degrees
above five on the positive support. A degree-five triple costs extra. -/
theorem positive_estimates (h : Rows A L) (m : mass A univ = 252) :
    let U := supportOf (fun x => extra (L x).card)
    let Q := ∑ x ∈ U, aboveFive A x
    let b := ∑ x, extraCost A L x
    (60 + 3*Q + 2*b ≤ gains A L + 9*U.card) ∧
    (7*U.card ≤ 18 + 5*Q) ∧ (4*U.card + 3*((∑ x, (L x).card) + 2*(blank L).card + (once L).card) ≤
      222 + 2*Q + 3*b) := by
  have each (x : Point) (j : x ∈ univ) :
      let u := if 0 < extra (L x).card then 1 else 0
      let q := if 0 < extra (L x).card then aboveFive A x else 0
      let d := (neighborsIn A univ x).card
      (24 + 3*q + 2*extraCost A L x ≤ gain (L x).card d + 3*d + 9*u) ∧
      (7*u ≤ cutCost d + 5*q) ∧
      (4*u + 3*((L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0)) ≤
        cutCost d + 2*q + 3*extraCost A L x + 6) := by
    have lo := min_five h.thin x
    have hi := h.degree x
    simp only [mem_once]
    exact positive_table (L x).card (by omega) _ (h.thin.deg j) lo hi
  have a := sum_le_sum fun x i => (each x i).1
  have b := sum_le_sum fun x i => (each x i).2.1
  have c := sum_le_sum fun x i => (each x i).2.2
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at a b c
  have cap := cut_budget h
  unfold mass at m cap
  dsimp only [supportOf,gains]
  omega

theorem positive_budget (h : Rows A L) (m : mass A univ = 252)
    (one : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 69) :
    let U := supportOf (fun x => extra (L x).card)
    let Q := ∑ x ∈ U, aboveFive A x
    let b := ∑ x, extraCost A L x
    (60 + 3*Q + 2*b ≤ gains A L + 9*U.card) ∧
    (7*U.card ≤ 18 + 5*Q) ∧ (4*U.card + 3 ≤ 18 + 2*Q + 3*b) := by
  obtain ⟨gain_bound,first,second⟩ := positive_estimates h m
  rw [one] at second
  exact ⟨gain_bound,first,by omega⟩

end Erdos151.MarkSums
