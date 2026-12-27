import MathProofs.Erdos151.RamseyRestorationGain

/-! Count degree-five vertices when charging the surplus from
deletion. This keeps the contribution of four-mark vertices and
bounds the degree sum on the positive support. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem local_cost (i d : ℕ) (small : i ≤ 4) (lo : 5 ≤ d) (hi : d ≤ 8)
    (cap : d+i ≤ 9) :
    let u := if 0 < extra i then 1 else 0
    let q := if 0 < extra i then d-5 else 0
    let f := if d = 5 then 1 else 0
    u ≤ q+f ∧ 4*u + 3*f ≤ cutCost d + 2*q ∧
    24 + 3*q + 2*extra i + 4*(if i = 4 then 1 else 0) ≤ gain i d + 3*d + 11*u + 2*f := by
  interval_cases d <;> interval_cases i <;> first | decide | omega

theorem support_cost (h : Rows A L) (m : mass A univ = 252) :
    let U := supportOf (fun x => extra (L x).card)
    let Q := ∑ x ∈ U, aboveFive A x
    ∃ f : ℕ, U.card ≤ Q+f ∧ 4*U.card + 3*f ≤ 18 + 2*Q ∧
      60 + 3*Q + 2*(∑ x, extra (L x).card) + 4*(quads L).card ≤
        gains A L + 11*U.card + 2*f := by
  have each (x : Point) (j : x ∈ univ) :
      let u := if 0 < extra (L x).card then 1 else 0
      let q := if 0 < extra (L x).card then aboveFive A x else 0
      let d := (neighborsIn A univ x).card
      let f := if d = 5 then 1 else 0
      u ≤ q+f ∧ 4*u + 3*f ≤ cutCost d + 2*q ∧
      24 + 3*q + 2*extra (L x).card + 4*(if (L x).card = 4 then 1 else 0) ≤
        gain (L x).card d + 3*d + 11*u + 2*f := by
    have lo := min_five h.thin x
    have cap := h.degree x
    exact local_cost _ _ (by omega) lo (h.thin.deg j) cap
  have a := sum_le_sum fun x i => (each x i).1
  have b := sum_le_sum fun x i => (each x i).2.1
  have c := sum_le_sum fun x i => (each x i).2.2
  simp only [sum_add_distrib,← mul_sum,← card_filter,← sum_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at a b c
  have budget := cut_budget h
  unfold mass at m budget
  refine ⟨(univ.filter fun x => (neighborsIn A univ x).card = 5).card,?_,?_,?_⟩
  all_goals dsimp only [supportOf,quads,gains] <;> omega

end Erdos151.MarkSums
