import MathProofs.Erdos151.RamseyBlankDeficit

/-! At most two degree-five vertices can discount the charge for
the excess. Each four-mark vertex uses one of those discounts but
contributes three units of charge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem excess_charge (h : Rows A L) (upper : mass A univ ≤ 258) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card + 2*(quads L).card ≤
      70 + ∑ x, extraCost A L x := by
  have each (x : Point) (i : x ∈ univ) :
      (L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0) +
        2*(if (L x).card = 4 then 1 else 0) ≤
      2 + extraCost A L x + (if (neighborsIn A univ x).card = 5 then 1 else 0) := by
    have := h.degree x
    have := min_five h.thin x
    have := h.thin.deg i
    simp only [zeroWt,mem_once,extraCost,surcharge]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,empty_weight,← card_filter,filter_mem_eq_inter,
    univ_inter,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have f := FivePacking.at_most_two (F := univ.filter fun x =>
      (neighborsIn A univ x).card = 5) h.thin upper (fun _ i => (mem_filter.mp i).2)
  unfold quads
  omega

theorem five_extra_gain (h : Rows A L) (m : mass A univ = 254)
    (s : (∑ x, (L x).card) = 40) (p : 2*(blank L).card + (once L).card = 33) :
    48 + 4*(quads L).card ≤ gains A L + 6*(blank L).card := by
  have charge := excess_charge h (by omega)
  have gain := (packed_gain h (by omega)).2
  rw [LowPairs.extra_support] at gain
  omega

end Erdos151.MarkSums
