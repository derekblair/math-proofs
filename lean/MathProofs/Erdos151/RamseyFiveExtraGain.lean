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

private theorem surcharge_line {i d : ℕ} (cap : d+i ≤ 9) (lo : 5 ≤ d) :
    i + 2*zeroWt i + (if i = 1 then 1 else 0) + 2*(if i = 4 then 1 else 0) ≤
      2 + surcharge i d + (if d = 5 then 1 else 0) := by
  by_cases small : i ≤ 2
  · have : i + 2*zeroWt i + (if i = 1 then 1 else 0) = 2 := by
      unfold zeroWt
      split_ifs <;> omega
    rw [this,if_neg (show i ≠ 4 by omega)]
    omega
  rw [zeroWt,if_neg (show i ≠ 0 by omega),if_neg (show i ≠ 1 by omega)]
  unfold surcharge
  split_ifs <;> omega

theorem excess_charge (h : Rows A L) (upper : mass A univ ≤ 258) :
    (∑ x, (L x).card) + 2*(blank L).card + (once L).card + 2*(quads L).card ≤
      70 + ∑ x, extraCost A L x := by
  have each (x : Point) (_ : x ∈ univ) :
      (L x).card + 2*zeroWt (L x).card + (if x ∈ once L then 1 else 0) +
        2*(if (L x).card = 4 then 1 else 0) ≤
      2 + extraCost A L x + (if (neighborsIn A univ x).card = 5 then 1 else 0) := by
    simp only [mem_once]
    exact surcharge_line (h.degree x) (min_five h.thin x)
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
