import MathProofs.Erdos151.RamseyTripleWalks
import MathProofs.Erdos151.RamseyRestorationGain

/-! Pack the open neighborhoods of *all* vertices of degree five.
An unmatched center keeps its own three units of deficit outside
the packing. This gives a bound even when the labels are unknown. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.FivePacking

variable {A : SimpleGraph Point} {F : Finset Point}

theorem one_neighbor (h : Thin A univ 8)
    (five : ∀ x ∈ F, (neighborsIn A univ x).card = 5) (y : Point) :
    (neighborsIn A F y).card ≤ 1 := by
  by_contra! many
  obtain ⟨x,i,z,j,ne⟩ := one_lt_card.mp many
  obtain ⟨u,e⟩ := mem_neighbors.mp i
  obtain ⟨v,g⟩ := mem_neighbors.mp j
  have := LowPairs.common h ne (five x u).le (five z v).le (by decide)
  have := card_pos.mpr (show (label A univ x z).Nonempty from
    ⟨y,mem_label.mpr ⟨mem_univ _,e.symm,g.symm⟩⟩)
  omega

private theorem row (h : Thin A univ 8) {x : Point}
    (five : (neighborsIn A univ x).card = 5) :
    266 - mass A univ ≤ ∑ y ∈ neighborsIn A univ x, 2*(8 - (neighborsIn A univ y).card) := by
  have size : (dual A univ x).card = 28 := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin,five] at t
    omega
  have := (active_inputs (V := Point)).at28 (h.away (mem_univ x)) size
  have split := h.mass_split (mem_univ x)
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      16 ≤ 2*(8 - (neighborsIn A univ y).card) + 2*(neighborsIn A univ y).card := by omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,five,sum_add_distrib,← mul_sum,← mul_sum] at total
  rw [← mul_sum]
  unfold rowsum at split
  omega

/-- Unmatched members of F cannot occur in any of the neighborhoods. -/
theorem packing (h : Thin A univ 8)
    (five : ∀ x ∈ F, (neighborsIn A univ x).card = 5) :
    F.card * (266 - mass A univ) + 6*F.card + 2*mass A univ ≤ 544 + 6*mass A F := by
  let cost := fun y => 2*(8 - (neighborsIn A univ y).card)
  have each (y : Point) (m : y ∈ univ) :
      (neighborsIn A F y).card * cost y + (if y ∈ F then 6 else 0) +
        2*(neighborsIn A univ y).card ≤
      16 + 6*(if y ∈ F then (neighborsIn A F y).card else 0) := by
    have := one_neighbor h five y
    have := h.deg m
    unfold cost
    by_cases i : y ∈ F
    · rw [if_pos i,if_pos i,five y i]
      omega
    rw [if_neg i,if_neg i]
    rcases Nat.eq_zero_or_pos (neighborsIn A F y).card with n|n
    · rw [n,zero_mul]; omega
    rw [show (neighborsIn A F y).card = 1 by omega,one_mul]
    omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  have need := sum_le_sum fun x i => row h (five x i)
  rw [sum_const,smul_eq_mul,TripleWalks.by_middle] at need
  unfold cost at total
  unfold mass at total need ⊢
  omega

theorem at_most_two (h : Thin A univ 8) (upper : mass A univ ≤ 258)
    (five : ∀ x ∈ F, (neighborsIn A univ x).card = 5) : F.card ≤ 2 := by
  have edges := sum_le_sum (s := F) fun x _ => one_neighbor h five x
  rw [sum_const,smul_eq_mul,mul_one] at edges
  change mass A F ≤ F.card at edges
  have cap := packing h five
  obtain ⟨_,even⟩ := mass_even A F
  by_contra! many
  by_cases eq : F.card = 3
  · rw [eq] at cap
    omega
  have four := Nat.mul_le_mul_right (266 - mass A univ) (show 4 ≤ F.card by omega)
  omega

end Erdos151.MarkSums.FivePacking
