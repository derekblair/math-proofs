import MathProofs.Erdos151.RamseyFivePacking
import MathProofs.Erdos151.RamseyRepeatCharge

/-! Below 129 edges every vertex has a neighbor of degree below
eight. From a blank, either this contact contributes positive
weight or the missing degree contributes to the restoration gain. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem deficient_neighbor (h : Thin A univ 8) (upper : mass A univ ≤ 256) (x : Point) :
    1 ≤ ∑ y ∈ neighborsIn A univ x, if (neighborsIn A univ y).card < 8 then 1 else 0 := by
  have size : 33 - (neighborsIn A univ x).card = (dual A univ x).card := by
    have t := dual_size (G := A) (mem_univ x)
    rw [card_univ,Fintype.card_fin] at t
    omega
  have bound (d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) :
      129 ≤ DeepFloors.raised (33-d) + 8*d := by
    interval_cases d <;> decide
  have line := bound _ (min_five h x) (h.deg (mem_univ x))
  rw [size] at line
  have := DeepFloors.raised_floor h (by simp) (mem_univ x)
  have split := h.mass_split (mem_univ x)
  have each (y) (_ : y ∈ neighborsIn A univ x) :
      8 ≤ (neighborsIn A univ y).card +
        8 * (if (neighborsIn A univ y).card < 8 then 1 else 0) := by split <;> omega
  have t := sum_le_sum each
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at t
  unfold rowsum at split
  omega

private theorem vertex_gain (i d : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) (cap : d+i ≤ 9) :
    2*surcharge i d ≤ gain i d ∧
    24 + 2*surcharge i d ≤ gain i d + 3*d +
      6*(if 0 < extra i then 1 else 0) + 3*(if d = 5 then 1 else 0) := by
  have : i ≤ 4 := by omega
  interval_cases d <;> interval_cases i <;> first | decide | omega

theorem packed_gain (h : Rows A L) (upper : mass A univ ≤ 258) :
    2*(∑ x, extraCost A L x) ≤ gains A L ∧
    810 + 2*(∑ x, extraCost A L x) ≤ gains A L + 3*mass A univ +
      6*(supportOf fun x => extra (L x).card).card := by
  have each (x) (m : x ∈ univ) :=
    vertex_gain _ _ (min_five h.thin x) (h.thin.deg m) (h.degree x)
  have a := sum_le_sum fun x m => (each x m).1
  have b := sum_le_sum fun x m => (each x m).2
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at a b
  have f := FivePacking.at_most_two (F := univ.filter fun x =>
      (neighborsIn A univ x).card = 5) h.thin upper (fun _ i => (mem_filter.mp i).2)
  unfold gains extraCost mass supportOf
  omega

private theorem payment (i d n : ℕ) (lo : 5 ≤ d) (hi : d ≤ 8) (cap : d+i ≤ 9)
    (small : n ≤ 3) :
    n * (if d < 8 then 1 else 0) + 2*surcharge i d ≤ n * extra i + gain i d := by
  have pay := vertex_gain i d lo hi cap
  by_cases pos : 0 < extra i
  · have := Nat.mul_le_mul_left n (show (if d < 8 then 1 else 0) ≤ extra i by split <;> omega)
    omega
  rw [if_neg pos] at pay
  by_cases less : d < 8
  · rw [if_pos less,mul_one]
    by_cases five : d = 5
    · rw [if_pos five] at pay; omega
    rw [if_neg five] at pay
    omega
  rw [if_neg less,mul_zero]
  omega

theorem blank_deficit (h : Rows A L) (upper : mass A univ ≤ 256) :
    (blank L).card + 2*(∑ x, extraCost A L x) ≤ blankLoad A L + gains A L := by
  have need := sum_le_sum (s := blank L) fun x _ => deficient_neighbor h.thin upper x
  rw [sum_const,smul_eq_mul,mul_one,TripleWalks.by_middle] at need
  have few (y) : (neighborsIn A (blank L) y).card ≤ 3 :=
    h.blanks.cap _ (filter_subset _ _) ((neighbors_independent h.thin.tf (mem_univ y)).subset
      (filter_subset_filter _ (subset_univ _)))
  have pay := sum_le_sum (s := univ) fun y j =>
    payment _ _ _ (min_five h.thin y) (h.thin.deg j) (h.degree y) (few y)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at pay
  unfold extraCost blankLoad gains
  omega

/- At 39 incidences combine both copies of the gain in the
restoration bound with the positive load of the blanks. -/
set_option synthInstance.maxSize 2048 in
theorem gain39 {X : Point → Finset Point} (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (g : ResidualGraph 118 134 X)
    (s : (∑ x, (L x).card) = 39) :
    10*(blank L).card + (∑ a, links g.graph (blank L) (row L a)) +
        blankLoad g.graph L + 2*gains g.graph L ≤
      52 + weighted g.graph (fun y => extra (L y).card) := by
  have h := of_layer g ok
  have := loaded_ledger h
  have := gain_fee h
  have := sum_nine ok g long s.le
  omega

end Erdos151.MarkSums
