import MathProofs.Erdos151.RamseyContactPriceRows

/-! The bill already includes the additional charge for each mark
seen from a blank. Sum the edge comparison in both directions. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.ContactPrices
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem scale (A : SimpleGraph Point) (n : ℕ) (f : Point → Point → ℕ) :
    (∑ x, ∑ y ∈ neighborsIn A univ x, n * f x y) =
      n * (∑ x, ∑ y ∈ neighborsIn A univ x, f x y) := by
  simp only [mul_sum]

set_option maxHeartbeats 800000 in
theorem edge_sum (h : Rows A L) :
    116 * (edgeTotal A L + 2 * fees A L) + LocalPrices.total A (bill A L) ≤
      116 * (14 * mass A univ) + LocalPrices.total A (credit A L) +
        74 * mass A (triples L) := by
  have size (x) : (L x).card ≤ 4 := by
    have := min_five h.thin x
    have := h.degree x
    omega
  have each (x : Point) (_ : x ∈ univ) (y) (i : y ∈ neighborsIn A univ x) :
      232 * (copies (L x ∪ L y).card + charge (L x).card + charge (L y).card) +
          bill A L x y + bill A L y x ≤
        232 * 14 + credit A L x y + credit A L y x +
          148 * (LocalPrices.three (L x).card * LocalPrices.three (L y).card) := by
    have cap : (L x ∪ L y).card ≤ 6 := by simpa using card_le_univ (L x ∪ L y)
    rw [card_union_of_disjoint (h.apart _ _ (mem_neighbors.mp i).2)] at cap ⊢
    exact edge_table _ (size x) _ (h.thin.deg (mem_univ x)) (min_five h.thin x) (h.degree x)
      _ (size y) _ (h.thin.deg (mem_univ y)) (min_five h.thin y) (h.degree y) cap
  have tally := sum_le_sum fun x m => sum_le_sum (each x m)
  simp only [sum_add_distrib] at tally
  rw [scale A 232 (fun x y => copies (L x ∪ L y).card + charge (L x).card + charge (L y).card),
    scale A 232 (fun _ _ => 14),
    scale A 148 (fun x y => LocalPrices.three (L x).card * LocalPrices.three (L y).card)] at tally
  rw [LocalPrices.reverse_sum A (bill A L),LocalPrices.reverse_sum A (credit A L),
    LocalPrices.triple_sum] at tally
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at tally
  rw [charge_flip,fourteen_mass] at tally
  unfold LocalPrices.total at tally ⊢
  unfold fees at tally ⊢
  unfold edgeTotal
  omega

end Erdos151.MarkSums.ContactPrices
