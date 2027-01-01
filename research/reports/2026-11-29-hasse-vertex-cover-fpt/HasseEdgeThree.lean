import HasseEdgeFixed
import HasseEdgeUnit

/-! The first successful power of two for the three-label input
can be proved without a census of determinant signs. Count at most
one ordinary and M augmented words per mask. -/
namespace HasseCounting.Stack
open Minor Odometer
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private theorem words_per_mask (P : ℕ → ℕ → ℤ) (c M : ℕ) (w : List ℕ) :
    (roundValues P c M w).length ≤ M+1 := by
  have hs : (skips w c M).length ≤ M := by
    unfold skips
    exact (List.length_filter_le _ _).trans_eq List.length_range
  simp only [roundValues]
  split_ifs <;> simp only [List.length_nil, List.length_append, List.length_map,
    List.length_cons] <;> omega

private theorem mask_inspections (W : ℕ) (xs : List ℤ) :
    (xs.map (inspection W)).sum ≤ xs.length * (W+3) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have cnt := List.count_le_length (a := true) (l := enc (W+1) x)
    rw [enc_length] at cnt
    have one : inspection W x ≤ W+3 := by
      unfold inspection bad
      split <;> omega
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih one

private theorem inspection_limit (P : ℕ → ℕ → ℤ) (c M W : ℕ) :
    visitsSum P c M (inspection W) ≤ 2^(c+M) * ((M+1)*(W+3)) := by
  have one (w : List ℕ) := (mask_inspections W (roundValues P c M w)).trans
    (Nat.mul_le_mul_right (W+3) (words_per_mask P c M w))
  unfold visitsSum
  refine (Finset.sum_le_sum (fun j _ => one (unrank 2 (c+M) (2^(c+M)-1-j)))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem grid_inspection_limit (h n : ℕ) :
    Layout.gridInspections h n ≤ Layout.points h n *
      (2^(h*(h+3)+(2*h+2)) * ((2*h+2+1)*(Layout.width h n+3))) := by
  unfold Layout.gridInspections Layout.gridVisits
  refine (Finset.sum_le_sum (fun j _ =>
    inspection_limit (Grid.pt (Grid.acceptZ h) Grid.powerZ (j+1)) _ _ _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

namespace SampleSweep.Segment

/-- Everything except the data-dependent grid inspections. -/
def threeFixed := edgeTime 0 4810 710165170464942294215625670448598
  (edgeUnitPrice (Reader.pairWidth 2 3))

private theorem compact_total (n g : ℕ) (fixed : gridFixed 2 n = g) :
    gridFixed 2 n + Layout.gridVisits 2 n (compactInspection (Layout.width 2 n)) =
      g + Layout.gridInspections 2 n :=
  (gridTicks_compact 2 n).symm.trans
    ((gridTicks_formula 2 n).trans (congrArg (· + Layout.gridInspections 2 n) fixed))

theorem three_budgets : EdgeBudgets 0 (threeFixed + Layout.gridInspections 2 3) := by
  have prices : EdgePrices 0 (710165170464942294215625670448598 + Layout.gridInspections 2 3)
      (edgeUnitPrice (Reader.pairWidth 2 3)) := by
    constructor
    · simp only [Nat.zero_add]
      exact compact_total 3 _ edge_fixed_3
    · intro t _ _
      rw [edge_root_three, rootPattern, edgeExtra, Nat.zero_mul, Nat.add_zero]
      split <;> rfl
  have add (x : ℕ) : edgeTime 0 4810 (710165170464942294215625670448598 + x)
      (edgeUnitPrice (Reader.pairWidth 2 3)) = threeFixed + x := by
    unfold threeFixed edgeTime
    ac_rfl
  rw [← add]
  exact edge_budgets edge_outside_prices.1 prices

/-- Both thresholds lie strictly above the penultimate test.
The longer (adaptive) clock still fits in the last test. -/
theorem three_threshold :
    2^2471 < threeFixed + Layout.gridInspections 2 3 ∧
    threeFixed + Layout.gridInspections 2 3 + 11 ≤ 2^2472 := by
  have small : Layout.gridInspections 2 3 ≤ 18504402695640517705728 :=
    (grid_inspection_limit 2 3).trans (by decide +kernel)
  exact ⟨lt_of_lt_of_le (by decide +kernel : 2^2471 < threeFixed) (Nat.le_add_right _ _),
    (Nat.add_le_add_right (Nat.add_le_add_left small threeFixed) 11).trans (by decide +kernel)⟩

end SampleSweep.Segment
end HasseCounting.Stack
