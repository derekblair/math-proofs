import HasseZeroGrid

/-! At zero core size all dimensions except the word width and the
number of points are fixed. Reduce the four binary masks and the
single permutation of each one-by-one determinant before summing. -/
namespace HasseCounting.Stack
open Odometer
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

namespace Minor

private theorem det_one (W : ℕ) : Det.detTicks 1 W = 2*W^2 + 33*W + 146 := by
  have prod : Det.productTicks 1 W [0] = Det.factorTicks 1 W 0 0 + 9 := by
    rw [Det.productTicks, Finset.sum_range_one] <;> rfl
  have sign : Det.signTicks W [0] = 19 := by
    change 16 + ((0*(6*W+13)+0+2) + (0+1)) = 19
    rw [Nat.zero_mul]
  have sweep : orderSweepTicks 1 1 Det.never (fun _ _ => 1) (Det.termTicks 1 W) =
      (16 + (Det.termTicks 1 W [0] + 2)) + 10 + 1 + 1 := by
    rw [orderSweepTicks, sweepTicks, pow_one, Finset.sum_range_one] <;> rfl
  rw [Det.detTicks, sweep, Det.termTicks, prod, sign, Nat.sub_self]
  unfold Det.factorTicks Records.readCost Routines.mulCost Mul.ticks
  ring

private theorem tests_nil (W : ℕ) :
    testsFixed 2 0 W [0,0] = 4*W^2 + 76*W + 372 := by
  have build (k : ℕ) : buildTicks W [] [k] = 2 := by
    simp [buildTicks, scanTicks]
  have aug (k : ℕ) : augFixed 2 W [] [] k = 2*W^2 + 38*W + 5*k + 176 := by
    change 1 + (2*k+3) + (3*(W+1)+4 + (0*(3*(W+1)+5) + 1 + (0+1))) +
      buildTicks W [] [k] + 2 + 1 + checkFixed 1 W + (k+1) + (2*k+3) = _
    rw [build, checkFixed, det_one]
    ring
  change 1 + scanTicks (augFixed 2 W [] []) [1,0] = _
  rw [scanTicks, ← sum_range_list]
  change 1 + (([augFixed 2 W [] [] 1 + 1, augFixed 2 W [] [] 0 + 1].sum + 1) + 11) = _
  rw [aug, aug, List.sum_cons, List.sum_singleton]
  ring

theorem zero_minors (W : ℕ) : minorsFixed 2 0 W = 4*W^2 + 76*W + 680 := by
  let price := fun w => roundCharge 2 0 w (testsFixed 2 0 W w)
  have first : price [1,1] = 63 := by
    simp only [price, roundCharge, splitTicks, ← sum_range_list] <;> rfl
  have second : price [0,1] = 57 := by
    simp only [price, roundCharge, splitTicks, ← sum_range_list] <;> rfl
  have third : price [1,0] = 57 := by
    simp only [price, roundCharge, splitTicks, ← sum_range_list] <;> rfl
  have last : price [0,0] = 51 + testsFixed 2 0 W [0,0] := by
    simp only [price, roundCharge, splitTicks, ← sum_range_list]
    change 39 + 3 + (testsFixed 2 0 W [0,0]+1) + 8 = _
    ring
  change 28 + sweepTicks 2 2 price + 5 + 2 + 3 = _
  rw [sweepTicks, ← sum_range_list]
  change 28 + ([price [1,1]+3+1, price [0,1]+11+1, price [1,0]+3+1,
    price [0,0]+20+1].sum + 1) + 5 + 2 + 3 = _
  simp only [first, second, third, last, tests_nil, List.sum_cons, List.sum_nil]
  ring

end Minor

namespace SampleSweep.Segment

theorem zero_grid (n : ℕ) :
    gridFixed 0 n + Layout.points 0 n * 2 = 4*n^3 + 688*n^2 + 39572*n + 758147 := by
  have pts : Layout.points 0 n = n+49 := rfl
  have wid : Layout.width 0 n = n+52 := by
    change 1 * (2*1 + (Layout.points 0 n + 1)) = _
    rw [pts]
    ring
  have sizes : Layout.sizesTicks 0 n = 7*n + 715 := by
    have dbl : Layout.pow2Ticks (2+1) = 59 := by
      rw [Layout.pow2Ticks, ← Minor.sum_range_list] <;> rfl
    change Layout.sizeCharge 0 n (Layout.pointSizeCharge 1 2 n (Layout.pow2Ticks (2+1))) = _
    rw [dbl, Layout.sizeCharge, pts]
    change 20 + 6 + Layout.pointSizeCharge 1 2 n 59 +
      Layout.widthCost 1 2 (n+49) + 3 + 2 = _
    unfold Layout.pointSizeCharge Layout.widthCost Layout.mulUCost
    ring
  have tables (W : ℕ) : Layout.tablesTicks W 0 = 33 := by
    simp only [Layout.tablesTicks, Layout.buildTicks, Layout.visitTicks, Nat.zero_mul,
      Finset.range_zero, Finset.sum_empty] <;> rfl
  dsimp only [gridFixed]
  rw [sizes, tables, pts, wid]
  change 7*n+715 + (33 + filterFixed 2 0 (n+52) (n+49)) + (n+49)*2 = _
  unfold filterFixed Grid.gridRoundTicks
  rw [Minor.zero_minors]
  ring

end SampleSweep.Segment
end HasseCounting.Stack
