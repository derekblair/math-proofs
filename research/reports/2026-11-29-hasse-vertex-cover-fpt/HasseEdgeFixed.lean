import HasseEdgeFixedColumns
import HasseGridPairs

/-! The four fixed parts of the grid clocks. No determinant values or
inspection charges are used here. All mask and table sums reduce as
short lists, with the column statistics computed only once. -/
namespace HasseCounting.Stack
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace Minor.Fixed

private theorem columns_price : columns = 778240 := by
  simp only [columns, columnFee, ← sum_range_list]
  decide +kernel

private def counts := [1,10,45,120,210,252,210,120,45,10,1]
private def sums := [0,270,2430,9720,22680,34020,34020,22680,9720,2430,270]

private theorem histogram (d : Fin 11) :
    multiplicity d.val = counts.getD d.val 0 ∧ addresses d.val = sums.getD d.val 0 := by
  simp only [multiplicity, addresses, ← sum_range_list]
  fin_cases d <;> decide +kernel

private theorem reduced (W : ℕ) :
    minorsFixed 6 10 W = 786646 + (64*778240 +
      ∑ d ∈ Finset.range 11, (counts.getD d 0 * fees W d + rates W d * sums.getD d 0)) := by
  rw [grouped_price, columns_price]
  refine congrArg (fun x => 786646 + (64*778240 + x)) ?_
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨count, addr⟩ := histogram ⟨d, Finset.mem_range.mp hd⟩
  rw [count, addr]

theorem minors_3 : minorsFixed 6 10 (Layout.width 2 3) = 11727553917597870213418663 := by
  simp only [reduced, fees, rates, rowFee, ← sum_range_list]
  decide +kernel

theorem minors_4 : minorsFixed 6 10 (Layout.width 2 4) = 11727554304931265332985977 := by
  simp only [reduced, fees, rates, rowFee, ← sum_range_list]
  decide +kernel

theorem minors_5 : minorsFixed 6 10 (Layout.width 2 5) = 11727554692264666848906595 := by
  simp only [reduced, fees, rates, rowFee, ← sum_range_list]
  decide +kernel

theorem minors_6 : minorsFixed 6 10 (Layout.width 2 6) = 11727555079598074761180517 := by
  simp only [reduced, fees, rates, rowFee, ← sum_range_list]
  decide +kernel

end Minor.Fixed

namespace SampleSweep.Segment

private theorem assemble (n m : ℕ)
    (hm : Minor.minorsFixed 6 10 (Layout.width 2 n) = m) :
    gridFixed 2 n =
      Layout.sizesTicks 2 n + (Layout.tablesTicks (Layout.width 2 n) 2 +
        ((3*(60*(Layout.width 2 n+1))+3) + (Layout.points 2 n *
          (Grid.gridRoundTicks 6 10 (Layout.width 2 n) m 0 + 1) + Layout.points 2 n + 2) +
          (60*(Layout.width 2 n+1)+1))) := by
  rw [← hm] <;> rfl

theorem edge_fixed_3 : gridFixed 2 3 = 710165170464942294215625670448598 := by
  rw [assemble 3 _ Minor.Fixed.minors_3]
  simp only [Layout.sizesTicks, Layout.pointSizeTicks, Layout.pow2Ticks, Layout.tablesTicks,
    Layout.buildTicks, Layout.visitTicks, Layout.columnTicks, ← Minor.sum_range_list]
  decide +kernel

theorem edge_fixed_4 : gridFixed 2 4 = 710165205647574145973851971762551 := by
  rw [assemble 4 _ Minor.Fixed.minors_4]
  simp only [Layout.sizesTicks, Layout.pointSizeTicks, Layout.pow2Ticks, Layout.tablesTicks,
    Layout.buildTicks, Layout.visitTicks, Layout.columnTicks, ← Minor.sum_range_list]
  decide +kernel

theorem edge_fixed_5 : gridFixed 2 5 = 710165240830207159731769851515932 := by
  rw [assemble 5 _ Minor.Fixed.minors_5]
  simp only [Layout.sizesTicks, Layout.pointSizeTicks, Layout.pow2Ticks, Layout.tablesTicks,
    Layout.buildTicks, Layout.visitTicks, Layout.columnTicks, ← Minor.sum_range_list]
  decide +kernel

theorem edge_fixed_6 : gridFixed 2 6 = 710165276012841335489398498768653 := by
  rw [assemble 6 _ Minor.Fixed.minors_6]
  simp only [Layout.sizesTicks, Layout.pointSizeTicks, Layout.pow2Ticks, Layout.tablesTicks,
    Layout.buildTicks, Layout.visitTicks, Layout.columnTicks, ← Minor.sum_range_list]
  decide +kernel

end SampleSweep.Segment
end HasseCounting.Stack
