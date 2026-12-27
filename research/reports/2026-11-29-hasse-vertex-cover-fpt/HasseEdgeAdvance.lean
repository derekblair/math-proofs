import HasseDetFormula
import HasseEdgeWritePrice

/-! Price the first unsigned advance independently of all published
root totals. W includes the sign bit in both closed expressions. -/
namespace HasseCounting.Stack.SampleSweep.Segment
set_option maxHeartbeats 2400000

def edgeDetTime (W : ℕ) :=
  Nat.factorial 168 * (336*W^2 + 7156811*W + 25307246) +
    100556*168^168 + 304473194928*168^166 + 340*Det.borrowSum 168 168 + 3*W + 85859

theorem edge_det_time (w : ℕ) : Det.detTicks 168 w = edgeDetTime (w+1) := by
  have half (a : ℕ) : a * (33*776216 + (63+6*w)*14028) / 2 =
      a * (13249446 + 42084*w) := by
    rw [show a * (33*776216 + (63+6*w)*14028) = a * (13249446 + 42084*w) * 2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [Det.det_formula (by decide : 0 < 168)]
  simp only [Det.detFormula, Det.filterPrice, Det.acceptedPrice, Det.termFixed,
    Det.productFixed, Routines.mulCost, Mul.ticks, Det.order168_counts.1,
    Det.order168_counts.2, half, edgeDetTime, show 168-2 = 166 by decide,
    show 168-1 = 167 by decide]
  ring

def edgeFirst (W : ℕ) :=
  336*edgeDetTime W + 2809296*W^2 + 122695955*W + 201832881377

theorem edge_first (w : ℕ) : edgeAdvance w = edgeFirst (w+1) := by
  rw [edgeAdvance, edge_writers_price, edge_det_time, edgeFirst]
  ring

end HasseCounting.Stack.SampleSweep.Segment
