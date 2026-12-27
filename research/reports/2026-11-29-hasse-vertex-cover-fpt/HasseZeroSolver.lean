import HasseEmptyClock
import HasseZeroGrid

/-! The two-slot numerator stays nonnegative even at t = 0. Thus every
sample takes the same signed-division branch. Only conversion and unary
traffic vary with the point, and their total is affine in t. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

namespace PointEval.Two

theorem numerator_nonneg (t n : ℕ) : 0 ≤ numerator (entries t) n := by
  have hz (k : Fin 2) : 0 ≤ entries t k := by
    fin_cases k <;> simp [entries] <;> positivity
  have hd (x : Fin 2 → ℤ) (hx : ∀ k, 0 ≤ x k) : 0 ≤ dot unitMass (entries t) x := by
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (hz k)) (hx k)
  have cells (s : ℕ) : ∀ k, 0 ≤ nums unitMass (entries t) s k := by
    induction s with
    | zero => intro k; exact zero_le_one
    | succ s ih =>
      intro k
      rw [nums, nextNum]
      exact add_nonneg (hd _ ih) (mul_nonneg (mul_nonneg (ih k) (hz k)) (by positivity))
  cases n with
  | zero => exact zero_le_one
  | succ s => exact hd _ (cells s)

end PointEval.Two

namespace SampleSweep.Segment
open PointEval

/-- Include dispatch and the final transfer. W counts the sign bit. -/
def zeroBase (W n : ℕ) :=
  4*W^2 + 76*W + 89 + n*(16*W^2 + 166*W + 154)

theorem zero_solve (w n t : ℕ) :
    emptyTicks w n t + 1 = zeroBase (w+1) n + (9*(w+1)+15)*t := by
  have sx := not_lt.mpr (Two.numerator_nonneg t n)
  have sy := not_lt.mpr (Int.natCast_nonneg n.factorial)
  rw [emptyTicks, emptyDivisionTicks, decide_eq_false sx, decide_eq_false sy]
  unfold zeroBase Two.assembleCost Two.prepCost Two.stepCost Two.dotCost cellCost
    Routines.mulCost Mul.ticks Routines.divCost Div.ticks
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem zero_solve_sum (I : Input) (h : (Exec.core I).length = 0) :
    let G := Layout.points 0 I.n
    let W := Reader.pairWidth 0 I.n
    ((nodes I).reverse.map (emptyPointTicks I)).sum =
      G * zeroBase W I.n + (9*W+15)*(G*(G+1)/2) := by
  let W := Reader.pairWidth 0 I.n
  have pos : 1 ≤ W := (Points.interpWidth_pos I.n).trans (Reader.width_output _ _)
  have total (ts : List ℕ) :
      (ts.map (emptyPointTicks I)).sum =
        ts.length * zeroBase W I.n + (9*W+15)*ts.sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have head : emptyPointTicks I t = zeroBase W I.n + (9*W+15)*t := by
        rw [emptyPointTicks, h, zero_solve, Nat.sub_add_cancel pos]
      rw [List.map_cons, List.sum_cons, head, ih, List.length_cons, List.sum_cons]
      ring
  dsimp only
  rw [List.map_reverse, List.sum_reverse, total, nodes, h, Reader.zero_node_count,
    Reader.zero_node_sum]

/-- No sample-sized or point-sized loop remains. Only the fixed dimensions
of the zero-core layout enter grid preparation and width construction. -/
def zeroInterpolation (n : ℕ) :=
  let G := Layout.points 0 n
  let W := Reader.pairWidth 0 n
  let S := G*(G+1)/2
  gridFixed 0 n + G*2 + (G*zeroBase W n + (9*W+15)*S) +
    (cleanCost 0 n + (prepareTicks 0 n + sweepCharge G W G S) +
      Lagrange.positiveTicks G W (Points.interpWidth n))

theorem zero_interpolation (I : Input) (h : (Exec.core I).length = 0) :
    emptyInterpolationTicks I = zeroInterpolation I.n := by
  simp only [emptyInterpolationTicks, zero_solve_sum I h, commonTicks, productionCharge,
    suffixTicks, reconstructionTicks, sweepTicks, h, Minor.zero_grid_visits,
    Reader.zero_node_count, Reader.zero_node_sum, zeroInterpolation]

end SampleSweep.Segment
end HasseCounting.Stack
