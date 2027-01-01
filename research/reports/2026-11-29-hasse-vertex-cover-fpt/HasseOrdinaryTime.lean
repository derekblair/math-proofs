import HasseOrdinaryRow
import HasseScaledTime

/-! The loop over inactive coordinates and the total multiplicity
are both parameter bounded. The slot sweep's budget covers this call. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

private def ordinaryCap (w T : ℕ) :=
  let neg := sampleCap w T + (6*(w+1)+6)
  let step := shiftMatchCost T T + ((w+1+1 + neg)+1)
  let scan := 3*w+7 + (T*(step+1)+T+2)
  let same := copyDigitsCost T T + matchCost T T + (scan+1)
  let ce := 3*T+3 + (T+1 + same + 1)
  let weight := sampleCap w T + (Dot.multiplicityCost w T T + Dot.productCost (w+1)) + (2*(w+1)+2)
  let test := shiftMatchCost T T + (weight + (3*w+7) + 1)
  let pc := T+1+(T+1) + (test + (T+1+(T+1)))
  branchCost T + slotCost w T T (ce+pc)

private theorem ordinaryCap_le (w T : ℕ) : ordinaryCap w T ≤ Dot.cap w T := by
  unfold ordinaryCap branchCost slotCost shiftMatchCost copyDigitsCost matchCost
    sampleCap Dot.multiplicityCost Dot.productCost mulCost Mul.ticks Dot.cap
  dsimp only
  poly_le

theorem ordinary_bound {h M r S : ℕ} (w : ℕ)
    (hm : M ≤ Dot.sizeCap h) (hr : r ≤ Dot.sizeCap h) (hs : S ≤ Dot.sizeCap h) :
    ordinaryCost w h M r S ≤ Dot.factor h * (w+2)^2 := by
  have le := sampleCap_le w (by unfold Dot.sizeCap; omega : h ≤ Dot.sizeCap h) hm hr
  refine le_trans ?_ (ordinaryCap_le w (Dot.sizeCap h))
  unfold ordinaryCost ceCost sameCost scanCost tryCost negCost pcCost pcTestCost weightWordCost
    Dot.weightCost ordinaryCap branchCost slotCost shiftMatchCost copyDigitsCost matchCost
    Dot.multiplicityCost
  dsimp only
  gcongr

end HasseCounting.Stack.SampleSweep.SystemTables
