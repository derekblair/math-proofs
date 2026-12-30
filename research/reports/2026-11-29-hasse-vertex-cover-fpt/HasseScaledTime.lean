import HasseScaledRow

/-! The rank may be exponential in the dimension. It contributes only
to the parameter factor. Neither index depends on the bit width. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def sampleCap (w T : ℕ) :=
  2^11*(T+2)^2*(T+1)^2*(T+1)*(w+2)^2 + (2^8*(T+1)^2*(T+1)^2*(w+2)^2 +
    (7*(w+1)+7+mulCost (w+1) + (8*(w+1)+8)))

theorem sampleCap_le {h M r T : ℕ} (w : ℕ) (hh : h ≤ T) (hm : M ≤ T) (hr : r ≤ T) :
    Dot.entryCost w h M r ≤ sampleCap w T := by
  have ha : Layout.acceptCost w h M r ≤ 2^11*(T+2)^2*(T+1)^2*(T+1)*(w+2)^2 :=
    (Points.bound_acceptCost w h M r).trans (by gcongr)
  have hb : Layout.powCost w M r ≤ 2^8*(T+1)^2*(T+1)^2*(w+2)^2 :=
    (Points.bound_powCost w M r).trans (by gcongr)
  exact Nat.add_le_add ha (Nat.add_le_add hb le_rfl)

private def restCost (w T : ℕ) :=
  2*(w+1)+2 + (branchCost T + ((T+1+(T+1) + (sampleCap w T + (T+1+(T+1))) +
    levelProductCost w) + (8*(w+1)+8) + (diffCost T T w + Dot.productCost (w+1))) +
    (2*(w+1)+2))

private theorem rest_le (w T : ℕ) : restCost w T ≤ Dot.cap w T := by
  unfold restCost branchCost sampleCap levelProductCost levelWordCost diffCost
    Dot.multiplicityCost targetCost readCost Dot.productCost mulCost Mul.ticks Dot.cap
  poly_le

private theorem extra_le (M r w : ℕ) : extraCost M r (w+1) ≤ extraCost M r 1 * (w+2)^2 := by
  unfold extraCost Layout.mulUCost readCost
  dsimp only
  generalize rankCost M r = c
  generalize (M+1)^r = L
  poly_le'

def scaledFactor (h : ℕ) := extraCost (Dot.sizeCap h) (Dot.sizeCap h) 1 + Dot.factor h

theorem scaledFactor_prim : Nat.Primrec scaledFactor := by
  unfold scaledFactor
  refine plus ?_ Dot.factor_prim
  unfold extraCost rankCost offsetScanCost digitCost testCost Layout.mulUCost readCost
    Dot.sizeCap types
  dsimp only
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem extra_mono {M r T : ℕ} (hm : M ≤ T) (hr : r ≤ T) :
    extraCost M r 1 ≤ extraCost T T 1 := by
  unfold extraCost rankCost offsetScanCost digitCost testCost Layout.mulUCost readCost
  dsimp only
  gcongr <;> omega

theorem scaledFactor_mono : Monotone scaledFactor := by
  intro i j le
  have h : Dot.sizeCap i ≤ Dot.sizeCap j := by unfold Dot.sizeCap types; gcongr
  exact Nat.add_le_add (extra_mono h h) (by unfold Dot.factor; gcongr)

noncomputable def scaledBudget : LocalBudget :=
  LocalBudget.quadratic scaledFactor scaledFactor_prim scaledFactor_mono

theorem scaled_bound {h M r : ℕ} (w : ℕ) (hm : M ≤ Dot.sizeCap h) (hr : r ≤ Dot.sizeCap h) :
    scaledCost w h M r ≤ scaledFactor h * (w+2)^2 := by
  have hs := sampleCap_le w (by unfold Dot.sizeCap; omega : h ≤ Dot.sizeCap h) hm hr
  have ex := (extra_le M r w).trans (Nat.mul_le_mul_right _ (extra_mono hm hr))
  have diff : diffCost M r w ≤ diffCost (Dot.sizeCap h) (Dot.sizeCap h) w := by
    unfold diffCost Dot.multiplicityCost targetCost readCost
    gcongr
  have rest : restCost w (Dot.sizeCap h) ≤ Dot.factor h * (w+2)^2 :=
    rest_le w (Dot.sizeCap h)
  have branch : branchCost M ≤ branchCost (Dot.sizeCap h) := by unfold branchCost; gcongr
  rw [scaledFactor,Nat.add_mul]
  refine le_trans ?_ (Nat.add_le_add ex rest)
  unfold scaledCost termCost activeCost restCost
  omega

end HasseCounting.Stack.SampleSweep.SystemTables
