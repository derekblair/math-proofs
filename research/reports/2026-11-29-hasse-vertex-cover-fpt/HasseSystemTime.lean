import HasseSystemOperands
import HasseWordBudget

/-! Only the parameter bounds the order in the exponential term of
the determinant routine. The counter and cleanup fit the same budget. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Routines CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def orderCap (h : ℕ) := HasseCounting.width (types (2*h)) (4*h+2)

theorem order_le {h M r n : ℕ} (hm : M ≤ 4*h+2) (hr : r ≤ types (2*h))
    (cols : Fin n ≃ Unknown (Alphabet r) (Fin M)) : n ≤ orderCap h := by
  have he := Fintype.card_congr cols
  rw [Fintype.card_fin,Fintype.card_prod,offsetLE_card,
    CoMoMRecursiveGeneric.cardAlphabet,Fintype.card_fin] at he
  rw [he]
  exact Nat.mul_le_mul hm ((Nat.choose_le_two_pow ..).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hr hm)))

def factor (h : ℕ) := 2^14 * (Points.expl (orderCap h) + (orderCap h+1)^2)

theorem factor_prim : Nat.Primrec factor := by
  have ident : Nat.Primrec (fun x => x) := Nat.Primrec.id
  unfold factor Points.expl orderCap HasseCounting.width types
  with_reducible repeat' first
    | exact Nat.Primrec.const _
    | exact ident
    | apply plus
    | apply HasseCounting.times
    | apply power

theorem factor_mono : Monotone factor := by
  intro i j le
  have ord : orderCap i ≤ orderCap j := by
    unfold orderCap HasseCounting.width types
    gcongr
  have ex := Points.expl_mono ord
  unfold factor
  gcongr

noncomputable def budget : LocalBudget := LocalBudget.quadratic factor factor_prim factor_mono

private theorem major (N w E : ℕ) :
    2^12*E*(w+2)^2 + 2^12*E*(w+2)^2 +
      (clearCost N w + (levelWordCost w w + positionCost w)) ≤
      2^14*(E+(N+1)^2)*(w+2)^2 := by
  unfold clearCost levelWordCost positionCost mulCost Mul.ticks
  poly_le

theorem finish_bound {h n w l : ℕ} (hn : n ≤ orderCap h) (hl : l ≤ w) :
    finishCost n w l ≤ factor h * (w+2)^2 := by
  have hd : Det.detCost n w ≤ 2^12*Points.expl (orderCap h)*(w+2)^2 := by
    refine (Points.bound_detCost' n w).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Points.expl_mono hn))
  refine le_trans ?_ (major (orderCap h) w (Points.expl (orderCap h)))
  unfold finishCost clearCost levelWordCost
  gcongr

end HasseCounting.Stack.SampleSweep.SystemTables
