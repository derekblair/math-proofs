import MathProofs.DyadicRank.MomentScaleOpening

/-! Bound the framed product, including its addresses, by one
coefficient per host row. Retain the original operand bit length. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse

def weightRow (n d : ℕ) := d*Nat.clog 2 (limit (Fin n))+6

theorem weight_rows (n d : ℕ) (hd : d = Nat.clog 2 n) :
    panelWeight n d n ≤ (n+1)*weightRow n d := by
  have hs : 2^d ≤ 2*(n+1) := by rw [hd]; exact side_bound n
  have hw := Nat.mul_le_mul_left (d*Nat.clog 2 (limit (Fin n))) (Nat.le_succ n)
  unfold panelWeight
  refine (Nat.sub_le _ _).trans ((Nat.add_le_add hw (Nat.mul_le_mul_left 3 hs)).trans_eq ?_)
  unfold weightRow
  rw [Nat.succ_eq_add_one]
  ring

def productRow (n A d : ℕ) :=
  let b := Nat.clog 2 (panelWeight n d n)
  3*d*(5200*weightRow n d*(b+2)^2) + ((4*d+1)*weightRow n d + A*20) + 4

theorem product_rows (n A d : ℕ) (hd : d = Nat.clog 2 n) :
    productFee n A d n ≤ (n+1)*productRow n A d := by
  let W := panelWeight n d n
  have hs : 2^d ≤ 2*(n+1) := by rw [hd]; exact side_bound n
  have hw := weight_rows n d hd
  have hf := Nat.mul_le_mul_right ((Nat.clog 2 W+2)^2) (Nat.mul_le_mul_left 5200 hw)
  have ha := Nat.mul_le_mul_left A (Nat.mul_le_mul_left 10 hs)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (3*d) hf)
    (Nat.add_le_add (Nat.mul_le_mul_left (4*d+1) hw) ha))
    (Nat.mul_le_mul_left 2 hs)).trans_eq ?_
  dsimp only [productRow,W]
  ring

end DyadicRank.Cache.Slots.Deferred.Direct
