import MathProofs.DyadicRank.MomentStreamStamp

/-! One comparison, one carry update and two addressed transfers
per occurrence. Charge an address and two bits per probe. -/
noncomputable section
namespace DyadicRank.MomentStream
open Batch (bits lt_two_pow)
open MomentPacked (edit selfCode view)
open MomentPacked.Cursor (Meter columns readAt writeAt get_eq set_eq)
open MomentSep.Marks (same same_eq)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A : ℕ} {a : Bank} {x : Fin n} {xs : List (Fin n)} {s : Finset (Fin n)}

def price {α : Type} (A : ℕ) (u : Meter α) := u.2.1*(A+2)+u.2.2

def touch (A : ℕ) (x y : Fin n) (a : Bank) (c : ℕ) :=
  let t := readAt A 0 (bits n) y a
  let q := same (bits n) t.1.val x.val
  let b := writeAt A 0 y (selfCode x) a
  let d := Bits.adc (bits n) c 0 (if q.1 then 0 else 1)
  (b.1,d.1,price A t+price A b+q.2+d.2)

def touchCost (A h : ℕ) := 2*(h*(A+2)+columns A h h)+3*h

theorem touch_eq (ha : n*bits n < 2^A) (hs : Seen a x s) (y : Fin n) :
    touch A x y a s.card =
      (edit 0 y (selfCode x) a,(insert y s).card,touchCost A (bits n)) := by
  have hk : 0+n*bits n < 2^A := by simpa using ha
  have he := same_eq (view 0 n (bits n) a y).isLt (x.isLt.trans (lt_two_pow n))
  have hc := count_step hs y
  unfold label at hc
  simp only [touch,get_eq y a hk,set_eq y (selfCode x) a hk,he,decide_eq_true_eq,
    hc,price,touchCost]
  exact Prod.ext rfl (Prod.ext rfl (by dsimp only; ring))

end DyadicRank.MomentStream
