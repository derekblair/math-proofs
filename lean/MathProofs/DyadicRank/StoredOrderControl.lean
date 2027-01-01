import MathProofs.DyadicRank.StoredOrderScan

/-! A live counter names the last uncleared position. Its adder
subtracts one and gives the tag for the next visit by the final
carry. Testing an empty tag needs no further word subtraction. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Arena (Word narrow narrow_ok)
open Radix.PrimeTape (retreat retreat_zero retreat_succ)
open MomentStream (price)
open MomentPacked.Cursor (push)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {w : ℕ}

def counter (w : ℕ) : ℕ → Option (Word w)
  | 0 => none
  | m+1 => some (narrow w m)

theorem retreat_eq (x : Word w) : retreat x = (counter w x.val,w) := by
  cases h : x.val with
  | zero => exact retreat_zero x h
  | succ k => exact retreat_succ x k h

def remaining : Option (Word w) → ℕ
  | none => 0
  | some x => x.val+1

theorem remaining_eq (m : ℕ) (hm : m ≤ 2^w) : remaining (counter w m) = m := by
  cases m with
  | zero => rfl
  | succ m => rw [counter,remaining,narrow_ok _ _ (Nat.lt_of_succ_le hm)]

theorem smaller (x : Word w) : remaining (retreat x).1 < remaining (some x) := by
  rw [retreat_eq,remaining_eq _ x.isLt.le]
  exact Nat.lt_succ_self _

def clearWords (A k : ℕ) (c : Option (Word w)) (a : Bank) : Bank × ℕ :=
  match c with
  | none => (a,1)
  | some x =>
    let t := addAddr (addr A k) (addr A x.val)
    let z := push 1 t.1 off a
    let r := retreat x
    let b := clearWords A k r.1 z.1
    (b.1,t.2+price A z+r.2+2+b.2)
termination_by remaining c
decreasing_by exact smaller x

theorem clearWords_eq (A k m : ℕ) (hm : m ≤ 2^w) (a : Bank) :
    clearWords A k (counter w m) a = clear A k w m a := by
  induction m generalizing a with
  | zero => rw [counter,clearWords,clear]
  | succ m ih =>
    have h : m < 2^w := Nat.lt_of_succ_le hm
    rw [counter,clearWords,clear]
    simp only [retreat_eq,narrow_ok _ _ h,ih h.le]

end DyadicRank.StoredOrder
