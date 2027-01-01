import MathProofs.DyadicRank.MomentPackedAddrScan

/-! For each vertex, read the tag and the current entry of its bin,
then recompute the bin address for the write. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (narrow)
open Batch (bits)
open MomentLink (pointer)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n A k l w : ℕ}

def increment (A k l w : ℕ) (v : Fin n → ℕ) (a : Bank) (x : Fin n) :=
  bind (readAt A k (bits n) x a) fun t =>
    let i := (pointer n t).getD x
    bind (readAt A l w i a) fun y =>
      writeAt A l i (narrow w (Bits.adc w y.val (v x) 0).1) a

theorem increment_bill (hk : k+n*bits n < 2^A) (hl : l+n*w < 2^A)
    (hw : bits n ≤ w) (v : Fin n → ℕ) (u : Work) (x : Fin n) :
    Bill A (increment A k l w v u.1 x) (bump k l w v u x).1 (bits n+2*w) := by
  rw [two_mul]
  unfold increment
  apply Bill.next (read_bill hk le_rfl x u.1)
  apply Bill.next (read_bill hl hw _ _)
  exact write_bill hl hw _ _ _

def increments (A k l w : ℕ) (v : Fin n → ℕ) : Bank → List (Fin n) → Meter Bank
  | a, [] => (a,0,0)
  | a, x :: xs => bind (increment A k l w v a x) fun b => increments A k l w v b xs

theorem increments_bill (hk : k+n*bits n < 2^A) (hl : l+n*w < 2^A)
    (hw : bits n ≤ w) (v : Fin n → ℕ) (u : Work) (xs : List (Fin n)) :
    Bill A (increments A k l w v u.1 xs) (xs.foldl (bump k l w v) u).1
      (xs.length*(bits n+2*w)) := by
  induction xs generalizing u with
  | nil => simp only [List.length_nil,Nat.zero_mul]; exact free A u.1
  | cons x xs ih =>
    rw [increments,List.foldl_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
    apply Bill.next (increment_bill hk hl hw v u x)
    exact ih (bump k l w v u x)

def accumulate (A k l w : ℕ) (v : Fin n → ℕ) (a : Bank) :=
  bind (fill A l (MomentScatter.zero n w).1 a n) fun b =>
    increments A k l w v b (List.finRange n)

theorem accumulate_bill (hk : k+n*bits n < 2^A) (hl : l+n*w < 2^A)
    (hw : bits n ≤ w) (v : Fin n → ℕ) (a : Bank) :
    Bill A (accumulate A k l w v a) (scatter k l w v a).1 (n*(bits n+3*w)) := by
  let t := seed l (MomentScatter.zero n w).1 a
  have h := increments_bill hk hl hw v (t.1,t.2,0) (List.finRange n)
  rw [List.length_finRange] at h
  refine Bill.cost (c := n*w+n*(bits n+2*w)) ?_ (by ring)
  unfold accumulate
  apply Bill.next (seed_bill hl hw _ _)
  exact h

end DyadicRank.MomentPacked.Cursor
