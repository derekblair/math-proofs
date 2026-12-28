import MathProofs.DyadicRank.MomentPackedAddrCursor

/-! Low bits travel first. The second and third results count probes
and address columns. Every bank index comes from a cursor word. -/
noncomputable section
namespace DyadicRank.MomentPacked.Cursor
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank load store)
variable {A k w : ℕ}

def pull : (w : ℕ) → Option (Word A) → Bank → Word w × ℕ × ℕ
  | 0, _, _ => (narrow 0 0,0,0)
  | w+1, c, a =>
    let u := a[index c]?.getD (narrow 1 0)
    let t := step c
    let z := pull w t.1 a
    (concatWord z.1 u,z.2.1+1,z.2.2+t.2)

def push : (w : ℕ) → Option (Word A) → Word w → Bank → Bank × ℕ × ℕ
  | 0, _, _, a => (a,0,0)
  | w+1, c, v, a =>
    let p := splitWord w 1 v
    let t := step c
    let z := push w t.1 p.1 (a.setIfInBounds (index c) p.2)
    (z.1,z.2.1+1,z.2.2+t.2)

theorem pull_eq (a : Bank) (hk : k+w < 2^A) :
    pull w (addr A k) a = (load w k a,w,w*A) := by
  induction w generalizing k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ w ih =>
    simp only [pull,step_eq,index_eq (show k < 2^A by omega),
      ih (k := k+1) (by omega),Nat.succ_mul] <;> rfl

theorem push_eq (v : Word w) (a : Bank) (hk : k+w < 2^A) :
    push w (addr A k) v a = (store k v a,w,w*A) := by
  induction w generalizing a k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ w ih =>
    simp only [push,step_eq,index_eq (show k < 2^A by omega),
      ih (k := k+1) _ _ (by omega),Nat.succ_mul] <;> rfl

end DyadicRank.MomentPacked.Cursor
