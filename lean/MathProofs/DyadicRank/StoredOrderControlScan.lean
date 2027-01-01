import MathProofs.DyadicRank.StoredOrderControl

/-! Use the same initial counter twice. Testing a repeated key still
decrements the counter and overwrites its bit. A short list terminates
with no adder charge for the positions that were never visited. -/
noncomputable section
namespace DyadicRank.StoredOrder
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
open Radix.PrimeTape (retreat)
open MomentStream (price)
open MomentPacked.Cursor (pull push)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr addAddr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {A k n : ℕ} {a : Bank}

def scanWords (A k : ℕ) :
    Option (Word (bits n)) → List (Fin n) → Bool → Bank → Bool × Bank × ℕ
  | none, xs, ok, a => (ok && xs.isEmpty,a,2)
  | some _, [], _, a => (false,a,2)
  | some c, x::xs, ok, a =>
    let t := addAddr (addr A k) (addr A x.val)
    let u := pull 1 t.1 a
    let z := push 1 t.1 onBit a
    let r := retreat c
    let b := scanWords A k r.1 xs (ok && decide (u.1 = off)) z.1
    (b.1,b.2.1,t.2+price A u+price A z+r.2+4+b.2.2)

theorem scanWords_eq (A k m : ℕ) (hm : m ≤ 2^bits n) (xs : List (Fin n)) (ok : Bool)
    (a : Bank) : scanWords A k (counter (bits n) m) xs ok a = scan A k m xs ok a := by
  induction m generalizing xs ok a with
  | zero => rw [counter,scanWords,scan]
  | succ m ih =>
    have h : m < 2^bits n := Nat.lt_of_succ_le hm
    cases xs with
    | nil => rw [counter,scanWords,scan]
    | cons x xs =>
      rw [counter,scanWords,scan]
      simp only [mark,retreat_eq,narrow_ok _ _ h,ih h.le]

def passes (A k : ℕ) (c : Option (Word (bits n))) (xs : List (Fin n)) (a : Bank) :=
  let z := clearWords A k c a
  let t := scanWords A k c xs true z.1
  (t.1,t.2.1,z.2+t.2.2)

def validateWords (A k : ℕ) (xs : List (Fin n)) (a : Bank) :=
  passes A k (counter (bits n) n) xs a

theorem validateWords_eq (A k : ℕ) (xs : List (Fin n)) (a : Bank) :
    validateWords A k xs a = validate A k xs a := by
  simp only [validateWords,passes,clearWords_eq _ _ _ (lt_two_pow n).le,
    scanWords_eq _ _ _ (lt_two_pow n).le,validate]

theorem validateWords_spec (xs : List (Fin n)) (hd : k+n ≤ a.size) (ha : k+n < 2^A) :
    let z := validateWords A k xs a
    (z.1 = true ↔ xs.length = n ∧ xs.Nodup) ∧ Window k (k+n) a z.2.1 ∧
      z.2.2 = cost A n xs.length := by
  rw [validateWords_eq]
  exact validate_spec xs hd ha

/-- When given the count itself, construct the initial tag and index
with one additional adder. The scan reuses the original seed. -/
def fromCount (A k : ℕ) (m : Word (bits n)) (xs : List (Fin n)) (a : Bank) :=
  let c := retreat m
  let z := passes A k c.1 xs a
  (z.1,z.2.1,c.2+z.2.2)

theorem fromCount_eq (A k : ℕ) (m : Word (bits n)) (hm : m.val = n) (xs : List (Fin n))
    (a : Bank) :
    let z := validate A k xs a
    fromCount A k m xs a = (z.1,z.2.1,bits n+z.2.2) := by
  rw [← validateWords_eq]
  simp only [fromCount,retreat_eq,hm,validateWords]

end DyadicRank.StoredOrder
