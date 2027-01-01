import MathProofs.DyadicRank.ElasticBits

/-! Extend by exactly one slot on exhaustion. Array pushes count
new bits only. No assumption on the cost of moving old storage. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Arena (narrow)
open Slab (Bank load)
open Radix.PrimeTape (concatWord)
variable {w i : ℕ} {a : Bank} {s : Store w}

def pad (a : Bank) : ℕ → Bank
  | 0 => a
  | k+1 => (pad a k).push (narrow 1 0)

theorem pad_size (a : Bank) (k : ℕ) : (pad a k).size = a.size+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,Array.size_push,ih,Nat.add_assoc]

theorem pad_old (k : ℕ) (hi : i < a.size) : (pad a k)[i]? = a[i]? := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : i ≠ (pad a k).size := by rw [pad_size]; omega
    simpa [pad,Array.getElem?_push,hn] using ih

theorem pad_read (k : ℕ) (hi : i+w ≤ a.size) : load w i (pad a k) = load w i a := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    change concatWord (load w (i+1) (pad a k)) ((pad a k)[i]?.getD (narrow 1 0)) =
      concatWord (load w (i+1) a) (a[i]?.getD (narrow 1 0))
    rw [ih (i := i+1) (by omega),pad_old k (by omega : i < a.size)]

def Store.grow (s : Store w) : Store w := ⟨s.count+1,pad s.bits (w+1)⟩

theorem grow_fits (h : s.Fits) : s.grow.Fits := by
  change (pad s.bits (w+1)).size = (s.count+1)*(w+1)
  rw [pad_size,Nat.succ_mul]
  exact congrArg (· + (w+1)) h

theorem grow_away (h : s.Fits) (hn : i ≠ s.count) : s.grow.read i = s.read i := by
  by_cases hi : i < s.count
  · have hu := (separated w hi).trans_eq (show s.bits.size = start w s.count from h).symm
    have hl : start w i+1 ≤ s.bits.size := by omega
    have hj : i < s.grow.count := Nat.lt_succ_of_lt hi
    rw [Store.read,Store.read,ite_eq_left hj,ite_eq_left hi]
    exact view_eq (pad_read (w+1) hl) (pad_read (w+1) hu)
  · have hj : ¬ i < s.grow.count := by change ¬ i < s.count+1; omega
    rw [Store.read,Store.read,ite_eq_right hj,ite_eq_right hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
