import MathProofs.DyadicRank.SlabBoot

/-! Count only the writes to the supplied bank. Creating the
temporary source store has the separate startup schedule. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {α : Type} {w n m k : ℕ}

def meterCopy (k : ℕ) (f : α → Word w) (xs : Array α) (a : Bank) : ℕ → Bank × ℕ
  | 0 => (a,0)
  | j+1 =>
    let b := meterCopy k f xs a j
    let t := put w (k+j*w) (cell f xs j) b.1
    (t.1,b.2+t.2)

theorem meterCopy_eq (f : α → Word w) (xs : Array α) (a : Bank) (j : ℕ) :
    meterCopy k f xs a j = (copy k f xs a j,j*w) := by
  induction j with
  | zero => simp [meterCopy,copy]
  | succ j ih =>
    simp only [meterCopy,ih,put_probes,copy,Nat.succ_mul,store]

def meterPlace (k : ℕ) (a : Bank) (r : PageStore n m) :=
  let b := meterCopy k id r.words a m
  let c := meterCopy (idsAt n m k) (indexCode m).write r.ids b.1 m
  let t := put (cursorWidth m) (topAt n m k) r.cursor c.1
  (t.1,b.2+c.2+t.2)

theorem meterPlace_eq (k : ℕ) (a : Bank) (r : PageStore n m) :
    meterPlace k a r = (place k a r,m*(pageBits n + cursorWidth m) + cursorWidth m) := by
  simp only [meterPlace,meterCopy_eq,put_probes]
  apply Prod.ext
  · rfl
  · change m*pageWidth n + m*cursorWidth m + cursorWidth m = _
    rw [pageWidth_eq,Nat.mul_add]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
