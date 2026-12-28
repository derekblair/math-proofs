import MathProofs.DyadicRank.StoredSourcePort

/-! Forward emission into a dirty source bank. The output cursor
advances past the last word, which always carries the stop tag.
The writer consumes a stream of already numbered gates. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits)
open Cache.Slots.Deferred (advance)
open Tape (Code)
open Tape.Ram (addrBits)
open MomentPacked (view)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {w : ℕ}

def Holds (k n : ℕ) (d : Bank) (i : ℕ) (v : Word w) :=
  ∀ hi : i < n, view k n w d ⟨i,hi⟩ = v

def Saved (k n : ℕ) (d : Bank) : ℕ → Code I → Prop
  | i, [] => Holds k n d i (endWord (addrBits I))
  | i, (j,g)::ps => Holds k n d i (encode j g) ∧ Saved k n d (i+1) ps

def push (A k n : ℕ) (i : Word (bits n)) (v : Word w) (d : Bank) :=
  let u := put A k n i v d
  let e := advance (bits n) i.val 1
  (u.1,e.1,u.2+e.2+2)

def save (A k n : ℕ) : Code I → Word (bits n) → Bank → Bank × ℕ
  | [], i, d =>
    let u := push A k n i (endWord (addrBits I)) d
    (u.1,u.2.2)
  | (j,g)::ps, i, d =>
    let u := push A k n i (encode j g) d
    let r := save A k n ps u.2.1 u.1
    (r.1,u.2.2+r.2)

def writeFee (A n w : ℕ) := unitFee A n w+bits n+2

end DyadicRank.StoredSource
