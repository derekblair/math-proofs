import MathProofs.DyadicRank.StoredSourceImage

/-! Only the source bank and its record count are needed here.
One cursor serves both arrays. The target pass pays for its
own writes and cursor, so only the source read is added. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (Word)
open Batch (bits)
open Cache.Slots.Deferred (advance)
open Tape.Ram (addrBits halt framePort)
open StoredBatch.Packed (replace)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {b : ℕ}

def scan (I : Type) [Fintype I] (A k B l n : ℕ) (neg : Word b) (src : Bank) :
    ℕ → Word (bits n) → Bank → ℕ → Bank × ℕ
  | 0, _, d, c => (d,c)
  | fuel+1, i, d, c =>
    let u := get A k n (width (addrBits I)) i src
    match expand I neg u.1 with
    | none =>
      let r := replace B l n i (halt I b) d
      (r.1,c+framePort b (addrBits I) (bits n)+r.2+u.2)
    | some v =>
      let r := replace B l n i v d
      let e := advance (bits n) i.val 1
      let y := scan I A k B l n neg src fuel e.1 r.1
        (c+(framePort b (addrBits I) (bits n)+e.2+2)+r.2)
      (y.1,y.2+u.2)

end DyadicRank.StoredSource
