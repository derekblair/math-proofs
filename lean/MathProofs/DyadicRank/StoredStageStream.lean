import MathProofs.DyadicRank.StoredBatchAccess

/-! A single forward scan of a supplied instruction list. Each
gate uses one transfer, one guarded write to the final record bank,
two control units and a cursor increment. Emit the stop in place. -/
noncomputable section
namespace DyadicRank.StoredStage
open Arena (Word)
open Batch (bits)
open Cache.Slots.Deferred (advance)
open Tape (Code)
open Tape.Ram (addrBits framePort instruction halt Record Store)
open MomentPacked.Cursor (fill set_eq)
open StoredBatch.Packed (access replace guard_eq stride source encode stop)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {A k n b : ℕ}

def stream (A k n : ℕ) (neg : Word b) :
    Code I → Word (bits n) → Bank → ℕ → Bank × ℕ
  | [], i, a, c =>
    let r := replace A k n i (halt I b) a
    (r.1,c+framePort b (addrBits I) (bits n)+r.2)
  | (j,g)::ps, i, a, c =>
    let r := replace A k n i (instruction neg j g) a
    let e := advance (bits n) i.val 1
    stream A k n neg ps e.1 r.1 (c+(framePort b (addrBits I) (bits n)+e.2+2)+r.2)

def prefixBank (A k n : ℕ) (m : Store I b) (a : Bank) (j : ℕ) :=
  (fill A k (source n m) a j).1

theorem extend (ha : stop k n (stride b (addrBits I)) < 2^A)
    (m : Store I b) (a : Bank) (i : Word (bits n)) (hi : i.val < n)
    (v : Record I b) (hv : m[i.val]? = some v) :
    replace A k n i v (prefixBank A k n m a i.val) =
      (prefixBank A k n m a (i.val+1),access A n (stride b (addrBits I))) := by
  have hs : k+n*stride b (addrBits I) < 2^A := ha
  have he : source n m ⟨i.val,hi⟩ = encode v := by
    simp only [source,hv,Option.getD_some]
  simp only [replace,guard_eq,MomentLink.pointer,dite_eq_left hi,prefixBank,fill,MomentPacked.Cursor.bind,he,
    set_eq _ _ _ hs]
  rfl

end DyadicRank.StoredStage
