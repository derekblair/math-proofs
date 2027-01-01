import MathProofs.DyadicRank.StoredRamStack
import MathProofs.DyadicRank.MomentStreamInput

/-! Put the low word of an instruction or adjoint frame at the
smallest bit address. Fields are juxtaposed without padding. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (Word)
open Tape.Ram (Record Store addrBits frameBits)
open Radix.PrimeTape (concatWord splitWord split_concat)
open MomentPacked (view)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {b : ℕ}

def stride (b a : ℕ) := 2+a+a+a+b+b

theorem stride_eq (b a : ℕ) : stride b a = frameBits b a := by
  unfold stride frameBits
  ring

def encode (v : Record I b) : Word (stride b (addrBits I)) :=
  concatWord (concatWord (concatWord (concatWord (concatWord
    v.tag v.dest) v.left) v.right) v.fst) v.snd

def decode (I : Type) [Fintype I] (b : ℕ) (z : Word (stride b (addrBits I))) : Record I b :=
  let a := addrBits I
  let t := splitWord (2+a+a+a+b) b z
  let s := splitWord (2+a+a+a) b t.1
  let r := splitWord (2+a+a) a s.1
  let l := splitWord (2+a) a r.1
  let d := splitWord 2 a l.1
  ⟨d.1,d.2,l.2,r.2,s.2,t.2⟩

theorem readback (v : Record I b) : decode I b (encode v) = v := by
  cases v
  simp only [decode,encode,split_concat]

def stop (k n w : ℕ) := k+n*w

/-- Decode only the n available positions. The remaining bits are
owned by the caller, including any nonzero prefix before k. -/
structure Image (k n : ℕ) (d : Bank) (m : Store I b) : Prop where
  size : m.size = n
  room : stop k n (stride b (addrBits I)) ≤ d.size
  atSlot : ∀ i : Fin n, m[i.val]? =
    some (decode I b (view k n (stride b (addrBits I)) d i))

end DyadicRank.StoredBatch.Packed
