import MathProofs.DyadicRank.PageTicket
import MathProofs.DyadicRank.PageInit

/-! All five arrays of a page in one word. Include unused payload
cells so that arbitrary data left by a release also round-trip. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow narrow_ok)
open Radix.PrimeTape (concatWord splitWord split_concat)
open Cache.Slots.Deferred (cursorWidth)
open Packed (HeadCell fields headBits vertex_fit)
variable {n : ℕ} {a : Heap n}

def headerCode (n : ℕ) : CellCode (HeadCell n) (headBits n) where
  write x := x.val
  read z := if h : (fields n z).1 < n ∧ (fields n z).2.1 < n then some ⟨z,h⟩ else none
  law x := by rw [dite_eq_left x.property]

def indexCode (n : ℕ) : CellCode (Fin n) (cursorWidth n) where
  write i := narrow _ i.val
  read z := if h : z.val < n then some ⟨z.val,h⟩ else none
  law i := by
    have he := narrow_ok (cursorWidth n) i.val (i.isLt.trans (vertex_fit n))
    have hi := he.trans_lt i.isLt
    rw [dite_eq_left hi]
    exact congrArg some (Fin.ext he)

def flagCode : CellCode Bool 1 where
  write x := if x then narrow 1 1 else narrow 1 0
  read z := some (decide (z.val = 1))
  law x := by cases x <;> rfl

def slotCode (n : ℕ) : CellCode (Option (Ticket n)) (1 + recordBits n) :=
  ⟨encodeSlot,fun z => some (decodeSlot n z),fun x => congrArg some (decodeSlot_encode x)⟩

def payloadWidth (n : ℕ) := headBits n * (n*n) + cursorWidth n * (n*n*n)
def flagsWidth (n : ℕ) := 1*(n*n) + 1*(n*n*n)
def pageWidth (n : ℕ) := payloadWidth n + flagsWidth n + (1 + recordBits n)*1

def encodePage (a : Heap n) : Word (pageWidth n) :=
  let l := concatWord ((headerCode n).pack (n*n) a.mem.headers)
    ((indexCode n).pack (n*n*n) a.mem.images)
  let r := concatWord (flagCode.pack (n*n) a.heads) (flagCode.pack (n*n*n) a.data)
  concatWord (concatWord l r) ((slotCode n).pack 1 a.book)

def decodePage (n : ℕ) (z : Word (pageWidth n)) : Heap n :=
  let u := splitWord (payloadWidth n + flagsWidth n) ((1 + recordBits n)*1) z
  let v := splitWord (payloadWidth n) (flagsWidth n) u.1
  let l := splitWord (headBits n * (n*n)) (cursorWidth n * (n*n*n)) v.1
  let r := splitWord (1*(n*n)) (1*(n*n*n)) v.2
  ⟨⟨(headerCode n).unpack (n*n) l.1,(indexCode n).unpack (n*n*n) l.2⟩,
    flagCode.unpack (n*n) r.1,flagCode.unpack (n*n*n) r.2,(slotCode n).unpack 1 u.2⟩

theorem pageWidth_eq (n : ℕ) : pageWidth n = pageBits n := by
  rw [pageWidth,slot_width]
  unfold payloadWidth flagsWidth pageBits headBits Packed.dataWidth
  ring

theorem decodePage_encode (h : PageReady a) : decodePage n (encodePage a) = a := by
  have hl : a.heads.size = n*n := by simpa [universal,Plan.H,capacity] using h.heads
  have hr : a.data.size = n*n*n := by simpa [universal,Plan.A,capacity] using h.data
  have hs : a.book.size = 1 := h.slots
  simp only [decodePage,encodePage,payloadWidth,flagsWidth,split_concat,
    (headerCode n).roundtrip _ (h.valid.left.symm.trans hl),
    (indexCode n).roundtrip _ (h.valid.right.symm.trans hr),
    flagCode.roundtrip _ hl,flagCode.roundtrip _ hr,(slotCode n).roundtrip _ hs]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
