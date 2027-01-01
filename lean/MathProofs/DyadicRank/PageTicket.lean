import MathProofs.DyadicRank.PageWords
import MathProofs.DyadicRank.BitmapRates

/-! Bit layouts of the slot and its component fields. A separate
presence bit distinguishes a vacant page from a live empty query. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow)
open Radix.PrimeTape (concatWord splitWord split_concat)
open Reservation (Lengths)
open Packed (headWidth dataWidth)
variable {n : ℕ}

def pairBits (n : ℕ) := headWidth n + dataWidth n

def encodePair (x : Lengths n) : Word (pairBits n) := concatWord x.heads x.data

def decodePair (n : ℕ) (z : Word (pairBits n)) : Lengths n :=
  let x := splitWord (headWidth n) (dataWidth n) z
  ⟨x.1,x.2⟩

theorem decodePair_encode (x : Lengths n) : decodePair n (encodePair x) = x := by
  simp only [decodePair,encodePair,split_concat]

def recordBits (n : ℕ) := pairBits n + pairBits n + pairBits n + Forward.width n

def encodeTicket (t : Ticket n) : Word (recordBits n) :=
  concatWord (concatWord (concatWord (encodePair t.base) (encodePair t.stop))
    (encodePair t.count)) t.peak

def decodeTicket (n : ℕ) (z : Word (recordBits n)) : Ticket n :=
  let k := pairBits n
  let a := splitWord (k+k+k) (Forward.width n) z
  let b := splitWord (k+k) k a.1
  let c := splitWord k k b.1
  ⟨decodePair n c.1,decodePair n c.2,decodePair n b.2,a.2⟩

theorem decodeTicket_encode (t : Ticket n) : decodeTicket n (encodeTicket t) = t := by
  simp only [decodeTicket,encodeTicket,split_concat,decodePair_encode]

def encodeSlot : Option (Ticket n) → Word (1 + recordBits n)
  | none => concatWord (narrow 1 0) (narrow (recordBits n) 0)
  | some t => concatWord (narrow 1 1) (encodeTicket t)

def decodeSlot (n : ℕ) (z : Word (1 + recordBits n)) : Option (Ticket n) :=
  let x := splitWord 1 (recordBits n) z
  if x.1.val = 1 then some (decodeTicket n x.2) else none

theorem decodeSlot_encode (x : Option (Ticket n)) : decodeSlot n (encodeSlot x) = x := by
  cases x with
  | none => simp only [decodeSlot,encodeSlot,split_concat,show (narrow 1 0).val = 0 by rfl,
      ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
  | some t => simp only [decodeSlot,encodeSlot,split_concat,
      ite_eq_left (show (narrow 1 1).val = 1 by rfl),decodeTicket_encode]

theorem slot_width (n : ℕ) : 1 + recordBits n = ticketBits n := by
  unfold recordBits pairBits ticketBits
  ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
