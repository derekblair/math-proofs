import MathProofs.DyadicRank.ReservationLoad
import MathProofs.DyadicRank.PackedSweep

/-! Stop the prime reader at the committed header count. Changing
the spare words or either bank size has no effect on the pass. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Packed (Table directory_length)
open Template (Block)
open Route (Input)
variable {n p : ℕ} {N : Input n} {a : Banks n} {w : Writer n} {js : List (Job n)}

def table (w : Writer n) : Table n := ⟨w.heads.data,w.data.data⟩

def read (w : Writer n) (b : ℕ) (code : List (Block p)) : PairSweep n p b :=
  Packed.passTo b code (table w) w.heads.pos (w.heads.pos.val+1)

theorem read_eq (h : Written a w js) {v : Table n} (hv : Packed.Holds v js) (b : ℕ) :
    read (p := p) w b = fun code => Packed.pass b code v :=
  Packed.passTo_eq (p := p) (js := js) (table w) w.heads.pos h.heads.segment h.data.segment
    (h.heads.cursor.trans (directory_length 0 js)) hv b

/-- The one peak addition per job is billed in extra. -/
def packingLengths (k : Lengths n) :=
  1 + k.data.val * Packed.imageRate n 0 + k.heads.val * Packed.jobRate n (Forward.width n)

theorem packingLengths_eq (N : Input n) (p : ℕ) (k : Lengths n)
    (he : k.heads.val = (eligible N p).card) (hu : k.data.val = Packed.imageCount N p) :
    packingLengths k + credit N p = (Forward.load N p).1.fee := by
  rw [packingLengths,he,hu,(Forward.loaded N p).2.2.1]
  unfold credit Packed.packCost Packed.imageRate
  ring

def packing (w : Writer n) := packingLengths (n := n) ⟨w.heads.pos,w.data.pos⟩

theorem packing_eq (ha : Enough a N p) :
    packing (output a N p) + credit N p = (Forward.load N p).1.fee := by
  obtain ⟨he,hu⟩ := (output_spec ha).lengths
  exact packingLengths_eq N p ⟨(output a N p).heads.pos,(output a N p).data.pos⟩ he hu

end DyadicRank.Sieve.Pinned.Discovery.Reservation
