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
def packing (w : Writer n) :=
  1 + w.data.pos.val * Packed.imageRate n 0 + w.heads.pos.val * Packed.jobRate n (Forward.width n)

theorem packing_eq (ha : Enough a N p) :
    packing (output a N p) + credit N p = (Forward.load N p).1.fee := by
  obtain ⟨he,hu⟩ := (output_spec ha).lengths
  rw [packing,he,hu,(Forward.loaded N p).2.2.1]
  unfold credit Packed.packCost Packed.imageRate
  ring

end DyadicRank.Sieve.Pinned.Discovery.Reservation
