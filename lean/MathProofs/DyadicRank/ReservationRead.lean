import MathProofs.DyadicRank.ReservationLoad
import MathProofs.DyadicRank.PackedSweep

/-! Stop the prime reader at the committed header count. Changing
the spare words or either bank size has no effect on the pass. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Reservation
open Arena (narrow narrow_ok)
open Packed (Table headWidth dataWidth directory_length)
open Tape.Ram (beginRun prepareMinus)
open Template (Block)
open Route (Input)
variable {n p : ℕ} {N : Input n} {a : Banks n} {w : Writer n} {js : List (Job n)}

def table (w : Writer n) : Table n := ⟨w.heads.data,w.data.data⟩

def read (w : Writer n) (b : ℕ) (code : List (Block p)) : PairSweep n p b :=
  Packed.passTo b code (table w) w.heads.pos (w.heads.pos.val+1)

theorem read_eq (h : Written a w js) {v : Table n} (hv : Packed.Holds v js) (b : ℕ) :
    read (p := p) w b = fun code => Packed.pass b code v := by
  funext code q x m
  have hz := narrow_ok (headWidth n) 0 (by positivity)
  have hd := narrow_ok (dataWidth n) 0 (by positivity)
  have he := h.heads.cursor.trans (directory_length 0 js)
  change read w b code q x m = Packed.pass b code v q x m
  rw [Packed.pass_eq hv]
  exact Packed.walk_spec q (stackWidth n p) (prepareMinus b q).1 code (table w)
    w.heads.pos js (w.heads.pos.val+1) (narrow _ 0) (narrow _ 0)
    (beginRun x m) (prepareMinus b q).2
    (by rw [hz,hd]; exact h.heads.segment) (by rw [hd]; exact h.data.segment)
    (by rw [hz,zero_add,he]) (by rw [he]; exact Nat.lt_succ_self _)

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
