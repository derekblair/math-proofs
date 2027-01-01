import MathProofs.DyadicRank.DestinationSweep
import MathProofs.DyadicRank.PackedSweep

/-! No trimming pass. The number of committed headers stops the
scan. The image ranges end at the absolute addresses in those
headers, irrespective of either allocated size. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Packed (Table directory_length)
open Template (Block)
variable {n p : ℕ} {w : Writer n} {js : List (Job n)}

def table (w : Writer n) : Table n :=
  ⟨w.heads.block.data,w.data.block.data⟩

def read (w : Writer n) (b : ℕ) (code : List (Block p)) : PairSweep n p b :=
  Packed.passTo b code (table w) w.heads.pos (w.heads.pos.val+1)

theorem read_eq (h : Written w js) {a : Table n} (ha : Packed.Holds a js) (b : ℕ) :
    read (p := p) w b = fun code => Packed.pass b code a :=
  Packed.passTo_eq (p := p) (js := js) (table w) w.heads.pos h.heads.segment h.data.segment
    (h.heads.cursor.trans (directory_length 0 js)) ha b

end DyadicRank.Sieve.Pinned.Discovery.Destination
