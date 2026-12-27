import MathProofs.DyadicRank.DestinationSweep
import MathProofs.DyadicRank.PackedSweep

/-! No trimming pass. The number of committed headers stops the
scan. The image ranges end at the absolute addresses in those
headers, irrespective of either allocated size. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (narrow narrow_ok)
open Packed (Table headWidth dataWidth directory_length)
open Tape.Ram (beginRun prepareMinus)
open Template (Block)
variable {n p : ℕ} {w : Writer n} {js : List (Job n)}

def table (w : Writer n) : Table n :=
  ⟨w.heads.block.data,w.data.block.data⟩

def read (w : Writer n) (b : ℕ) (code : List (Block p)) : PairSweep n p b :=
  Packed.passTo b code (table w) w.heads.pos (w.heads.pos.val+1)

theorem read_eq (h : Written w js) {a : Table n} (ha : Packed.Holds a js) (b : ℕ) :
    read (p := p) w b = fun code => Packed.pass b code a := by
  funext code q x m
  have hz := narrow_ok (headWidth n) 0 (by positivity)
  have hd := narrow_ok (dataWidth n) 0 (by positivity)
  have he := h.heads.cursor.trans (directory_length 0 js)
  change read w b code q x m = Packed.pass b code a q x m
  rw [Packed.pass_eq ha]
  exact Packed.walk_spec q (stackWidth n p) (prepareMinus b q).1 code (table w)
    w.heads.pos js (w.heads.pos.val+1) (narrow _ 0) (narrow _ 0)
    (beginRun x m) (prepareMinus b q).2
    (by rw [hz,hd]; exact h.heads.segment) (by rw [hd]; exact h.data.segment)
    (by rw [hz,zero_add,he]) (by rw [he]; exact Nat.lt_succ_self _)

end DyadicRank.Sieve.Pinned.Discovery.Destination
