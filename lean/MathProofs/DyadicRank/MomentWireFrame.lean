import MathProofs.DyadicRank.MomentWireBlock
import MathProofs.DyadicRank.MomentEmitSweep

/-! Preserve every bit of all six fields, including unused addresses
and the stop tag. There is no validity test on incoming records. -/
noncomputable section
namespace DyadicRank.MomentWire
open Tape.Ram (Record addrBits frameBits)
open MomentSingle (Registers Bank width)

def frame (I : Type) [Fintype I] (b : ℕ) : Code (Record I b) :=
  let a := word (addrBits I)
  let v := word b
  let c := (word 2).pair ((a.pair a).pair (a.pair (v.pair v)))
  c.via (fun r : Record I b => (r.tag,(r.dest,r.left),r.right,r.fst,r.snd))
    (fun t => ⟨t.1,t.2.1.1,t.2.1.2,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩) (fun _ => rfl)

theorem frame_width (I : Type) [Fintype I] (b : ℕ) :
    (frame I b).width = frameBits b (addrBits I) := by
  change 2+((addrBits I+addrBits I)+(addrBits I+(b+b))) = 2+3*addrBits I+2*b
  omega

def area (n K L p b : ℕ) := (L+1)*frameBits b (width n K p)

def readBank (n K L p b : ℕ) (s : Cells) : Bank n K p b × Cells :=
  load (frame (Registers n K p) b) (L+1) s

theorem readBank_size (n K L p b : ℕ) (s : Cells) :
    (readBank n K L p b s).1.size = L+1 :=
  load_count _ _ _

end DyadicRank.MomentWire
