import URMPostorderGraphForestKey
import URMPostorderGraphFinePacket

/-!
At the forest dimensions and proposal limit, any supplied list rules on
numbered rows run on the signed controller. The output here is a modular
row computation. Correct forest rules and a no-overflow invariant are
separate obligations.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.ForestTrial
open Trial Script ForestKey
variable {p w b R t : Nat}

def count (b : Nat) := 1+(7*b+2)^(7*b+1)

theorem capacity (b : Nat) : count b ≤ 2^Width.proposal b := by
  have h : b+1 < 2^((b+1).log2+1) := Nat.lt_log2_self
  have le : 7*b+2 ≤ 2^((b+1).log2+4) := by
    rw [show (b+1).log2+4 = (b+1).log2+1+3 by omega,Nat.pow_add]
    omega
  have a := Nat.pow_le_pow_left le (7*b+1)
  have u : 0 < (7*b+2)^(7*b+1) := Nat.pow_pos (by omega)
  rw [count, Width.proposal,Nat.pow_succ 2,Nat.pow_mul 2]
  omega

abbrev Offers (b R : Nat) :=
  {xs : Typed.Rows (Key b) (BitVec R) // xs.length ≤ count b}

structure Rules (t R : Nat) where
  start : Offers (t+1) R
  unary : Unary t → Key (t+1) → Offers (t+1) R
  join : Key (t+1) → Key (t+1) → Offers (t+1) R

def alg (a : Rules t R) : Typed.Algebra (Key (t+1)) (BitVec R) t where
  best x y := BitVec.ofInt R (max x.toInt y.toInt)
  mul x y := x+y
  start := a.start.val
  unary u x := (a.unary u x).val
  join x y := (a.join x y).val

theorem fits (a : Rules t R) : Ordinal.Fits (alg a) (Width.proposal (t+1)) where
  leaf := Nat.le_trans a.start.property (capacity _)
  unary u x := Nat.le_trans (a.unary u x).property (capacity _)
  join x y := Nat.le_trans (a.join x y).property (capacity _)

local instance eqKey : DecidableEq (Key b) := fun x y =>
  decidable_of_iff (put x = put y) ⟨(codec b 0).inj x y,congrArg put⟩

def branch (a : Rules t R) := Ordinal.branch (format (t+1) R) (alg a)

theorem limited (a : Rules t R) : Ledger.Limited (Bitmap.compete R R) (branch a) R :=
  Ordinal.limited (format (t+1) R) (alg a)

def output (a : Rules t R) (d : Code p w t) :=
  Readout.reply R ((Typed.probe (empty (t+1)) (Typed.solve (alg a) d)).map (Bitmap.pad R))

theorem answer (a : Rules t R) (d : Code p w t) :
    Readout.answer (Bitmap.compete R R) (branch a) (Width.proposal (t+1))
      (Ruler.query (t+1)) R d = output a d := by
  rw [← root]
  exact Typed.answer (Ordinal.laws (format (t+1) R) (alg a) (fits a)) d (empty (t+1)) R

def step (f : (t : Nat) → Rules t R) := ZeroProbe.step (Handoff.run Pending.writer
  (Commit.handle (Dispatch.route (FineWorker.worker
    (Uniform.compile (fun t => branch (f t)))))))

theorem run (es : List (Row p w)) (tail : Word)
    (f : (t : Nat) → Rules t (PacketReply.field es)) :
    let out := output (f (width es)) (tree es)
    let z : FinePacket.State := .emit tail.reverse (Readout.finish [] out)
    let g := step f
    out.length = PacketReply.field es+1 ∧
    ∃ n, n ≤ FinePacket.time es tail ∧
      Span g FinePacket.cells (FinePacket.peak es tail) (.play ⟨Setup.input es tail,0,0⟩) n z ∧
        g z = none := by
  have pos : 0 < PacketReply.field es := by unfold PacketReply.field Ruler.width; omega
  have lim := limited (f (width es))
  have r := ZeroProbe.execute Pending.writer es tail (Pending.produces es tail) lim
    (FineWorker.computes pos lim (Uniform.compiled (fun t => branch (f t)) (width es))
      w (tree es).nodes (Tape.file (tree es)).length)
  dsimp only at r
  erw [answer (f (width es)) (tree es)] at r
  exact r

end URMBitRun.Graph.ForestTrial

#print axioms URMBitRun.Graph.ForestTrial.capacity
#print axioms URMBitRun.Graph.ForestTrial.fits
#print axioms URMBitRun.Graph.ForestTrial.limited
#print axioms URMBitRun.Graph.ForestTrial.answer
#print axioms URMBitRun.Graph.ForestTrial.run
