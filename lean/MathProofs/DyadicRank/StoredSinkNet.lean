import MathProofs.DyadicRank.StoredSinkFormula
import MathProofs.DyadicRank.StoredNetBind

/-! Direct writers compose without appending or materializing code.
At a connection the subsequent input map gets exactly the offsets
of the preceding outputs. No output-disjointness assumption is used. -/
noncomputable section
namespace DyadicRank.StoredSink
open Tape (Formula Code)
open Tape.Formula (slot)
open StoredJet (Site)
open StoredNumber (Reg)
open StoredNet (Layout Net)
variable {I J O : Type}

structure Writer (a : Net I O) where
  run : {n p k t : ℕ} → (A s : ℕ) → (I → Reg n p k) → State t → State t
  sound : ∀ {n p k t : ℕ} (A s : ℕ) (f : I → Reg n p k) (u : Code (Reg n p k)) (x : State t),
    drain A (a.emit k s f u) x = drain A u (run A s f x)

def table [Layout O] (a : O → Formula I) : Writer (StoredNet.table a) where
  run A s f := rows A f (StoredNet.flatten a) s
  sound A s f u x := rows_eq A f (StoredNet.flatten a) s u x

def Writer.seq {a : Net I J} {b : Net J O} (v : Writer a) (w : Writer b) :
    Writer (a.seq b) where
  run := fun {n p k _} A s f x =>
    w.run A (s+a.cost) (fun i => slot (Site n p) k (s+a.pos i)) (v.run A s f x)
  sound := by
    intro n p k t A s f u x
    dsimp only [Net.seq]
    rw [v.sound,w.sound]

def Writer.both {a : Net I J} {b : Net I O} (v : Writer a) (w : Writer b) :
    Writer (a.both b) where
  run A s f x := w.run A (s+a.cost) f (v.run A s f x)
  sound := by
    intro n p k t A s f u x
    dsimp only [Net.both]
    rw [v.sound,w.sound]

def Writer.bind {a : Net I J} {b : Net (I ⊕ J) O} (v : Writer a) (w : Writer b) :
    Writer (a.bind b) where
  run := fun {n p k _} A s f x =>
    w.run A (s+a.cost) (Sum.elim f (fun i => slot (Site n p) k (s+a.pos i))) (v.run A s f x)
  sound := by
    intro n p k t A s f u x
    dsimp only [Net.bind]
    rw [v.sound,w.sound]

end DyadicRank.StoredSink
