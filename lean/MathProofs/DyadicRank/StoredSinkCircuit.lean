import MathProofs.DyadicRank.StoredSinkDriverCall
import MathProofs.DyadicRank.StoredNetProgram

/-! The producer for a field net allows any final naming of both
sites and scratch. This lets the padded caller choose their locations
after the field net has been constructed. -/
noncomputable section
namespace DyadicRank.StoredSink
open Tape (Code Formula)
open Tape.Formula (File slot)
open StoredJet (Site)
open StoredNet (Net Layout)
variable {I J O : Type}

structure Circuit (a : Net I O) where
  emit : {X : Type} → (k s : ℕ) → (f : I → File X k) → {u : Code (File X k)} →
    Driver u → Driver (a.emit k s f u)

namespace Circuit

def table [Layout O] (a : O → Formula I) : Circuit (StoredNet.table a) where
  emit := fun {_} _ s f {_} v => Driver.rows f (StoredNet.flatten a) s v

def seq {a : Net I J} {b : Net J O} (v : Circuit a) (w : Circuit b) :
    Circuit (a.seq b) where
  emit := fun {X} k s f {_} u =>
    v.emit k s f (w.emit k (s+a.cost) (fun i => slot X k (s+a.pos i)) u)

def both {a : Net I J} {b : Net I O} (v : Circuit a) (w : Circuit b) :
    Circuit (a.both b) where
  emit := fun {_} k s f {_} u => v.emit k s f (w.emit k (s+a.cost) f u)

def bind {a : Net I J} {b : Net (I ⊕ J) O} (v : Circuit a) (w : Circuit b) :
    Circuit (a.bind b) where
  emit := fun {X} k s f {_} u =>
    v.emit k s f (w.emit k (s+a.cost) (Sum.elim f (fun i => slot X k (s+a.pos i))) u)

def scalar (a : Formula I) : Circuit (StoredNet.scalar a) :=
  table (fun _ : Unit => a)

def plus {a b : Net I Unit} (v : Circuit a) (w : Circuit b) :
    Circuit (StoredNet.plus a b) :=
  (v.both w).seq (scalar StoredNet.joinGate)

def program {n p : ℕ} {a : Net (Site n p) Unit} (v : Circuit a) :
    Driver (StoredNet.program a).code :=
  let i := slot (Site n p) a.cost 0
  let j := slot (Site n p) a.cost (1+a.pos ())
  v.emit a.cost 1 Sum.inl (Driver.copy i j)

end Circuit
end DyadicRank.StoredSink
