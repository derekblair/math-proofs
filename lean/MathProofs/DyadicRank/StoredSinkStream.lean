import MathProofs.DyadicRank.StoredSinkGate

/-! Output is incremental. A chunk leaves an open cursor. Closing
the stream pushes one stop and returns the exclusive record count.
Neither operation examines the length of a pending chunk. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (Word)
open Batch (bits)
open Tape (Gate Code)
open StoredNumber (Reg width)
open StoredSource (endWord push)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k t : ℕ}

structure State (t : ℕ) where
  bank : Bank
  pos : Word (bits t)
  cost : ℕ

def send (A : ℕ) (j : Reg n p k) (g : Gate (Reg n p k)) (s : State t) : State t :=
  let v := pack j g
  let z := push A 0 t s.pos v.1 s.bank
  ⟨z.1,z.2.1,s.cost+v.2+z.2.2⟩

def drain (A : ℕ) : Code (Reg n p k) → State t → State t
  | [], s => s
  | (j,g)::ps, s => drain A ps (send A j g s)

theorem drain_append (A : ℕ) (ps qs : Code (Reg n p k)) (s : State t) :
    drain A (ps ++ qs) s = drain A qs (drain A ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons op ps ih =>
    obtain ⟨j,g⟩ := op
    exact ih _

def finish (A a : ℕ) (s : State t) : State t :=
  let z := push A 0 t s.pos (endWord a) s.bank
  ⟨z.1,z.2.1,s.cost+z.2.2⟩

def emit (A : ℕ) (ps : Code (Reg n p k)) (s : State t) : State t :=
  finish A (width n p k) (drain A ps s)

theorem emit_cons (A : ℕ) (j : Reg n p k) (g : Gate (Reg n p k))
    (ps : Code (Reg n p k)) (s : State t) :
    emit A ((j,g)::ps) s = emit A ps (send A j g s) := rfl

end DyadicRank.StoredSink
