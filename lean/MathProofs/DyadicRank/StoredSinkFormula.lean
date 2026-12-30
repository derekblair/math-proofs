import MathProofs.DyadicRank.StoredSinkPrepare
import MathProofs.DyadicRank.StoredNetTable

/-! A formula can send its gates to the open bank as soon as their
addresses are known. The list of instructions occurs only on the
specification side. The suffix can include further writes to the
same destinations. -/
noncomputable section
namespace DyadicRank.StoredSink
open Tape (Gate Formula Code)
open Tape.Formula (slot)
open StoredJet (Site)
open StoredNumber (Reg)
variable {I : Type} {n p k t : ℕ}

def write (A : ℕ) (f : I → Reg n p k) : Formula I → ℕ → State t → State t
  | .lit z, s, x => send A (slot (Site n p) k s) (.const z) x
  | .leaf v, s, x =>
    let j := slot (Site n p) k s
    send A j (.mul j (f v)) (send A j (.const 1) x)
  | .node m a b, s, x =>
    let i := slot (Site n p) k s
    let j := slot (Site n p) k (s+1)
    let y := write A f a s x
    let z := write A f b (s+1) y
    send A i (if m then Gate.mul i j else Gate.add i j) z

theorem write_eq (A : ℕ) (f : I → Reg n p k) (a : Formula I) (s : ℕ)
    (u : Code (Reg n p k)) (x : State t) :
    drain A (StoredNet.write f a s u) x = drain A u (write A f a s x) := by
  induction a generalizing s u x with
  | lit z => rfl
  | leaf v => rfl
  | node m a b ha hb =>
    rw [StoredNet.write,ha,hb]
    rfl

def rows (A : ℕ) (f : I → Reg n p k) : List (Formula I) → ℕ → State t → State t
  | [], _, x => x
  | a::as, s, x => rows A f as (s+1) (write A f a s x)

theorem rows_eq (A : ℕ) (f : I → Reg n p k) (as : List (Formula I)) (s : ℕ)
    (u : Code (Reg n p k)) (x : State t) :
    drain A (StoredNet.rows f as s u) x = drain A u (rows A f as s x) := by
  induction as generalizing s x with
  | nil => rfl
  | cons a as ih =>
    rw [StoredNet.rows,write_eq,ih]
    rfl

end DyadicRank.StoredSink
