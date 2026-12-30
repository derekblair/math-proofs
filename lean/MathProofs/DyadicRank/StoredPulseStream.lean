import MathProofs.DyadicRank.StoredPulseWord

/-! The consumer processes one gate or one unit displacement per
event. A prefix may stop inside a right child. Its final offset and
writer state suffice to resume on any suffix. -/
noncomputable section
namespace DyadicRank.StoredPulse
open Arena (Word)
open Batch (bits)
open StoredNumber (Reg)
open Tape (Gate Code)
open StoredOffset (Frame route)
open StoredBuild.Block (move moveGate)
open StoredSink (State send drain)
variable {n p k u t : ℕ}

inductive Event (n p : ℕ) where
  | up
  | down
  | gate {u : ℕ} (i : Reg n p u) (g : Gate (Reg n p u))

abbrev Live (k t : ℕ) := Word (bits k) × State t

def step (k A : ℕ) : Event n p → Live k t → Live k t
  | .up, (x,y) => (rise x,y)
  | .down, (x,y) => (fall x,y)
  | .gate i g, (x,y) => (x,send A (place k x i) (moveGate (place k x) g) y)

def scan (k A : ℕ) : List (Event n p) → Live k t → Live k t
  | [], z => z
  | e::es, z => scan k A es (step k A e z)

theorem scan_append (k A : ℕ) (es fs : List (Event n p)) (z : Live k t) :
    scan k A (es ++ fs) z = scan k A fs (scan k A es z) := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih => exact ih _

def gates (ps : Code (Reg n p u)) : List (Event n p) :=
  ps.map fun op => .gate op.1 op.2

theorem scan_gates (A : ℕ) (a : Frame k u) (ps : Code (Reg n p u)) (y : State t) :
    scan k A (gates ps) (a.base,y) = (a.base,drain A (move (route a) ps) y) := by
  induction ps generalizing y with
  | nil => rfl
  | cons op ps ih =>
    obtain ⟨i,g⟩ := op
    change scan k A (gates ps) (a.base,send A (place k a.base i)
      (moveGate (place k a.base) g) y) = _
    rw [place_eq a]
    exact ih _

end DyadicRank.StoredPulse
