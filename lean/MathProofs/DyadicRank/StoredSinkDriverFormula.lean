import MathProofs.DyadicRank.StoredSinkRoute
import MathProofs.DyadicRank.StoredNetRows

/-! Relocation is deferred through formula emission as well. This
one producer handles the scratch destinations of a net layer and
the initializers of a padded call. -/
noncomputable section
namespace DyadicRank.StoredSink.Driver
open Tape (Code Formula Gate)
open Tape.Formula (File slot)
open StoredBind (Aux index)
variable {I J : Type} {k m : ℕ}

def write (f : I → File J k) (a : Formula I) (s : ℕ) {u : Code (File J k)}
    (v : Driver u) : Driver (StoredNet.write f a s u) := by
  induction a generalizing s u with
  | lit z => exact cons _ _ v
  | leaf i => exact cons _ _ (cons _ _ v)
  | node m a b ha hb =>
    rw [StoredNet.write]
    exact ha s (hb (s+1) (cons _ _ v))

def rows (f : I → File J k) (as : List (Formula I)) (s : ℕ) {u : Code (File J k)}
    (v : Driver u) : Driver (StoredNet.rows f as s u) := by
  induction as generalizing s with
  | nil => exact v
  | cons a as ih =>
    rw [StoredNet.rows]
    exact write f a s (ih (s+1))

theorem init_eq (k : ℕ) (a : Formula I) (s : ℕ) (u : Code (File I k)) :
    StoredSynth.emitTo k a s u = StoredNet.write Sum.inl a s u := by
  induction a generalizing s u with
  | lit z => rfl
  | leaf i => rfl
  | node m a b ha hb => rw [StoredSynth.emitTo,StoredNet.write,ha,hb]

def fill (f : Aux m → Formula I) (xs : List (Aux m)) {u : Code (File I k)}
    (v : Driver u) : Driver (StoredBind.fill k f xs u) := by
  induction xs with
  | nil => exact v
  | cons a xs ih =>
    rw [StoredBind.fill,init_eq]
    exact write Sum.inl (f a) (index a) ih

end DyadicRank.StoredSink.Driver
