import MathProofs.DyadicRank.StoredCoverChoice
import MathProofs.DyadicRank.StoredCoverMass

/-! Generate the source from two indexed panels and two
class-sum rows. There is no diagonal correction in this mode. -/
namespace DyadicRank.StoredCover
open Tape.Formula
open StoredQuot (Expr sums reps labels restrict)
open MomentTwin (Maps)
open Route (Input Panel)
open Sieve.Pinned.Discovery (prepare images)
variable {n : ℕ}

def jobs (C : Maps n) (p : ℕ) (b c : Panel n) (x : Fin n) : List (Expr n p) :=
  let u := bucket b c x
  u.touched.map fun y => choose b C p x y (images u y)

def body (B : Input n) (C : Maps n) (p : ℕ) : Expr n p :=
  let b := (prepare B).1
  let c := (restrict B C.right).1
  collect id ((reps C.left).flatMap (jobs C p b c))

def build (B : Input n) (C : Maps n) (p : ℕ) :=
  StoredBind.program (sums C p) (body B C p)

def generate (N : Input n) (p : ℕ) := build (loops N) (labels (loops N)) p

theorem valid (N : Input n) : (labels (loops N)).Valid (loops N) := by
  rw [StoredQuot.labels_eq]
  exact MomentTwin.canonical_valid _

end DyadicRank.StoredCover
