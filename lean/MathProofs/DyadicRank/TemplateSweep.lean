import MathProofs.DyadicRank.TemplateWriter
import MathProofs.DyadicRank.WalkSweep

/-! The same ordered passes result even from an arbitrary dirty store.
This compares the whole state before passing it on to the next prime. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Tape.Ram Arena
open Route (Input)
variable {n p b k M : ℕ}

theorem runJobs_eq (q L : ℕ) (neg : Word b) (js : List (Job n)) (s : Work (InputId n p) k b) :
    runParts (runJob q L neg (program p)) (js.map turn) s =
      runParts (fun f => deliver q L neg f) (trees p js) s := by
  unfold trees
  induction js generalizing s with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,runParts,runJob_eq,ih]

def sweepJobs (b : ℕ) (code : List (Block p)) (js : List (Parcel n)) : PairSweep n p b :=
  fun q x m =>
    let z := prepareMinus b q
    let u := runParts (runJob q (stackWidth n p) z.1 code) js (beginRun x m)
    (u.1,z.2+u.2)

theorem sweepJobs_eq (b p : ℕ) (js : List (Job n)) :
    sweepJobs b (program p) (js.map turn) = sweep b (trees p js) := by
  funext q x m
  dsimp only [sweepJobs,sweep]
  rw [runJobs_eq]

variable {N : Input n} {js : List (Job n)}

theorem sweepJobs_spec (h : Covers N p js) {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b)
    (x : InputId n p → ZMod q) {m : PairStore n p b} (hm : m.size = programDepth N p) :
    let z := sweepJobs b (program p) (js.map turn) q (Tape.Words.regs x) m
    Ready (programDepth N p) x ((circuit N p).all x).1 z.1 ∧
      z.2 ≤ b+2+programBody b N p := by
  rw [sweepJobs_eq]
  exact h.sweep_spec hq x hm

theorem feed_good (h : Covers N p js) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun m : PairStore n p b => m.size = programDepth N p)
      (sweepFeed b M (sweepJobs b (program p) (js.map turn)) w)
      (fun j => entry N w j.1 j.2) (programOpening b N p) (segmentPoint n p b M) q := by
  rw [sweepJobs_eq]
  exact h.feed w hw q hq

end DyadicRank.Sieve.Pinned.Discovery.Template
