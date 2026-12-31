import MathProofs.DyadicRank.StoredTranslatePop

/-! Reverse traversal preserves all saved frames. An exhausted cursor
terminates without a read, and a failing frame terminates without
a register transfer. -/
noncomputable section
namespace DyadicRank.StoredTranslate.Machine
open Arena (Word)
open Batch (bits)
open Radix.PrimeTape (retreat)
open StoredReserve (Program Files)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {m b : ℕ} {I : Type} [Fintype I] (x : Machine ws I m b)

def lower (q : ℕ) : ℕ → Word (bits m) → Program ws Unit
  | 0, _ => .done ()
  | fuel+1, i =>
    match (retreat i).1 with
    | none => .done ()
    | some j =>
      chain (x.frame j) fun v => match v with
        | none => .done ()
        | some u => chain (x.pop q (Tape.Ram.expand u)) fun _ => lower q fuel j

def backward (A : ℕ) := x.tape.rate A + 6*x.regs.rate A

set_option maxHeartbeats 1600000 in
theorem lower_run (A q : ℕ) (f : Files ws) (d a : Bank) (fuel : ℕ) (i : Word (bits m)) :
    let z := StoredFile.lower I x.D 0 b q x.G 0 m a fuel i d
    Runs A (x.mount f d a) (x.lower q fuel i) () (x.mount f z.1 a)
      (fuel*x.backward A) := by
  induction fuel generalizing d i with
  | zero => exact Runs.done _ _ _ _
  | succ fuel ih =>
    cases he : (retreat i).1 with
    | none =>
      simp only [lower,StoredFile.lower,he]
      exact Runs.done _ _ _ _
    | some j =>
      simp only [lower,StoredFile.lower,he]
      refine Runs.more (c := x.tape.rate A+(6*x.regs.rate A+fuel*x.backward A)) ?_ ?_
      · refine Runs.thenDo (x.frame_run A f d a j) ?_
        cases hf : (StoredBatch.Packed.frame I b x.G 0 m a j).1 with
        | none => exact Runs.done _ _ _ _
        | some u =>
          refine Runs.thenDo (x.pop_run A q f d a (Tape.Ram.expand u)) ?_
          exact ih (StoredFile.pop x.D 0 b q d (Tape.Ram.expand u)).1 j
      · unfold backward
        exact le_of_eq (by ring)

end DyadicRank.StoredTranslate.Machine
