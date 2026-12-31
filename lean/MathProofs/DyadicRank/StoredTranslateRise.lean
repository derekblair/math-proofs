import MathProofs.DyadicRank.StoredTranslateFetch

/-! The forward loop returns the packed halt position. Read the
instruction and old operands before either write, including when
both arguments alias the destination. -/
noncomputable section
namespace DyadicRank.StoredTranslate.Machine
open Arena (Word)
open Batch (bits)
open Cache.Slots.Deferred (advance)
open Tape.Ram (encodeFrame)
open StoredReserve (Program Files)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {ws : List ℕ} {m b : ℕ} {I : Type} [Fintype I] (x : Machine ws I m b)

def rise (q : ℕ) : ℕ → Word (bits m) → Program ws (Word (bits m))
  | 0, i => .done i
  | fuel+1, i =>
    chain (x.fetch q i) fun v => match v with
      | none => .done i
      | some (j,y) =>
        chain (x.save i (encodeFrame y.2)) fun _ =>
        chain (x.put j y.1.1) fun _ =>
          rise q fuel (advance (bits m) i.val 1).1

def forward (A : ℕ) := 2*x.tape.rate A + 3*x.regs.rate A

set_option maxHeartbeats 1800000 in
theorem rise_run (A q : ℕ) (f : Files ws) (d a : Bank) (fuel : ℕ) (i : Word (bits m)) :
    let z := StoredFile.rise I x.D 0 b q x.G 0 m fuel d a i
    Runs A (x.mount f d a) (x.rise q fuel i) z.pos (x.mount f z.file z.bank)
      (fuel*x.forward A) := by
  induction fuel generalizing d a i with
  | zero => exact Runs.done _ _ _ _
  | succ fuel ih =>
    dsimp only [rise,StoredFile.rise]
    let T := x.tape.rate A
    let R := x.regs.rate A
    refine Runs.more (c := T+2*R+(T+(R+fuel*x.forward A))) ?_ ?_
    · refine Runs.thenDo (x.fetch_run A q f d a i) ?_
      cases he : (StoredFile.fetch I x.D 0 b q x.G 0 m d a i).1 with
      | none => exact Runs.done _ _ _ _
      | some v =>
        obtain ⟨j,y⟩ := v
        let a' := (StoredBatch.Packed.replace x.G 0 m i (encodeFrame y.2) a).1
        let d' := (StoredFile.put x.D 0 b d j y.1.1).1
        have hw : Runs A (x.mount f d a') (x.put j y.1.1) () (x.mount f d' a') R :=
          ⟨_,le_rfl,x.put_run A f d a' j y.1.1⟩
        refine Runs.thenDo (x.save_run A f d a i (encodeFrame y.2)) ?_
        refine Runs.thenDo hw ?_
        exact ih d' a' (advance (bits m) i.val 1).1
    · dsimp only [T,R,forward]
      exact le_of_eq (by ring)

end DyadicRank.StoredTranslate.Machine
