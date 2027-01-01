import MathProofs.DyadicRank.StoredLayerStream

/-! The cursor returns the first position after the output vector.
The next layer starts after the entire instruction interval, which
can be longer. Both positions fit in the same width. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredNet (weight weight_cons)
open StoredNumber (Reg)
open StoredSink (State)
open Tape (Formula)
variable {I : Type} {k n p s t : ℕ}

theorem scan_rows (A : ℕ) (f : I → Reg n p k) (xs : List (Formula I)) (x : State t)
    (hs : s+weight xs ≤ k+1) :
    scan A f (stream xs) (cursor k s,x) =
      (cursor k (s+xs.length),StoredSink.rows A f xs s x) := by
  induction xs generalizing s x with
  | nil => rfl
  | cons a xs ih =>
    rw [weight_cons] at hs
    have := StoredSynth.scratch a
    have hu := scan_tokens A f a x (by omega : s+a.size ≤ k+1)
    have hv := ih (s := s+1) (StoredSink.write A f a s x) (by omega)
    have he : s+1+xs.length = s+(xs.length+1) := by omega
    simp only [stream,scan_append,hu,scan,step,up_eq (by omega : s+1 ≤ k+1),hv,he,
      List.length_cons,StoredSink.rows]

def advance (k s c : ℕ) :=
  Bits.adc (Batch.bits (k+1)) (cursor k s).val c 0

theorem advance_eq {c : ℕ} (h : s+c ≤ k+1) :
    advance k s c = (s+c,Batch.bits (k+1)) := by
  have hc := (show c ≤ k+1 by omega).trans_lt (Batch.lt_two_pow _)
  rewrite [advance,Bits.adc_spec _ _ _ 0 (cursor k s).isLt hc (by decide),
    cursor_val (show s ≤ k+1 by omega),Nat.add_zero]
  rfl

end DyadicRank.StoredLayer
