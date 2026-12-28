import MathProofs.DyadicRank.MomentReuseGate

/-! Include the saved probe as an explicit credit against the
two-tape estimate. The protected tail starts after the writes only. -/
noncomputable section
namespace DyadicRank.MomentReuse
open Batch (bits)
open MomentKey (program)
open MomentWire (Cells port length cap need prepare probe_eq answerBits)
open Cache (readInts)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p g : ℕ}

def Answer (N : Input n) (M : ℕ) (w : Rows n p) (s : Cells) (F : ℕ)
    (y : Option (MomentWire.Result (Cache.Slots.Deferred.Direct.outputBits n M p+1))) : Prop :=
  ∃ z, y = some z ∧ readInts (Role p) (Fin n) z.data = Matrix.of (Pinned.entry N w) ∧
    z.data.size = (2+p)*n ∧ Stored s F (answerBits n M p) z

set_option maxHeartbeats 1600000 in
theorem run_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hl : (MomentShore.program o N p).size ≤ (n+1)*g) {s : Cells}
    (hs : capacity o N M p ≤ s.length) :
    let y := run o N M w s
    Answer N M w s (need o N M p) y.1 ∧
      y.2 + saved o N M p ≤ MomentWire.price n (Arena.entries N) (bits n) g (bits M) p := by
  have he := MomentWire.length_eq o N p
  have hk : cap o N p ≤ length o N p := min_le_right _ _
  have hp : (program o N p).expr.peak ≤ cap o N p :=
    le_min (MomentKey.peak_le o N p) ((MomentSingle.peak_le_size _).trans_eq he.symm)
  have hx := (MomentKey.length_eq o N p).le.trans hl
  have hf := MomentWire.preparation o N M p hx
  have hu := MomentWire.passes_le M p hk (he.le.trans hx)
  obtain ⟨hF,hJ⟩ := max_le_iff.mp hs
  obtain ⟨ha,hb,hc,hd⟩ := serve_spec o N hn M _ (MomentKey.agrees o N p)
    (MomentKey.simple o N p) hp hk he.ge w hm hw hF hJ
  have ht := (probe_eq (capacity o N M p) s).1.trans (decide_eq_true hs)
  have hz := probe_saving o N M p s hs
  simp only [run,ite_eq_left ht]
  refine ⟨⟨_,rfl,ha,hb,hc⟩,?_⟩
  refine (Nat.add_le_add_right (Nat.add_le_add_left hd _) _).trans
    (le_trans ?_ (Nat.add_le_add hf hu))
  unfold MomentWire.passes
  unfold need at hz
  omega

end DyadicRank.MomentReuse
