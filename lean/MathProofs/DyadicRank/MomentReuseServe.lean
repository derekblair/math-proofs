import MathProofs.DyadicRank.MomentReuseStage
import MathProofs.DyadicRank.MomentWireServe

/-! Read the initial prime word, use the tape for all work images,
then write the signed answer onto the last such image. -/
noncomputable section
namespace DyadicRank.MomentReuse
open Cache (readInts)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentWire (Cells Result word dump sample seed seedBits flush flush_eq port
  answerBits space overhead ioMoves staged_spec)
open MomentSingle (Expr Agrees)
open Sieve Sieve.Pinned
variable {n p K L : ℕ}

def Stored (s : Cells) (F Y : ℕ) {b : ℕ} (z : Result b) : Prop :=
  sample Y z.tape = (dump (word b) z.data,3*Y) ∧ Keeps (max F Y) s z.tape

def serve (K L M : ℕ) (f : Expr n p) (w : Rows n p) (s : Cells) :
    Result (outputBits n M p+1) :=
  let z := seed n M p s
  let a := stage K L M f w s z.1
  let y := flush ((2+p)*n) a.1.1 a.2
  {y with cost := a.1.2 + (z.2+y.cost)}

theorem flush_stored {b m F : ℕ} {s t : Cells} {a : Array (Arena.Word b)}
    (ha : a.size = m) (hk : Keeps F s t) (ht : m*b ≤ s.length) :
    Stored s F (m*b) (flush m a t) := by
  obtain ⟨hd,he,hl,_⟩ := flush_eq ha (ht.trans_eq hk.size.symm)
  have hw : (dump (word b) a).length = m*b :=
    (MomentWire.dump_size _ _).trans (congrArg (· * b) ha)
  refine ⟨?_,hk.chain (replaced hw he hl)⟩
  have h := MomentWire.sample_image (dump (word b) a) (t.drop (m*b))
  rw [hw] at h
  rw [he,hd]
  exact h

set_option maxHeartbeats 1200000 in
theorem serve_spec (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (f : Expr n p) (ha : Agrees f N) (hf : Tape.Ram.SimpleFormula f)
    (hp : f.peak ≤ K) (hk : K ≤ L) (hl : f.size ≤ L)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    {s : Cells} (hs : space n K L M p ≤ s.length) (ht : port n M p ≤ s.length) :
    let y := serve K L M f w s
    readInts (Role p) (Fin n) y.data = Matrix.of (Pinned.entry N w) ∧
      y.data.size = (2+p)*n ∧ Stored s (space n K L M p) (answerBits n M p) y ∧
      y.cost ≤ MomentSingle.charge n L M p + overhead n K L M p + ioMoves n M p := by
  obtain ⟨hi,ho⟩ := max_le_iff.mp ht
  have hz : (seed n M p s).2 = 3*seedBits n M p := MomentWire.sample_cost hi
  have h := staged_spec o N hn M f ha hf hp hk hl w hm hw hs (seed n M p s).1
  rw [← stage_data] at h
  obtain ⟨he,hy,hc⟩ := h
  have hu := stage_keeps ha hf hp hl w hw hs (seed n M p s).1
  obtain ⟨hd,_,_,hmv⟩ := flush_eq hy (ho.trans_eq hu.size.symm)
  refine ⟨?_,?_,flush_stored hy hu ho,?_⟩
  · dsimp only [serve]
    rw [hd]
    exact he
  · dsimp only [serve]
    rw [hd]
    exact hy
  · dsimp only [serve]
    rw [hz,hmv]
    exact Nat.add_le_add_right hc (ioMoves n M p)

end DyadicRank.MomentReuse
