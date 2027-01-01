import MathProofs.DyadicRank.StoredReuseForward

/-! Each packed accumulation reads the bank left by the previous
one. The frame only excludes live adjoint locations. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
open StoredUniform
variable {q w k : ℕ} {b : Bank} {p t : Code (ZMod q)} {v g : ℕ → ZMod q}

theorem Trace.add [NeZero q] (h : Trace w b p v g t) (hs : spaced p t)
    (hk : k ∈ live (t ++ p)) (hq : q < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (z : ZMod q) :
    let a := bump w b k z
    a.size = b.size ∧ Trace w a p v (Tape.bump g k z) t ∧
      ∀ i, i ≠ k+1 → get w a i = get w b i := by
  have hc : (k+1+1)*w ≤ b.size := (Nat.mul_le_mul_right w (bounds hk).2).trans hb
  rw [bump, field, (h.read hk).2, ZMod.natCast_zmod_val]
  obtain ⟨he,hz,ho⟩ := set_spec hc ((ZMod.val_lt (g k + z)).trans hq)
  exact ⟨he,h.change hs hk (g k + z) hz ho,ho⟩

theorem Trace.pullAt_spec [NeZero q] (h : Trace w b p v g t) (hs : spaced p t)
    (hq : q < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (r : Record (ZMod q)) (hx : r.x ∈ live (t ++ p)) (hy : r.y ∈ live (t ++ p))
    (hd : get w b (r.dst+1) = (g r.dst).val) :
    let a := pullAt q w b r.dst r.x r.y (tag r.coeff)
    a.size = b.size ∧ Trace w a p v (pull v g r) t ∧
      ∀ i, Off p i t → get w a i = get w b i := by
  obtain ⟨he,ht,ho⟩ := h.add hs hx hq hb ((gains v r).1 * g r.dst)
  obtain ⟨he',ht',ho'⟩ := ht.add hs hy hq (hb.trans_eq he.symm) ((gains v r).2 * g r.dst)
  have hg : gains (field q w b) r = gains v r := by
    simp only [gains, field, (h.read hx).1, (h.read hy).1, ZMod.natCast_zmod_val]
  have hz : field q w b (r.dst+1) = g r.dst := by rw [field, hd, ZMod.natCast_zmod_val]
  simp only [pullAt, decode_tag, hz, hg]
  exact ⟨he'.trans he, ht', fun i hi =>
    (ho' i (hi.adjoint hy)).trans (ho i (hi.adjoint hx))⟩

end DyadicRank.StoredReuse.Machine
