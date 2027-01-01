import MathProofs.DyadicRank.StoredBitIssue

/-! Each parent update is a read followed by a write to the same
packed adjoint. A watched leaf can be outside the current prefix. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredUniform
variable {q w i k : ℕ} {b : Bank} {t : Code (ZMod q)} {v g : ℕ → ZMod q}

def Watch (w : ℕ) (b : Bank) (v g : ℕ → ZMod q) (t : Code (ZMod q)) (i : ℕ) :=
  View w b v g t ∧ get w b i = (v i).val ∧ get w b (i+1) = (g i).val

def bump (w : ℕ) (b : Bank) (k : ℕ) (z : ZMod q) :=
  set w b (k+1) (field q w b (k+1) + z).val

theorem Watch.bump_spec [NeZero q] (h : Watch w b v g t i)
    (h₀ : i ∈ leaves t ∨ cursor t ≤ i) (hk : k ∈ live t)
    (hq : q < 2 ^ w) (hb : cursor t * w ≤ b.size) (z : ZMod q) :
    (bump w b k z).size = b.size ∧ Watch w (bump w b k z) v (Tape.bump g k z) t i := by
  have ht := bounds hk
  have hc : (k+1+1)*w ≤ b.size := (Nat.mul_le_mul_right w ht.2).trans hb
  have hr := (h.1.read hk).2
  rw [bump, field, hr, ZMod.natCast_zmod_val]
  obtain ⟨he, hz, ho⟩ := set_spec hc ((ZMod.val_lt (g k + z)).trans hq)
  have hv := h.1.change hk (g k + z) hz ho
  refine ⟨he, hv, ?_⟩
  rcases h₀ with h₀ | h₀
  · exact hv.read (leaves_live h₀)
  · rw [Tape.bump, Function.update_of_ne (show i ≠ k by omega)]
    exact ⟨(ho i (by omega)).trans h.2.1, (ho (i+1) (by omega)).trans h.2.2⟩

def decode (q c : ℕ) : Option (ZMod q) := if c = q then none else some (c : ZMod q)

theorem decode_tag [NeZero q] (c : Option (ZMod q)) : decode q (tag c) = c := by
  cases c with
  | none => simp [tag, decode]
  | some z => simp [tag, decode, (ZMod.val_lt z).ne, ZMod.natCast_zmod_val]

def pullAt (q w : ℕ) (b : Bank) (j x y c : ℕ) :=
  let r : Record (ZMod q) := ⟨j, x, y, decode q c⟩
  let d := field q w b (j+1)
  let f := gains (field q w b) r
  bump w (bump w b x (f.1 * d)) y (f.2 * d)

theorem pull_spec [NeZero q] (h : Watch w b v g t i)
    (h₀ : i ∈ leaves t ∨ cursor t ≤ i)
    (hq : q < 2 ^ w) (hb : cursor t * w ≤ b.size)
    (r : Record (ZMod q)) (hx : r.x ∈ live t) (hy : r.y ∈ live t)
    (hd : get w b (r.dst+1) = (g r.dst).val) :
    let a := pullAt q w b r.dst r.x r.y (tag r.coeff)
    a.size = b.size ∧ Watch w a v (pull v g r) t i := by
  obtain ⟨hs, hv⟩ := h.bump_spec h₀ hx hq hb ((gains v r).1 * g r.dst)
  have hy' := hv.bump_spec h₀ hy hq (hb.trans_eq hs.symm) ((gains v r).2 * g r.dst)
  have he : gains (field q w b) r = gains v r := by
    simp only [gains, field, (h.1.read hx).1, (h.1.read hy).1, ZMod.natCast_zmod_val]
  have hg : field q w b (r.dst+1) = g r.dst := by rw [field, hd, ZMod.natCast_zmod_val]
  simp only [pullAt, decode_tag, hg, he]
  exact ⟨hy'.1.trans hs, hy'.2⟩

end DyadicRank.StoredBit.Stream
