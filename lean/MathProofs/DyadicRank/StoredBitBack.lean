import MathProofs.DyadicRank.StoredBitPull
import MathProofs.DyadicRank.StoredBitFill

/-! Playback follows packed predecessor words. Its fuel is the number
of operations, excluding all skipped arrays and literal pairs. -/
noncomputable section
namespace DyadicRank.StoredBit.Stream
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredUniform
variable {q w i k : ℕ} {b : Bank} {t : Code (ZMod q)} {v g : ℕ → ZMod q}

def back (q w : ℕ) : ℕ → ℕ → Bank → Bank × ℕ
  | 0, _, a => (a, 0)
  | n+1, j, a =>
    let p := get w a (j-4)
    let x := get w a (j-3)
    let y := get w a (j-2)
    let c := get w a (j-1)
    let z := back q w n p (pullAt q w a j x y c)
    (z.1, access (decode q c) + z.2)

theorem back_spec [NeZero q] (hq : q < 2 ^ w) (h : legal t)
    (hb : cursor t * w ≤ b.size) (hv : Watch w b v g t i)
    (hi : i ∈ leaves t ∨ cursor t ≤ i) :
    let z := back q w (records t).length (top t) b
    get w z.1 i = (v i).val ∧ get w z.1 (i+1) = (sweep v (records t) g i).val ∧
      z.2 + 1 = reverseAccesses (records t) := by
  induction t generalizing b g with
  | nil => exact ⟨hv.2.1, hv.2.2, rfl⟩
  | cons u t ih =>
    have hs := start_le u (cursor t)
    have hc : cursor t * w ≤ b.size := by
      rw [cursor] at hb
      exact (Nat.mul_le_mul_right _ (by omega)).trans hb
    have ho : i ∈ leaves t ∨ cursor t ≤ i := by
      rcases hi with hi | hi
      · cases u with
        | leaf gap z =>
          rw [leaves, Finset.mem_insert] at hi
          rcases hi with hi | hi
          · exact .inr (by omega)
          · exact .inl hi
        | gate a => exact .inl hi
      · rw [cursor] at hi
        exact .inr (by omega)
    have hw : Watch w b v g t i := ⟨hv.1.1, hv.2⟩
    cases u with
    | leaf => exact ih h hc hw ho
    | gate a =>
      rw [legal] at h
      let r := recOf a (cursor t)
      obtain ⟨he, hr⟩ := pull_spec hw ho hq hc r h.2.1 h.2.2 hv.1.2.2.2
      obtain ⟨hx, hy, hz⟩ := ih h.1 (hc.trans_eq he.symm) hr ho
      have hh := hv.1.2.1
      simp only [header] at hh
      simp only [records, top, List.length_cons, back, dst, Nat.add_sub_cancel,
        show cursor t + a.gap + 4 - 3 = cursor t + a.gap + 1 by omega,
        show cursor t + a.gap + 4 - 2 = cursor t + a.gap + 2 by omega,
        show cursor t + a.gap + 4 - 1 = cursor t + a.gap + 3 by omega,
        hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, decode_tag, sweep, reverseAccesses]
      exact ⟨hx, hy, (Nat.add_assoc (access a.coeff) _ 1).trans (congrArg (access a.coeff + ·) hz)⟩

def play (w : ℕ) (b : Bank) (t : Code (ZMod q)) (k : ℕ) :=
  let s := fill w b t
  back q w s.count s.link (set w s.bank (k+1) (1 : ZMod q).val)

theorem play_spec [NeZero q] (hq : q < 2 ^ w) (h : legal t)
    (hc : cursor t < 2 ^ w) (hb : cursor t * w ≤ b.size) (hk : k ∈ live t)
    (hi : i ∈ leaves t) :
    let z := play w b t k
    field q w z.1 i * field q w z.1 (i+1) = mark i t k ∧
      z.2 + 1 = reverseAccesses (records t) := by
  obtain ⟨he, hv⟩ := fill_spec hq h hc hb
  have hm := hb.trans_eq he.symm
  have hl := bounds hk
  obtain ⟨hs, hz, ho⟩ := set_spec ((Nat.mul_le_mul_right w hl.2).trans hm)
    ((ZMod.val_lt (1 : ZMod q)).trans hq)
  have hu : Function.update (fun _ : ℕ => (0 : ZMod q)) k 1 = seed k (ZMod q) := by
    funext j
    by_cases hj : j = k <;> simp [seed, hj]
  have hv' := hv.change hk 1 hz ho
  rw [hu] at hv'
  have hw := back_spec hq h (hm.trans_eq hs.symm)
    ⟨hv', hv'.read (leaves_live hi)⟩ (.inl hi)
  obtain ⟨-, hp, hn⟩ := info w b t
  simp only [play, hn, hp, field, hw.1, hw.2.1, ZMod.natCast_zmod_val]
  exact ⟨weighted h hi hk, hw.2.2⟩

end DyadicRank.StoredBit.Stream
