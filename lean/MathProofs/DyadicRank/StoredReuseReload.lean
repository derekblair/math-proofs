import MathProofs.DyadicRank.StoredReuseInstall
import MathProofs.DyadicRank.StoredReusePlay

/-! The port values may change between calls. Filling ordinary input
pairs below the same boundary preserves the installed chain. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w r : ℕ} {b : Bank} {p p' t : Code (ZMod q)}

theorem fill_above [NeZero q] (hq : q < 2^w) (hp : records p = [])
    (h : legal p) (hc : cursor p < 2^w) (hb : cursor p*w ≤ b.size) :
    ∀ i, cursor p ≤ i → get w (fill w b p).bank i = get w b i := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons u p ih =>
    cases u with
    | gate a => simp [records] at hp
    | leaf g z =>
      have ht : legal p := h
      simp only [cursor, dst] at hb hc ⊢
      have he : cursor p*w ≤ b.size :=
        (Nat.mul_le_mul_right w (by omega)).trans hb
      have hf := (fill_spec hq ht (by omega) he).1
      obtain ⟨ha,_,ho⟩ := set_spec (((Nat.mul_le_mul_right w
        (show cursor p + g + 1 ≤ cursor p + g + 2 by omega)).trans hb).trans_eq hf.symm)
          ((ZMod.val_lt z).trans hq)
      obtain ⟨_,_,ho'⟩ := set_spec (hb.trans_eq (ha.trans hf).symm) (Nat.two_pow_pos w)
      intro i hi
      have hi' := (info w b p).1
      simp only [fill,issue,fields,start,write,hi']
      exact (ho' i (by omega)).trans ((ho i (by omega)).trans (ih hp ht (by omega) he i (by omega)))

theorem same_cursor (he : cursor p' = cursor p) (t : Code (ZMod q)) :
    cursor (t ++ p') = cursor (t ++ p) := by
  induction t with
  | nil => exact he
  | cons u t ih => rw [List.cons_append, List.cons_append, cursor, cursor, ih]

theorem same_layout (he : cursor p' = cursor p) (hs : spaced p t) (hd : Ready w b p t r) :
    entry p' t r = entry p t r ∧ spaced p' t ∧ Ready w b p' t r := by
  induction t generalizing r with
  | nil => exact ⟨rfl,trivial,trivial⟩
  | cons u t ih =>
    have hj : slot p' t u = slot p t u := by rw [slot,slot,same_cursor he]
    obtain ⟨ha,hg,hk⟩ := ih hs.1 hd.1
    rw [entry,entry,spaced,Ready,hj,same_cursor he]
    exact ⟨ha,⟨hg,hs.2⟩,hk,hd.2⟩

theorem reload [NeZero q] (hq : q < 2^w) (hp : records p' = [])
    (h : legal p') (hc : cursor p' < 2^w) (hb : cursor p'*w ≤ b.size)
    (he : cursor p' = cursor p) (hs : spaced p t) (hd : Ready w b p t 0) :
    let a := (fill w b p').bank
    a.size = b.size ∧ entry p' t 0 = entry p t 0 ∧ spaced p' t ∧
      View w a (values p') (fun _ => 0) p' ∧ Ready w a p' t 0 := by
  obtain ⟨ha,hv⟩ := fill_spec hq h hc hb
  obtain ⟨hi,hs',hd'⟩ := same_layout he hs hd
  exact ⟨ha,hi,hs',hv,hd'.keep hs' (fun i hk _ => fill_above hq hp h hc hb i hk)⟩

end DyadicRank.StoredReuse.Machine
