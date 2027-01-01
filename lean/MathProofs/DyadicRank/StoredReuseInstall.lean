import MathProofs.DyadicRank.StoredReuseLayout

/-! Place four words per descriptor in a dirty bank. Working backwards
over the supplied commands gives each successor directly. -/
noncomputable section
namespace DyadicRank.StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream
variable {q w r : ℕ} {b c : Bank} {p t : Code (ZMod q)} {u : Cmd (ZMod q)}

def install (w : ℕ) (b : Bank) (p : Code (ZMod q)) : Code (ZMod q) → ℕ → Bank
  | [], _ => b
  | u :: t, r =>
    let j := slot p t u
    write w [r,left u,right u,param u] (j-4) (install w b p t j)

theorem cursor_le (p ts : Code (ZMod q)) : cursor p ≤ cursor (ts ++ p) := by
    induction ts with
    | nil => exact le_rfl
    | cons a ts ih =>
      have := start_le a (cursor (ts ++ p))
      rw [List.cons_append,cursor]
      omega

theorem Ready.keep (h : Ready w b p t r) (hs : spaced p t)
    (he : ∀ i, cursor p ≤ i → i < cursor (t ++ p) → get w c i = get w b i) :
    Ready w c p t r := by
  induction t generalizing r with
  | nil => trivial
  | cons u t ih =>
    have := hs.2
    have := cursor_le p t
    rw [slot_end] at he
    exact ⟨ih h.1 hs.1 (fun i hi hj => he i hi (by omega)),
      h.2.keep hs.min (fun i hi hj => he i (by omega) (by omega))⟩

theorem head_fit [NeZero q] (hq : q < 2^w) (h : legal ((u :: t) ++ p))
    (hs : spaced p (u :: t)) (hc : cursor ((u :: t) ++ p) < 2^w) (hr : r < 2^w) :
    ∀ z ∈ [r,left u,right u,param u], z < 2^w := by
  have hl := hs.2
  rw [slot_end] at hc
  have hv (z : ZMod q) := (ZMod.val_lt z).trans hq
  cases u with
  | leaf g z => simp [left,right,param,hr,hv]
  | gate a =>
    have hx := bounds (t := t ++ p) h.2.1
    have hy := bounds (t := t ++ p) h.2.2
    have ht : tag a.coeff < 2^w := by
      cases a.coeff with
      | none => exact hq
      | some z => exact hv z
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true,left,right,param]
    exact ⟨hr,by omega,by omega,ht⟩

theorem install_spec [NeZero q] (hq : q < 2^w) (h : legal (t ++ p))
    (hs : spaced p t) (hc : cursor (t ++ p) < 2^w) (hb : cursor (t ++ p)*w ≤ b.size)
    (hr : r < 2^w) :
    let a := install w b p t r
    a.size = b.size ∧ Ready w a p t r ∧ ∀ i < cursor p, get w a i = get w b i := by
  induction t generalizing r with
  | nil => exact ⟨rfl,trivial,fun _ _ => rfl⟩
  | cons u t ih =>
    have hl := hs.2
    have hm := hs.min
    have hp := head_fit hq h hs hc hr
    rw [slot_end] at hc hb
    obtain ⟨ha,hd,ho⟩ := ih (legal_tail h) hs.1 (by omega)
      ((Nat.mul_le_mul_right w (by omega)).trans hb) (show slot p t u < 2^w by omega)
    obtain ⟨hz,he,hf⟩ := write_spec _ (i := slot p t u-4)
      (((Nat.mul_le_mul_right w (by simp only [List.length_cons,List.length_nil]; omega)).trans hb).trans_eq
        ha.symm) hp
    refine ⟨hz.trans ha,⟨hd.keep hs.1 (fun i _ hi => he i (by omega)),?_⟩,?_⟩
    · simp only [holds] at hf
      rw [show slot p t u-4+1 = slot p t u-3 by omega,
        show slot p t u-3+1 = slot p t u-2 by omega,
        show slot p t u-2+1 = slot p t u-1 by omega] at hf
      exact ⟨hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1⟩
    · have := cursor_le p t
      exact fun i hi => (he i (by omega)).trans (ho i hi)

end DyadicRank.StoredReuse.Machine
