import MathProofs.DyadicRank.StoredPassResult
import MathProofs.DyadicRank.StoredLookupSearch

/-! Reuse the selector's key file for support queries. A safe execution
preserves each word absent from the write trace, even when a read of
that word determines the continuation. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank put)
open Arena (narrow narrow_ok)
open Site Action

variable {l : Frame} {b : Bank} {s t : Site}

theorem put_keeps (hb : limit l ≤ b.size) (hs : Fits l.a l.m s)
    (ht : Fits l.a l.m t) (hne : s ≠ t) (v : ℕ) :
    let a := (put l.w (start l t) (narrow l.w v) b).1
    limit l ≤ a.size ∧ peek l a s = peek l b s := by
  let u := narrow l.w v
  have hu : narrow l.w u.val = u := Fin.ext (narrow_ok _ _ u.isLt)
  have hi : Image l (peek l b) b := ⟨hb,fun _ _ => rfl⟩
  have hg := (put_image hi ht u.isLt).2
  rw [hu] at hg
  exact ⟨hg.room,(hg.view s hs).trans (Function.update_of_ne hne _ _)⟩

theorem execute_keeps {α : Type} {c : Code α} (hb : limit l ≤ b.size)
    (hs : Fits l.a l.m s) (ht : Safe l.a l.m (execute l c b).log)
    (hn : wr s ∉ (execute l c b).log) :
    peek l (execute l c b).bank s = peek l b s := by
  induction c generalizing b with
  | done => rfl
  | read t f ih =>
    simp only [execute] at ht hn ⊢
    exact ih _ hb (fun u h => ht u (List.mem_cons_of_mem _ h))
      (fun h => hn (List.mem_cons_of_mem _ h))
  | write t v k ih =>
    simp only [execute] at ht hn ⊢
    have he : s ≠ t := fun h => hn (List.mem_cons.mpr (Or.inl (congrArg wr h)))
    obtain ⟨hr,hg⟩ := put_keeps hb hs (ht _ List.mem_cons_self) he v
    exact (ih hr (fun u h => ht u (List.mem_cons_of_mem _ h))
      (fun h => hn (List.mem_cons_of_mem _ h))).trans hg

theorem trace_keys (q a i : ℕ) (cs : List (List ℕ)) (b : Array ℕ) (p r : ℕ) :
    wr (key i) ∉ trace q a cs b p r := by
  induction cs generalizing b p r with
  | nil => simp [trace]
  | cons c cs ih =>
    have hh : wr (key i) ∉ hits a p c := by
      intro h
      obtain ⟨⟨k,j⟩,_,hj⟩ := List.mem_flatMap.mp h
      simp at hj
    have hl : wr (key i) ∉ load a p c cs := by
      cases cs <;> simp [load,hh]
    have hv (j : ℕ) : wr (key i) ∉ save a r j := by
      simp [save]
    simp only [trace]
    split
    · simp [hl,seek,ih]
    · simp [hl,hv,seek,ih]

theorem kept_keys {q w base : ℕ} [Fact q.Prime] {xs : List ℕ} {N : Rows} {t : Shore}
    (hd : xs.Nodup) (hn : simple N xs) (hw : q ≤ 2^w) (hb : Input N t xs base w b) :
    let l := layout N t xs base w
    Lookup.Packed base w (run q l b).bank (orderedKeys (keys N t xs)) := by
  intro l i hi
  have hs : Fits l.a l.m (key i) := by
    rw [orderedKeys,List.length_mergeSort] at hi
    exact hi
  have he : (run q l b).log = startup xs.length ++ traffic q N t xs :=
    (run_spec hd hn hw hb).2.2.1
  have ht : Safe l.a l.m (run q l b).log := by
    rw [he]
    exact together (startup_safe l.a l.m) (traffic_safe (q := q) t hd hn)
  have hk : wr (key i) ∉ (run q l b).log := by
    rw [he]
    intro h
    rcases List.mem_append.mp h with h|h
    · simp [startup] at h
    · unfold traffic at h
      exact trace_keys _ _ _ _ _ _ _ h
  exact (execute_keeps (c := launch q l.a l.m) hb.room hs ht hk).trans
    (Lookup.of_file hb.sorted i hi)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
