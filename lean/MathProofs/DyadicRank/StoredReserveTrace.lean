import MathProofs.DyadicRank.StoredReserveSlices

/-! Adaptive access programs. The logical execution determines the
bill on the branch actually taken. Its response and all final banks
are reproduced by the absolute-address execution. -/
noncomputable section
namespace DyadicRank.StoredReserve
open Arena (Word)
open Batch (bits lt_two_pow)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)

inductive Program (ws : List ℕ) (R : Type) where
  | done (value : R)
  | read (i : Fin ws.length) (j w : ℕ) (room : j+w ≤ ws[i.val]) (more : Word w → Program ws R)
  | write (i : Fin ws.length) (j w : ℕ) (room : j+w ≤ ws[i.val]) (x : Word w) (more : Program ws R)

variable {R : Type} {ws : List ℕ} {A k : ℕ} {d : Bank} {f : Files ws}

def localRun (A : ℕ) : Program ws R → Files ws → R × Files ws × ℕ
  | .done v, f => (v,f,0)
  | .read i j w _ more, f =>
    let t := localRun A (more (load w j (f i))) f
    (t.1,t.2.1,accessFee A ws.length i.val w+t.2.2)
  | .write i j w _ x more, f =>
    let t := localRun A more (replace f i j x)
    (t.1,t.2.1,accessFee A ws.length i.val w+t.2.2)

def absolute (ps : List (Span A)) : Program ws R → Bank → R × Bank × ℕ
  | .done v, d => (v,d,0)
  | .read i j w _ more, d =>
    let z := readAt ps i j w d
    let t := absolute ps (more z.1) d
    (t.1,t.2.1,z.2+t.2.2)
  | .write i j _ _ x more, d =>
    let z := writeAt ps i j x d
    let t := absolute ps more z.1
    (t.1,t.2.1,z.2+t.2.2)

theorem absolute_spec (ha : k+ws.sum < 2^A) (p : Program ws R) (h : Image k ws f d) :
    let q := localRun A p f
    let z := absolute (plan A ws (addr A k)).spans p d
    z.1 = q.1 ∧ Image k ws q.2.1 z.2.1 ∧ Window k (k+ws.sum) d z.2.1 ∧ z.2.2 = q.2.2 := by
  induction p generalizing f d with
  | done v => exact ⟨rfl,h,Window.refl _ _ _,rfl⟩
  | read i j w room more ih =>
    obtain ⟨hv,hi,hw,hc⟩ := ih (load w j (f i)) h
    have hr := (h.view i).read (room.trans_eq (h.size i).symm)
    dsimp only [localRun,absolute]
    rw [readAt_eq ha i room]
    dsimp only
    rw [hr]
    exact ⟨hv,hi,hw,congrArg (accessFee A ws.length i.val w + ·) hc⟩
  | write i j w room x more ih =>
    obtain ⟨he,hf⟩ := h.replace_word i room x
    obtain ⟨hv,hi,hw,hc⟩ := ih hf
    dsimp only [localRun,absolute]
    rw [writeAt_eq ha i room]
    exact ⟨hv,hi,he.trans hw,congrArg (accessFee A ws.length i.val w + ·) hc⟩

theorem after_install (hd : k+ws.sum ≤ d.size) (p : Program ws R) :
    let A := bits d.size
    let q := localRun A p (emptyFiles ws)
    let t := install k ws d
    let z := absolute (plan A ws (addr A k)).spans p t.2.1
    z.1 = q.1 ∧ Image k ws q.2.1 z.2.1 ∧ Window k (k+ws.sum) d z.2.1 ∧
      t.2.2+z.2.2 = fee A ws.length ws.sum + q.2.2 := by
  obtain ⟨_,he,_,hf⟩ := install_spec hd
  obtain ⟨hv,hi,hw,hc⟩ := absolute_spec (hd.trans_lt (lt_two_pow _)) p (installed hd)
  exact ⟨hv,hi,he.trans hw,congrArg₂ Nat.add hf hc⟩

/-- The physical client holds on to the same plan across the guard,
sweep and every subsequent command. It never extracts an array. -/
def execute (k : ℕ) (d : Bank) (p : Program ws R) : Option R × Bank × ℕ :=
  let c := addr (bits d.size) k
  let z := plan (bits d.size) ws c
  let g := checkEnd d.size z.stop
  if g.1 then
    let t := sweep c z.stop d
    let v := absolute z.spans p t.bank
    (some v.1,v.2.1,z.fee+g.2+t.cost+v.2.2)
  else (none,d,z.fee+g.2)

theorem execute_short (h : d.size < k+ws.sum) (p : Program ws R) :
    execute k d p = (none,d,checkFee (bits d.size) ws.length) := by
  obtain ⟨hg,hc⟩ := check_spec (lt_two_pow d.size) ws k
  simp only [execute,hg,decide_eq_true_eq,ite_eq_right (not_le.mpr h),hc]

theorem execute_spec (hd : k+ws.sum ≤ d.size) (p : Program ws R) :
    let q := localRun (bits d.size) p (emptyFiles ws)
    let z := execute k d p
    z.1 = some q.1 ∧ Image k ws q.2.1 z.2.1 ∧ Window k (k+ws.sum) d z.2.1 ∧
      z.2.2 = fee (bits d.size) ws.length ws.sum + q.2.2 := by
  have hg := (check_spec (lt_two_pow d.size) ws k).1
  obtain ⟨hv,hi,hw,hc⟩ := after_install hd p
  simp only [execute,install,hg,decide_eq_true_eq,ite_eq_left hd] at hv hi hw hc ⊢
  exact ⟨congrArg some hv,hi,hw,hc⟩

end DyadicRank.StoredReserve
