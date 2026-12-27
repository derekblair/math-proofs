import MathProofs.DyadicRank.PageActions
import MathProofs.DyadicRank.PageBoot

/-! The cursor counts live pages, so the stop test needs no scan.
The representation and the bit count persist across all commands. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n m : ℕ} {s : Pages n m} {r : PageStore n m}

def PageStore.step (r : PageStore n m) : PageOp n m → PageStore n m
  | .put rows q => (r.claim rows q).2
  | .drop i => (r.retire i).2

def PageStore.run (r : PageStore n m) (ops : List (PageOp n m)) := ops.foldl PageStore.step r

theorem Backed.run (h : Backed r s) (ops : List (PageOp n m)) :
    Backed (r.run ops) (pageRun s ops) := by
  induction ops generalizing r s with
  | nil => exact h
  | cons op ops ih =>
    have he : Backed (r.step op) (pageStep s op) := by
      cases op with
      | put rows q => exact (h.claim rows q).2
      | drop i => exact (h.retire i).2
    exact ih he

theorem Backed.full (h : Backed r s) : AllBusy s ↔ r.cursor.val = m := by
  obtain ⟨xs,hx⟩ := h.sound
  have he := hx.stack.endAt
  rw [← h.stack] at he
  change r.cursor.val + xs.length = m at he
  rw [hx.allBusy]
  cases xs with
  | nil => exact iff_of_true rfl (by simpa using he)
  | cons i xs =>
    rw [List.length_cons] at he
    exact iff_of_false (by simp) (by omega)

theorem Backed.refusal (h : Backed r s) (N : Input n) (p : ℕ) :
    (r.claim N p).1 = none ↔ r.cursor.val = m := by
  rw [(h.claim N p).1,h.sound.rejected,h.full]

theorem Backed.accept (h : Backed r s) (hf : r.cursor.val ≠ m) (N : Input n) (p : ℕ) :
    ∃ i t b, (r.claim N p).1 = some (i,fees N p) ∧
      Backed (r.claim N p).2 b ∧ Held b i t N p := by
  have hn := mt h.full.mp hf
  obtain ⟨xs,hx⟩ := h.sound
  cases xs with
  | nil => exact (hn (hx.allBusy.mpr rfl)).elim
  | cons i xs =>
    obtain ⟨b,t,he,_,ht,_⟩ := hx.openPage N p
    obtain ⟨hc,hb⟩ := h.claim N p
    rw [he] at hc hb
    exact ⟨i,t,b,hc,hb,ht⟩

theorem boot_run (n m : ℕ) :
    ∃ r, boot n m = some (r,startup n m) ∧ ∀ ops : List (PageOp n m),
      (r.run ops).bits = m*(pageBits n + cursorWidth m) + cursorWidth m ∧
      ∀ (N : Input n) (p : ℕ), ((r.run ops).claim N p).1 = none ↔
        (r.run ops).cursor.val = m := by
  obtain ⟨r,s,he,_,_,h⟩ := boot_spec n m
  exact ⟨r,he,fun ops => ⟨(h.run ops).bits,(h.run ops).refusal⟩⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
