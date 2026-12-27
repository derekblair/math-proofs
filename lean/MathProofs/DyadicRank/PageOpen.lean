import MathProofs.DyadicRank.PageArray

/-! A pop needs no graph-dependent fit test. The local acquisition
retains its defensive checks. A failed attempt commits no edit. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n m p : ℕ} {s r : Pages n m} {i : Fin m} {xs : List (Fin m)}
variable {N : Input n} {t : Ticket n}

def openPage (s : Pages n m) (N : Input n) (p : ℕ) :
    Option (Fin m × ℕ × ℕ) × Pages n m :=
  match s.stack.peek with
  | none => (none,s)
  | some i =>
    match acquire (s.atPage i) 0 N p with
    | (none,_) => (none,s)
    | (some c,b) => (some (i,c),s.edit i b s.stack.pop)

structure Held (s : Pages n m) (i : Fin m) (t : Ticket n) (N : Input n) (p : ℕ) : Prop where
  reader : Resident (s.atPage i) 0 t N p
  heads : t.h0.val = 0
  data : t.d0.val = 0

def PackedOut (s : Pages n m) := ∀ i, slot (s.atPage i) 0 ≠ none

theorem Inventory.openPage (h : Inventory s (i :: xs)) (N : Input n) (p : ℕ) :
    ∃ r t, Bitmap.openPage s N p = (some (i,fees N p),r) ∧
      Inventory r xs ∧ Held r i t N p ∧
      ∀ j, j ≠ i → r.atPage j = s.atPage j := by
  obtain ⟨he,hp⟩ := h.stack.take
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp h.distinct
  obtain ⟨b,t,hb,ha,hr,hh,hu⟩ :=
    page_acquire (h.pages i) ((h.free i).mpr (by simp)) N p
  refine ⟨s.edit i b s.stack.pop,t,?_,?_,?_,fun _ hj => h.away hj b _⟩
  · simp only [Bitmap.openPage,he,hb]
  · apply h.edit hp hd ha
    · simp [hr.ticket,hn]
    · intro j hj
      simp [hj]
  · exact ⟨by rw [h.here]; exact hr,hh,hu⟩

theorem Inventory.packed (h : Inventory s xs) : PackedOut s ↔ xs = [] := by
  cases xs with
  | nil => exact iff_of_true (fun i he => by simpa using (h.free i).mp he) rfl
  | cons i xs =>
    exact iff_of_false (fun hf => hf i ((h.free i).mpr (by simp))) (by simp)

theorem Sound.rejected (h : Sound s) (N : Input n) (p : ℕ) :
    (openPage s N p).1 = none ↔ PackedOut s := by
  obtain ⟨xs,hx⟩ := h
  rw [hx.packed]
  cases xs with
  | nil => simp [openPage,hx.stack.empty]
  | cons i xs =>
    obtain ⟨r,t,he,_⟩ := hx.openPage N p
    simp [he]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
