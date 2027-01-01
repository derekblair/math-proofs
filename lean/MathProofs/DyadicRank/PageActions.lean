import MathProofs.DyadicRank.PageStore

/-! Implement both commands directly on the backing words. No
decoding on a full-table refusal and no write on a failed release. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n m : ℕ} {s : Pages n m} {r : PageStore n m}

def PageStore.claim (r : PageStore n m) (N : Input n) (p : ℕ) :
    Option (Fin m × ℕ × ℕ) × PageStore n m :=
  match r.stack.peek with
  | none => (none,r)
  | some i =>
    match acquire (r.read i) 0 N p with
    | (none,_) => (none,r)
    | (some c,b) => (some (i,c),r.put i b r.stack.pop)

def PageStore.retire (r : PageStore n m) (i : Fin m) : Bool × PageStore n m :=
  match release (r.read i) 0 with
  | (false,_) => (false,r)
  | (true,b) => (true,r.put i b (r.stack.push i))

theorem Backed.claim (h : Backed r s) (N : Input n) (p : ℕ) :
    (r.claim N p).1 = (openPage s N p).1 ∧
      Backed (r.claim N p).2 (openPage s N p).2 := by
  have hs : Sound (openPage s N p).2 := (pageStep_spec h.sound (.put N p)).1
  rw [PageStore.claim,h.stack,openPage]
  rw [openPage] at hs
  cases he : s.stack.peek with
  | none => exact ⟨rfl,h⟩
  | some i =>
    simp only [he] at hs
    simp only [h.read]
    cases ha : acquire (s.atPage i) 0 N p with
    | mk o b =>
      rw [ha] at hs
      cases o with
      | none => exact ⟨rfl,h⟩
      | some c => exact ⟨rfl,h.put (i := i) (a := b) (u := s.stack.pop) hs⟩

theorem Backed.retire (h : Backed r s) (i : Fin m) :
    (r.retire i).1 = (closePage s i).1 ∧ Backed (r.retire i).2 (closePage s i).2 := by
  have hs := (h.sound.closed i).1
  rw [PageStore.retire,h.read,h.stack,closePage]
  rw [closePage] at hs
  cases he : release (s.atPage i) 0 with
  | mk ok b =>
    rw [he] at hs
    cases ok with
    | false => exact ⟨rfl,h⟩
    | true => exact ⟨rfl,h.put (i := i) (a := b) (u := s.stack.push i) hs⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
