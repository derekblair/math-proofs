import MathProofs.DyadicRank.SlabEdit

/-! Commands on one bit bank. The cursor is read once per claim.
An idle release stops after reading the addressed page. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Route (Input)
open Cache.Slots.Deferred (cursorWidth)
variable {n m k : ℕ} {orig a : Bank} {r : PageStore n m} {s : Pages n m}

def claim (m k : ℕ) (a : Bank) (N : Input n) (p : ℕ) :
    Option (Fin m × ℕ × ℕ) × Bank :=
  let j := top n m k a
  match nextId m (idsAt n m k) j a with
  | none => (none,a)
  | some i =>
    match acquire (page n k a i) 0 N p with
    | (none,_) => (none,a)
    | (some c,x) => (some (i,c),setTop n m k (setPage k a i x) (j+1))

def drop (n k : ℕ) (a : Bank) (i : Fin m) : Bool × Bank :=
  match release (page n k a i) 0 with
  | (false,_) => (false,a)
  | (true,x) =>
    let j := top n m k a - 1
    let b := setPage k a i x
    (true,setTop n m k (setId n k b j i) j)

theorem Mirror.claim (h : Mirror k orig a r) (N : Input n) (p : ℕ) :
    (Slab.claim m k a N p).1 = (r.claim N p).1 ∧
      Mirror k orig (Slab.claim m k a N p).2 (r.claim N p).2 := by
  have he : nextId m (idsAt n m k) (top n m k a) a = r.stack.peek := h.peek_eq
  simp only [Slab.claim,PageStore.claim,he]
  cases r.stack.peek with
  | none => exact ⟨rfl,h⟩
  | some i =>
    simp only [h.page_eq,h.top_eq]
    cases acquire (r.read i) 0 N p with
    | mk o x =>
      cases o with
      | none => exact ⟨rfl,h⟩
      | some c => exact ⟨rfl,(h.setPage i x).setTop (r.cursor.val+1)⟩

theorem Mirror.drop (h : Mirror k orig a r) (hr : Backed r s) (i : Fin m) :
    (Slab.drop n k a i).1 = (r.retire i).1 ∧
      Mirror k orig (Slab.drop n k a i).2 (r.retire i).2 := by
  rw [Slab.drop,h.page_eq,PageStore.retire]
  cases release (r.read i) 0 with
  | mk ok x =>
    cases ok with
    | false => exact ⟨rfl,h⟩
    | true =>
      obtain ⟨xs,hx⟩ := hr.sound
      have he := hx.stack.endAt
      rw [← hr.stack] at he
      change r.cursor.val + xs.length = m at he
      have hj : r.cursor.val-1 < m := by have := i.isLt; omega
      rw [h.top_eq]
      exact ⟨rfl,((h.setPage i x).setId hj i).setTop (r.cursor.val-1)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
