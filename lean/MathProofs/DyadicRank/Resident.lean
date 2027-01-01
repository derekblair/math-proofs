import MathProofs.DyadicRank.PathCopy

/-! Dictionary tests and linked key lists in one array. Each set member
has a non-null terminal address. A row descriptor holds the list head
and membership root, in that order. -/
namespace DyadicRank.Arena
open Route Heap
variable {n : ℕ} {h g : Heap n}

def addr (h : Heap n) (p : ℕ) (x : Fin n) := (h.seek (height n) x.val p).1
def test (h : Heap n) (p : ℕ) (x : Fin n) := decide (addr h p x ≠ 0)
def get (h : Heap n) (p : ℕ) (x : Fin n) := h.read (addr h p x)
def set (h : Heap n) (p : ℕ) (x : Fin n) (c : Cell) := h.put (height n) x.val p c

@[simp] theorem test_zero (h : Heap n) (x : Fin n) : test h 0 x = false := by
  simp [test,addr]

@[simp] theorem get_zero (h : Heap n) (x : Fin n) : get h 0 x = (0,0) := by
  simp [get,addr]

theorem addr_same (a : Good h) (e : Extends h g) {p : ℕ} (hp : p ≤ h.top) (x : Fin n) :
    addr g p x = addr h p x := congrArg Prod.fst (e.seek a _ _ _ hp)

theorem get_same (a : Good h) (e : Extends h g) {p : ℕ} (hp : p ≤ h.top) (x : Fin n) :
    get g p x = get h p x := by
  rw [get, addr_same a e hp]
  exact e.same _ (a.seek_le (height n) x.val p hp)

theorem set_effect (a : Good h) (p : ℕ) (x : Fin n) {c : Cell} (hc : h.fits c) :
    Effect h (set h p x c) (2*height n+1) := put_effect a _ _ _ hc

theorem addr_set (a : Good h) (p : ℕ) (x y : Fin n) {c : Cell} (hc : h.fits c) :
    let g := set h p x c
    addr g g.top y = if y = x then h.top+1 else addr h p y := by
  have he : n ≤ 2^height n := Nat.le_pow_clog (by decide) _
  simpa only [Fin.val_inj] using! h.seek_put (height n) x.val y.val p c a hc
    (x.isLt.trans_le he) (y.isLt.trans_le he)

theorem test_set (a : Good h) (p : ℕ) (x y : Fin n) {c : Cell} (hc : h.fits c) :
    let g := set h p x c
    test g g.top y = if y = x then true else test h p y := by
  simp only [test, addr_set a p x y hc]
  split <;> simp

theorem get_set (a : Good h) {p : ℕ} (hp : p ≤ h.top) (x y : Fin n) {c : Cell} (hc : h.fits c) :
    let g := set h p x c
    get g g.top y = if y = x then c else get h p y := by
  simp only [get, addr_set a p x y hc]
  split
  · exact h.tip _ _ _ _ a hc
  · exact (set_effect a p x hc).same _ (a.seek_le _ _ _ hp)

/-- Linked lists use the same cells as the branching nodes. -/
def Chain (h : Heap n) : ℕ → List (Fin n) → Prop
  | p, [] => p = 0
  | p, x::xs => p ≠ 0 ∧ (h.read p).1 = x.val ∧ Chain h (h.read p).2 xs

theorem Chain.persist (a : Good h) (e : Extends h g) {p : ℕ} (hp : p ≤ h.top)
    {xs : List (Fin n)} (b : Chain h p xs) : Chain g p xs := by
  induction xs generalizing p with
  | nil => exact b
  | cons x xs ih =>
    rw [Chain, e.same p hp]
    exact ⟨b.1,b.2.1,ih (a.cells p).2 b.2.2⟩

structure Resident (h : Heap n) (c : Cell) (r : Row n) : Prop where
  fits : h.fits c
  keys : Chain h c.1 r.keys
  seen : ∀ x, test h c.2 x = member r x

theorem resident_empty (h : Heap n) : Resident h (0,0) (Route.empty n) := by
  refine ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,rfl,?_⟩
  intro x
  simp [Route.empty,member]

theorem Resident.persist (a : Good h) (e : Extends h g) {c : Cell} {r : Row n}
    (b : Resident h c r) : Resident g c r := by
  refine ⟨e.fits b.fits,b.keys.persist a e b.fits.1,fun x => ?_⟩
  rw [← b.seen, test, addr_same a e b.fits.2]
  rfl

end DyadicRank.Arena
