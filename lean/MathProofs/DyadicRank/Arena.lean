import MathProofs.DyadicRank.RouteBudget

/-! Shared two-word cells. Addresses above n denote array entries,
zero is null, and the low range is reserved for vertex IDs. The counter
records reads and writes of the arena, including a charge for null reads. -/
namespace DyadicRank.Arena
open Route
abbrev Cell := ℕ × ℕ

structure Heap (n : ℕ) where
  data : Array Cell
  ticks : ℕ

variable {n : ℕ}
namespace Heap

def start (n : ℕ) : Heap n := ⟨#[],0⟩
def top (h : Heap n) := n + h.data.size

def read (h : Heap n) (p : ℕ) : Cell :=
  if p ≤ n then (0,0) else h.data[p-n-1]?.getD (0,0)

def fits (h : Heap n) (c : Cell) := c.1 ≤ h.top ∧ c.2 ≤ h.top

structure Good (h : Heap n) : Prop where
  cells : ∀ p, h.fits (h.read p)
  space : h.data.size ≤ h.ticks

structure Extends (h g : Heap n) : Prop where
  le : h.top ≤ g.top
  same : ∀ p, p ≤ h.top → g.read p = h.read p

variable {h g u : Heap n}

theorem Extends.refl (h : Heap n) : Extends h h := ⟨le_rfl,fun _ _ => rfl⟩

theorem Extends.trans (a : Extends h g) (b : Extends g u) : Extends h u :=
  ⟨a.le.trans b.le, fun p hp => (b.same p (hp.trans a.le)).trans (a.same p hp)⟩

theorem Extends.fits {c : Cell} (a : Extends h g) (b : h.fits c) : g.fits c :=
  ⟨b.1.trans a.le,b.2.trans a.le⟩

def push (h : Heap n) (c : Cell) : Heap n := ⟨h.data.push c, h.ticks+1⟩
def pay (h : Heap n) (q : ℕ) : Heap n := ⟨h.data,h.ticks+q⟩

@[simp] theorem top_push (h : Heap n) (c : Cell) : (h.push c).top = h.top+1 := by
  simp [top,push,Nat.add_assoc]

@[simp] theorem ticks_push (h : Heap n) (c : Cell) : (h.push c).ticks = h.ticks+1 := rfl
@[simp] theorem top_pay (h : Heap n) (q : ℕ) : (h.pay q).top = h.top := rfl
@[simp] theorem ticks_pay (h : Heap n) (q : ℕ) : (h.pay q).ticks = h.ticks+q := rfl
@[simp] theorem read_pay (h : Heap n) (q p : ℕ) : (h.pay q).read p = h.read p := rfl
@[simp] theorem null (h : Heap n) : h.read 0 = (0,0) := by simp [read]

theorem pay_ext (h : Heap n) (q : ℕ) : Extends h (h.pay q) := ⟨le_rfl,fun _ _ => rfl⟩

theorem push_ext (h : Heap n) (c : Cell) : Extends h (h.push c) := by
  refine ⟨by simp, fun p hp => ?_⟩
  unfold read
  split
  · rfl
  next he =>
    unfold top at hp
    have hi : p-n-1 < h.data.size := by omega
    simp [push,Array.getElem?_push,hi,hi.ne]

@[simp] theorem newest (h : Heap n) (c : Cell) :
    (h.push c).read (h.top+1) = c := by
  have he : h.top+1-n-1 = h.data.size := by unfold top; omega
  have hn : ¬ h.top+1 ≤ n := by unfold top; omega
  simp [read, hn, he, push]

theorem good_start (n : ℕ) : Good (start n) := by
  constructor
  · intro p
    simp [read,start,fits,top]
  · simp [start]

theorem Good.pay (a : Good h) (q : ℕ) : Good (h.pay q) :=
  ⟨a.cells,a.space.trans (Nat.le_add_right _ _)⟩

theorem Good.push (a : Good h) {c : Cell} (hc : h.fits c) : Good (h.push c) := by
  constructor
  · intro p
    by_cases hp : p ≤ h.top
    · rw [(push_ext h c).same p hp]
      exact (push_ext _ _).fits (a.cells _)
    by_cases he : p = h.top+1
    · rw [he, newest]
      exact (push_ext _ _).fits hc
    have hi : (h.push c).data.size ≤ p-n-1 := by
      simp only [Heap.push, Array.size_push]
      unfold top at *
      omega
    have hz : (h.push c).read p = (0,0) := by
      simp [read, Array.getElem?_eq_none hi]
    rw [hz]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · simpa only [Heap.push,Array.size_push] using Nat.succ_le_succ a.space

/-- Exact number of cells touched by following one root-to-leaf path.
The terminal address itself is returned without reading its payload. -/
def seek (h : Heap n) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p => (p,0)
  | d+1, k, p =>
    let z := h.read p
    let a := seek h d (k/2) (if k%2 = 0 then z.1 else z.2)
    (a.1,1+a.2)

@[simp] theorem seek_ticks (h : Heap n) (d k p : ℕ) : (h.seek d k p).2 = d := by
  induction d generalizing k p with
  | zero => rfl
  | succ d ih => simp [seek,ih,Nat.add_comm]

@[simp] theorem seek_zero (h : Heap n) (d k : ℕ) : (h.seek d k 0).1 = 0 := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [seek,ih]

theorem Good.seek_le (a : Good h) (d k p : ℕ) (hp : p ≤ h.top) :
    (h.seek d k p).1 ≤ h.top := by
  induction d generalizing k p with
  | zero => exact hp
  | succ d ih =>
    simp only [seek]
    exact ih _ _ (by split; exact (a.cells _).1; exact (a.cells _).2)

theorem Extends.seek (e : Extends h g) (a : Good h) (d k p : ℕ) (hp : p ≤ h.top) :
    g.seek d k p = h.seek d k p := by
  induction d generalizing k p with
  | zero => rfl
  | succ d ih =>
    simp only [Heap.seek, e.same p hp]
    rw [ih _ _ (by split; exact (a.cells _).1; exact (a.cells _).2)]

end Heap
end DyadicRank.Arena
