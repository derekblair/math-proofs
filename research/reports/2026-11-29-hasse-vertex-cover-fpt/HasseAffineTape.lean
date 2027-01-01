import HasseStepActions

/-! A tape for a family of rows. A block has the same bit in every
row, but its length may grow or shrink by a fixed amount per row.
Only the semantics below expands a block. -/
namespace HasseCounting.Stack.Replay.Batch

structure Span where
  base : ℤ
  slope : ℤ
  deriving DecidableEq

namespace Span

def val (a : Span) (i : ℕ) := a.base + i * a.slope
def size (a : Span) (i : ℕ) := (a.val i).toNat
def one : Span := ⟨1,0⟩
def next (a : Span) : Span := ⟨a.base+a.slope,a.slope⟩
def fixAt (i : ℕ) (a : Span) : Span := ⟨a.val i,0⟩
def add (a b : Span) : Span := ⟨a.base+b.base,a.slope+b.slope⟩
def sub (a b : Span) : Span := ⟨a.base-b.base,a.slope-b.slope⟩
def positive (a : Span) (m : ℕ) : Bool := decide (0 < a.base ∧ 0 < a.val m)
def empty (a : Span) (m : ℕ) : Bool := decide (a.base = 0 ∧ a.val m = 0)

theorem bounds (a : Span) {i m : ℕ} (le : i ≤ m) :
    (a.base ≤ a.val i ∧ a.val i ≤ a.val m) ∨ (a.val m ≤ a.val i ∧ a.val i ≤ a.base) := by
  have h : (i : ℤ) ≤ m := by exact_mod_cast le
  have hi : (0 : ℤ) ≤ i := by positivity
  unfold val
  rcases le_total 0 a.slope with pos | neg
  · have := mul_nonneg hi pos
    have := mul_le_mul_of_nonneg_right h pos
    omega
  · have := mul_nonpos_of_nonneg_of_nonpos hi neg
    have := mul_le_mul_of_nonpos_right h neg
    omega

theorem pos {a : Span} {m i : ℕ} (ok : a.positive m = true) (le : i ≤ m) :
    0 < a.val i := by
  simp only [positive, decide_eq_true_eq] at ok
  have b := a.bounds le
  omega

theorem zero {a : Span} {m i : ℕ} (ok : a.empty m = true) (le : i ≤ m) :
    a.val i = 0 := by
  simp only [empty, decide_eq_true_eq] at ok
  have b := a.bounds le
  omega

theorem next_size (a : Span) (i : ℕ) : a.next.size i = a.size (i+1) := by
  unfold size val next
  push_cast
  congr 1
  ring

theorem fix_size (a : Span) (i : ℕ) : (a.fixAt i).size 0 = a.size i := by
  simp [size, val, fixAt]

theorem sub_val (a b : Span) (i : ℕ) : (a.sub b).val i = a.val i - b.val i := by
  unfold val sub
  ring

theorem add_size {a b : Span} {i : ℕ} (ha : 0 ≤ a.val i) (hb : 0 ≤ b.val i) :
    (a.add b).size i = a.size i + b.size i := by
  have h : (a.add b).val i = a.val i + b.val i := by unfold val add; ring
  unfold size
  omega

end Span

abbrev Tape := List (Bool × Span)

def bitsAt (i : ℕ) : Tape → List Bool
  | [] => []
  | (b,a) :: t => List.replicate (a.size i) b ++ bitsAt i t

/-- Merge equal adjacent runs when both counts are positive. -/
def push (m : ℕ) (n : Span) (b : Bool) : Tape → Tape
  | [] => [(b,n)]
  | (c,a) :: t =>
    if b = c ∧ a.positive m = true then (b,n.add a) :: t else (b,n) :: (c,a) :: t

theorem push_bits {i m : ℕ} (le : i ≤ m) {n : Span} (pos : 0 < n.val i)
    (b : Bool) (s : Tape) :
    bitsAt i (push m n b s) = List.replicate (n.size i) b ++ bitsAt i s := by
  cases s with
  | nil => rfl
  | cons x t =>
    obtain ⟨c,a⟩ := x
    rw [push]
    split
    · rename_i h
      obtain ⟨rfl,h⟩ := h
      rw [bitsAt, bitsAt, Span.add_size pos.le (Span.pos h le).le,
        List.replicate_add, List.append_assoc]
    · rfl

/-- A batch may end at a block boundary or strictly before it.
If this choice changes across the rows, decline the batch. -/
def pull (m : ℕ) (n : Span) : Tape → Option (Option Bool × Tape)
  | [] => some (none,[])
  | (b,a) :: t =>
    let r := a.sub n
    if r.empty m then some (some b,t)
    else if r.positive m then some (some b,(b,r) :: t)
    else none

theorem pull_bits {i m : ℕ} (le : i ≤ m) {n : Span} (pos : 0 < n.val i)
    {s t : Tape} {o : Option Bool} (ok : pull m n s = some (o,t)) :
    match o with
    | none => bitsAt i s = [] ∧ bitsAt i t = []
    | some b => bitsAt i s = List.replicate (n.size i) b ++ bitsAt i t := by
  cases s with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons x xs =>
    obtain ⟨b,a⟩ := x
    simp only [pull] at ok
    have diff := Span.sub_val a n i
    split at ok
    · rename_i h
      have hz := Span.zero h le
      cases ok
      have eq : a.size i = n.size i := by unfold Span.size; omega
      simp only [bitsAt, eq]
    · split at ok
      · rename_i h
        have hp := Span.pos h le
        cases ok
        have eq : a.size i = n.size i + (a.sub n).size i := by unfold Span.size; omega
        simp only [bitsAt, eq, List.replicate_add, List.append_assoc]
      · contradiction

end HasseCounting.Stack.Replay.Batch
