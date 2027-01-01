import MathProofs.HasseJump.Coded

/-!
Binary scores in the tree encoding. Least significant bit first, with
arbitrary high zero padding. A single scan computes both sum and comparison.
-/
namespace HasseJump.Binary
open HasseTreedepth Param

abbrev Word := List Bool
def value : Word → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * value l

theorem value_append (x y : Word) :
    value (x ++ y) = value x + 2 ^ x.length * value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih => simp only [List.cons_append, value, ih, List.length_cons, pow_succ]; ring

def low (x : Word) (k : ℕ) := value (x.take k)

theorem low_succ (x : Word) (k : ℕ) :
    low x (k+1) = low x k + 2^k * (x.getD k false).toNat := by
  induction k generalizing x with
  | zero => cases x <;> simp [low, value, List.getD]
  | succ k ih =>
    cases x with
    | nil => simp [low, List.getD]
    | cons b x =>
      unfold low at *
      simp only [List.take_succ_cons, value, ih x, List.getD, List.getElem?_cons_succ,
        pow_succ]
      ring

theorem low_lt (x : Word) (k : ℕ) : low x k < 2^k := by
  induction k with
  | zero => simp [low, value]
  | succ k ih =>
    rw [low_succ, pow_succ]
    cases x.getD k false <;> simp <;> omega

abbrev Acc := Word × Bool × Bool
def total (x y c : Bool) := x.toNat + y.toNat + c.toNat

def step (x y : Word) (a : Acc) (k : ℕ) : Acc :=
  let u := x.getD k false
  let v := y.getD k false
  let t := total u v a.2.1
  (a.1 ++ [decide (t % 2 = 1)], decide (2 ≤ t), bif u then v && a.2.2 else v || a.2.2)

def scan (x y : Word) (k : ℕ) : Acc :=
  (List.range k).foldl (step x y) ([], false, true)

theorem scan_succ (x y : Word) (k : ℕ) :
    scan x y (k+1) = step x y (scan x y k) k := by
  simp [scan, List.range_succ]

theorem scan_length (x y : Word) (k : ℕ) : (scan x y k).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scan_succ, step, ih]

theorem scan_sum (x y : Word) (k : ℕ) :
    value (scan x y k).1 + 2^k * (scan x y k).2.1.toNat = low x k + low y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan_succ, low_succ, low_succ]
    simp only [step, value_append, scan_length, value, pow_succ]
    cases x.getD k false <;> cases y.getD k false <;>
      cases h : (scan x y k).2.1 <;> simp [h, total] at * <;> omega

theorem scan_le (x y : Word) (k : ℕ) :
    (scan x y k).2.2 = true ↔ low x k ≤ low y k := by
  induction k with
  | zero => exact iff_of_true rfl (le_refl 0)
  | succ k ih =>
    have hx := low_lt x k
    have hy := low_lt y k
    rw [scan_succ, low_succ, low_succ]
    simp only [step]
    cases x.getD k false <;> cases y.getD k false <;> simp [ih] <;> omega

def width (x y : Word) := max x.length y.length
def add (x y : Word) : Word :=
  let a := scan x y (width x y)
  a.1 ++ [a.2.1]
def larger (x y : Word) := bif (scan x y (width x y)).2.2 then y else x
def best (xs : List Word) := xs.foldl larger []

theorem value_add (x y : Word) : value (add x y) = value x + value y := by
  simpa [add, value_append, scan_length, value, low, width,
    List.take_of_length_le (le_max_left x.length y.length),
    List.take_of_length_le (le_max_right x.length y.length)] using scan_sum x y (width x y)

theorem value_larger (x y : Word) : value (larger x y) = max (value x) (value y) := by
  have h := scan_le x y (width x y)
  simp only [low, width, List.take_of_length_le (le_max_left x.length y.length),
    List.take_of_length_le (le_max_right x.length y.length)] at h
  unfold larger width
  cases he : (scan x y (max x.length y.length)).2.2 <;> simp_all [max_def]

theorem value_fold (xs : List Word) (a : Word) :
    value (xs.foldl larger a) = (xs.map value).foldl max (value a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [ih, value_larger]

theorem value_best (xs : List Word) : value (best xs) = maxList (xs.map value) :=
  value_fold xs []

end HasseJump.Binary
