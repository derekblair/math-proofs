import Lean
namespace Min11Capacity

def countOff : List Bool → Int
  | [] => 0
  | x :: xs => (if x then 1 else 0) + countOff xs

def fits : List Bool → Int → Bool
  | [], b => decide (0 ≤ b)
  | x :: xs, b =>
    if b < 0 then false else fits xs (if x then b - 1 else b)

theorem count_bounds (xs : List Bool) :
    0 ≤ countOff xs ∧ countOff xs ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp [countOff]
  | cons x xs ih =>
    cases x <;> simp [countOff] <;> omega

theorem fits_iff (xs : List Bool) (b : Int) :
    fits xs b = true ↔ countOff xs ≤ b := by
  induction xs generalizing b with
  | nil => simp [fits, countOff]
  | cons x xs ih =>
    have h := (count_bounds xs).1
    by_cases hneg : b < 0
    · cases x <;> simp [fits, countOff, hneg] <;> omega
    · cases x <;> simp [fits, countOff, hneg, ih] <;> omega

theorem fast_capacity (xs : List Bool) (halfZeros threshold quota : Int) :
    (let b := halfZeros - threshold - 4*quota
     if b < 0 then false
     else if (xs.length : Int) ≤ b then true
     else fits xs b) = true ↔
    halfZeros - countOff xs ≥ threshold + 4*quota := by
  dsimp
  have h := count_bounds xs
  split
  · simp
    omega
  · split
    · simp
      omega
    · rw [fits_iff]
      omega

#print axioms fast_capacity
end Min11Capacity
