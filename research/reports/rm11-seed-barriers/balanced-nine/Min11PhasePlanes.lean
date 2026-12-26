import Lean

namespace Min11PhasePlanes

def bit (b : Bool) : Nat := if b then 1 else 0

def word (lo hi : Bool) : Nat := bit lo + 2 * bit hi

def mergeLo (lo₁ lo₂ : Bool) : Bool := xor lo₁ lo₂

def mergeHi (lo₁ hi₁ lo₂ hi₂ : Bool) : Bool := xor (xor hi₁ hi₂) (lo₁ && lo₂)

/-- The two Boolean planes add independent signed-character disagreement
counts modulo four; each disagreement is encoded by one Boolean. -/
theorem merge_word (lo₁ hi₁ lo₂ hi₂ : Bool) :
    word (mergeLo lo₁ lo₂) (mergeHi lo₁ hi₁ lo₂ hi₂) =
      (word lo₁ hi₁ + word lo₂ hi₂) % 4 := by
  cases lo₁ <;> cases hi₁ <;> cases lo₂ <;> cases hi₂ <;> decide

def counts : List Bool → Nat
  | [] => 0
  | x :: xs => bit x + counts xs

def planes : List Bool → Bool × Bool
  | [] => (false, false)
  | x :: xs =>
    let p := planes xs
    (mergeLo x p.1, mergeHi x false p.1 p.2)

theorem planes_word (xs : List Bool) :
    word (planes xs).1 (planes xs).2 = counts xs % 4 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change word (mergeLo x (planes xs).1) (mergeHi x false (planes xs).1 (planes xs).2) =
      (bit x + counts xs) % 4
    rw [merge_word, ih]
    have h : word x false = bit x := by simp [word, bit]
    rw [h]
    omega

/-- An axis evaluation recovers its linear bit after removal of
the constant, and the pair evaluation recovers its mixed coefficient. -/
theorem axis_recover (constant linear : Bool) :
    xor (xor constant linear) constant = linear := by
  cases constant <;> cases linear <;> decide

theorem pair_recover (constant i j mixed : Bool) :
    xor (xor (xor (xor (xor constant i) j) mixed) (xor constant i))
        (xor (xor constant j) constant) = mixed := by
  cases constant <;> cases i <;> cases j <;> cases mixed <;> decide

end Min11PhasePlanes
#print axioms Min11PhasePlanes.planes_word
