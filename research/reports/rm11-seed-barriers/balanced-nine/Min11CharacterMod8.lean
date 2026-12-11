import Lean

namespace Min11CharacterMod8

def oneCount : List Bool → Int
  | [] => 0
  | a::as => (if a then 1 else 0) + oneCount as

def pairCount : List Bool → Int
  | [] => 0
  | a::as => (if a then oneCount as else 0) + pairCount as

def charProduct : List Bool → Int
  | [] => 1
  | a::as => (if a then -1 else 1) * charProduct as

/-- Truncating a binary character to degree two is exact modulo eight. -/
theorem trunc2 (xs : List Bool) :
    charProduct xs % 8 = (1 - 2 * oneCount xs + 4 * pairCount xs) % 8 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases a
    · simpa [charProduct, oneCount, pairCount] using ih
    · simp [charProduct, oneCount, pairCount]
      omega

def truncated (xs : List Bool) : Int := 1 - 2 * oneCount xs + 4 * pairCount xs

def weighted (value : List Bool → Int) : List (Int × List Bool) → Int
  | [] => 0
  | (c,xs)::ys => c * value xs + weighted value ys

theorem weighted_trunc2 (xs : List (Int × List Bool)) :
    weighted charProduct xs % 8 = weighted truncated xs % 8 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨c, ys⟩
    have h : (c * charProduct ys) % 8 = (c * truncated ys) % 8 := by
      rw [Int.mul_emod c (charProduct ys), Int.mul_emod c (truncated ys)]
      rw [trunc2]
      rfl
    simp only [weighted]
    rw [Int.add_emod (c * charProduct ys), Int.add_emod (c * truncated ys), h, ih]

theorem even_axis (c l : Int) (hc : c % 4 = 2)
    (ha : (c + 2 * l) % 4 = 2) : l % 2 = 0 := by omega

theorem high_phase (v c l q : Int)
    (hv : v % 8 = (c + 2*l + 4*q) % 8)
    (hc : c % 4 = 2) (hl : l % 2 = 0) :
    v % 8 = 2 ↔ ((c - 2) / 4 + l / 2 + q) % 2 = 0 := by omega

end Min11CharacterMod8
#print axioms Min11CharacterMod8.trunc2

#print axioms Min11CharacterMod8.weighted_trunc2

#print axioms Min11CharacterMod8.high_phase
