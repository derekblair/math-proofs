import Init.Omega

namespace ExtremalRadial

def allNonneg : List Int → Prop
  | [] => True
  | x::xs => 0 ≤ x ∧ allNonneg xs

def allZero : List Int → Prop
  | [] => True
  | x::xs => x=0 ∧ allZero xs

def total : List Int → Int
  | [] => 0
  | x::xs => x + total xs

theorem total_nonnegative (xs : List Int) (h : allNonneg xs) :
    0 ≤ total xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := h
    have hh := ih hs
    change 0 ≤ x+total xs
    omega

theorem total_zero (xs : List Int) (h : allNonneg xs) (hs : total xs=0) :
    allZero xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨hx,hh⟩ := h
    have hn := total_nonnegative xs hh
    change x+total xs=0 at hs
    exact ⟨by omega,ih hh (by omega)⟩

/-- The strictly increasing tie-breaker within a band. The progress
list is outward gap increases, or inward gap decreases. The ambient
range being constant makes its total equal the change in S in both cases. -/
theorem band_tie_lex (xs : List Int) (h : allNonneg xs)
    (S₀ S₁ a₀ a₁ : Int) (sumDiff : S₁-S₀=total xs)
    (anchorTie : allZero xs → a₀ < a₁) :
    S₀<S₁ ∨ (S₀=S₁ ∧ a₀<a₁) := by
  have H := total_nonnegative xs h
  if hd : S₀<S₁ then
    exact Or.inl hd
  else
    exact Or.inr ⟨by omega,anchorTie (total_zero xs h (by omega))⟩

/-- Once the own coordinate dominates, nonnegative progress prevents
a reversion to the incoming phase. -/
theorem stay_nonnegative (a b : Int) (a0 : 0 ≤ a) (ab : a ≤ b) :
    0 ≤ b := by omega

#print axioms band_tie_lex
#print axioms stay_nonnegative
end ExtremalRadial
