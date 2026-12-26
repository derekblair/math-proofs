import Lean

namespace BalancedNine.U107

def cutSign (b : Bool) : Int := if b then -1 else 1

def cutCoordinate (coordinate : Bool) (x : Bool × Bool) : Bool :=
  if coordinate then x.2 else x.1

def projectedCoefficient (coordinate : Bool) (a b : Bool × Bool) : Int :=
  13 + 4 * cutSign (cutCoordinate coordinate a) +
    4 * cutSign (cutCoordinate coordinate b)

/-- A two-bit quotient has a coordinate character separating any distinct
outside labels. If the base flat lies over zero, its thirteen points all
contribute positively; the two quartets cancel. -/
theorem existence_of_thirteen (a b : Bool × Bool) (different : a ≠ b) :
    projectedCoefficient false a b = 13 ∨ projectedCoefficient true a b = 13 := by
  cases a with
  | mk a₀ a₁ =>
    cases b with
    | mk b₀ b₁ =>
      cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
        simp_all [projectedCoefficient, cutSign, cutCoordinate]

theorem impossible_with_eleven_cap (a b : Bool × Bool) (different : a ≠ b)
    (cap₀ : projectedCoefficient false a b ≤ 11)
    (cap₁ : projectedCoefficient true a b ≤ 11) : False := by
  rcases existence_of_thirteen a b different with h | h
  · rw [h] at cap₀
    omega
  · rw [h] at cap₁
    omega

/-- Two outside quartets leave thirteen of the twenty-one points over the flat. -/
theorem flat_mass (inside outside₀ outside₁ : Nat)
    (out₀ : outside₀ = 4) (out₁ : outside₁ = 4)
    (allSites : inside + outside₀ + outside₁ = 21) : inside = 13 := by omega

#print axioms existence_of_thirteen
#print axioms impossible_with_eleven_cap
#print axioms flat_mass


def supportCount4 (a b c d : Int) : Nat :=
  ([a,b,c,d].filter (fun x => x % 3 != 0)).length

def inverseSupportCount4 (a b c d : Int) : Nat :=
  supportCount4 (a+b+c+d) (a-b+c-d) (a+b-c-d) (a-b-c+d)

def admissibleWeights (input output : Nat) : Prop :=
  (input=0 ∧ output=0) ∨ (input=1 ∧ output=4) ∨
  (input=2 ∧ output=2) ∨ (input=3 ∧ output=3) ∨
  (input=4 ∧ (output=1 ∨ output=4))

/-- Complete local lift classification for the four ternary channels. -/
theorem four_channel_weights (a b c d : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hc : -1 ≤ c ∧ c ≤ 1) (hd : -1 ≤ d ∧ d ≤ 1) :
    admissibleWeights (supportCount4 a b c d) (inverseSupportCount4 a b c d) := by
  have ea : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have eb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have ec : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  have ed : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  rcases ea with ea | ea | ea <;> rcases eb with eb | eb | eb <;>
    rcases ec with ec | ec | ec <;> rcases ed with ed | ed | ed <;>
    subst a <;> subst b <;> subst c <;> subst d <;>
    unfold admissibleWeights <;> decide

#print axioms four_channel_weights


/-- In a fully active projected fibre, the physical fibre is a singleton
if and only if the product of the four channel signs is positive. -/
theorem singleton_sign_product (a b c d : Bool) :
    inverseSupportCount4 (cutSign a) (cutSign b) (cutSign c) (cutSign d) = 1 ↔
      cutSign a * cutSign b * cutSign c * cutSign d = 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms singleton_sign_product

end BalancedNine.U107
