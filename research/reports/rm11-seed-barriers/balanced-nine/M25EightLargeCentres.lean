import Lean

namespace BalancedNine.M25ChartNine

def inPalette (x : Int) : Prop :=
  x = 6 ∨ x = -2 ∨ x = -10 ∨ x = -18 ∨
  x = -6 ∨ x = 2 ∨ x = 10 ∨ x = 18

theorem crossLower (a t : Int)
    (ha : a = 32 ∨ a = -32) (hp : inPalette (a - 3*t)) :
    320 ≤ a*t := by
  rcases ha with h | h <;> subst a <;> unfold inPalette at hp <;> omega

theorem eightCrossImpossible (a t : Fin 8 → Int) (k q : Int)
    (hk : k ≤ 18) (hq : 0 ≤ q)
    (ha : ∀ i : Fin 8, a i = 32 ∨ a i = -32)
    (hp : ∀ i : Fin 8, inPalette (a i - 3*t i))
    (hcross : a 0*t 0+a 1*t 1+a 2*t 2+a 3*t 3+
      a 4*t 4+a 5*t 5+a 6*t 6+a 7*t 7=128*(k-q)) :
    False := by
  have h0 := crossLower (a 0) (t 0) (ha 0) (hp 0)
  have h1 := crossLower (a 1) (t 1) (ha 1) (hp 1)
  have h2 := crossLower (a 2) (t 2) (ha 2) (hp 2)
  have h3 := crossLower (a 3) (t 3) (ha 3) (hp 3)
  have h4 := crossLower (a 4) (t 4) (ha 4) (hp 4)
  have h5 := crossLower (a 5) (t 5) (ha 5) (hp 5)
  have h6 := crossLower (a 6) (t 6) (ha 6) (hp 6)
  have h7 := crossLower (a 7) (t 7) (ha 7) (hp 7)
  omega

#print axioms crossLower
#print axioms eightCrossImpossible
end BalancedNine.M25ChartNine
