import Std

namespace Erdos151PolarOrder

variable {V : Type} (G M : V → V → Prop) (key : V → Nat)

def admissible (v : V) : Prop :=
  (∀ w, M v w → key v < key w) ∧
  (∀ a b, G v a → G v b → G a b →
    ¬ (key a < key v ∧ key b < key v))

theorem not_lone_pair {u v : V} (uv : M u v) (vu : M v u) :
    ¬ (admissible G M key u ∧ admissible G M key v) := by
  rintro ⟨hu, hv⟩
  have h₁ := hu.1 v uv
  have h₂ := hv.1 u vu
  omega

theorem not_triangle {u v w : V}
    (uv : G u v) (vu : G v u) (uw : G u w) (wu : G w u) (vw : G v w) (wv : G w v)
    (d₁ : key u ≠ key v) (d₂ : key u ≠ key w) (d₃ : key v ≠ key w) :
    ¬ (admissible G M key u ∧ admissible G M key v ∧ admissible G M key w) := by
  rintro ⟨hu, hv, hw⟩
  by_cases h₁ : key u < key v
  · by_cases h₂ : key v < key w
    · exact hw.2 u v wu wv uv ⟨by omega, h₂⟩
    · exact hv.2 u w vu vw uw ⟨h₁, by omega⟩
  · by_cases h₂ : key u < key w
    · exact hw.2 u v wu wv uv ⟨h₂, by omega⟩
    · exact hu.2 v w uv uw vw ⟨by omega, by omega⟩

#print axioms not_lone_pair
#print axioms not_triangle
end Erdos151PolarOrder
