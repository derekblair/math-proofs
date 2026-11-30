import Std

namespace StarTargets

def hueAdd (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem literal_translate_fixed : ∀ a x : Fin 4, a ≠ 0 →
    ((x ≠ 0 ∧ x ≠ a) ↔ (hueAdd x a ≠ 0 ∧ hueAdd x a ≠ a)) := by decide

theorem shifted_major_miss_nonstem : ∀ a v : Fin 4,
    a ≠ 0 → v ≠ 0 → a ≠ v → hueAdd a v ≠ 0 ∧ hueAdd a v ≠ a := by decide

theorem category_choice : ∀ v : Fin 4, v ≠ 0 →
    ∃ a : Fin 4, a ≠ 0 ∧ a ≠ v := by decide

theorem min_nonzero_mass (p0 pa pb : Nat) :
    3 * min pa pb ≤ p0 + pa + 2*pb := by
  by_cases h : pa ≤ pb
  · simp [Nat.min_eq_left h]; omega
  · have h' : pb ≤ pa := by omega
    simp [Nat.min_eq_right h']; omega

theorem nonstem_mass (p0 pa pb : Nat) :
    2*pb ≤ p0+pa+2*pb := by omega

example : 2*8 > 5*3 := by decide
example : 2*4 > 3 := by decide
example : 1*4 > 2 := by decide
#print axioms literal_translate_fixed
#print axioms shifted_major_miss_nonstem
#print axioms min_nonzero_mass
end StarTargets
