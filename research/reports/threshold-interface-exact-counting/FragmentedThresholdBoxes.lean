import Lean
namespace FragmentedThresholdBoxes
def lower (a b : Int) := if a≤b then a else b
def upper (a b : Int) := if a≤b then b else a

theorem boundary_changes (a b t : Int) :
    ((a ≤ t ∧ ¬ b ≤ t) ∨ (b ≤ t ∧ ¬ a ≤ t)) ↔
    (lower a b ≤ t ∧ t < upper a b) := by
  by_cases h : a≤b
  · simp only [lower,upper,h,ite_true]
    constructor
    · intro hh
      rcases hh with ⟨a1,a2⟩|⟨b1,b2⟩
      · exact ⟨a1,by omega⟩
      · omega
    · intro hh
      exact Or.inl ⟨hh.1,by omega⟩
  · simp only [lower,upper,h,ite_false]
    constructor
    · intro hh
      rcases hh with ⟨a1,a2⟩|⟨b1,b2⟩
      · omega
      · exact ⟨b1,by omega⟩
    · intro hh
      exact Or.inr ⟨hh.1,by omega⟩

theorem two_sided (low high z : Int) :
    (z ≤ high ∧ -z ≤ -low) ↔ (low ≤ z ∧ z ≤ high) := by
  exact ⟨fun h => ⟨by omega,h.1⟩,fun h => ⟨h.2,by omega⟩⟩

theorem opposing_sides (low high z : Int) :
    (low ≤ z ∧ -high ≤ -z) ↔ (low ≤ z ∧ z ≤ high) := by
  exact ⟨fun h => ⟨h.1,by omega⟩,fun h => ⟨h.1,by omega⟩⟩

theorem reserve_last_coordinate (a b c d t : Int) :
    - (b+d) ≤ a+c-t ↔ t ≤ (a+b)+(c+d) := by
  constructor <;> intro h <;> omega

#print axioms boundary_changes
#print axioms two_sided
#print axioms opposing_sides
#print axioms reserve_last_coordinate
end FragmentedThresholdBoxes
