import Std

theorem any_middle :
    ∀ x y : Fin 3, ∃ z : Fin 3, x ≠ z ∧ z ≠ y := by decide



def paletteExcept (c : Nat) : List Nat := [1,2,3].filter (· != c)


def pairLoad (s : Nat) : List Nat := paletteExcept s

-- A state is the aggregate colour at the mark opposite the extra mono sites.
def attach (colors : Nat → List Nat) (s : Nat) : List Nat :=
  (paletteExcept s).flatMap colors

def lift3 (c : Nat) : List Nat := attach pairLoad c
def lift4 (c : Nat) : List Nat := attach lift3 c

theorem tagged_mono_promotion :
  ∀ s : Fin 4, s≠0 →
  ∀ c : Fin 4,
    (c.val ∈ lift3 s.val ↔ c.val ≠ 0) ∧ (c.val ∈ lift4 s.val ↔ c.val ≠ 0) := by
  decide

theorem fixed_bounds :
  (2659328 < 3145728) ∧ (2464256 < 3145728) ∧
  (3070464 < 3145728) ∧ (3139584 < 3145728) := by decide

#print axioms any_middle
#print axioms tagged_mono_promotion
#print axioms fixed_bounds

theorem both_unary_can_fix_two_distinct :
    ∀ s x y : Fin 3, x ≠ y →
      ∃ u v : Fin 3, u ≠ s ∧ v ≠ s ∧ u ≠ v ∧ u ≠ x ∧ v ≠ y := by
  decide
theorem double_unary_bound : 2918400 < 3145728 := by decide
#print axioms both_unary_can_fix_two_distinct
#print axioms double_unary_bound
