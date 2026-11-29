import Lean.Elab.Tactic.Omega

namespace EGOneHub

/-- All entries are actual cardinalities; `bᵢ` is the surplus number of incoming
    edges at layer i, and `hᵢ` is the number of horizontal edges at layer i. -/
theorem cubic_bfs_defect
    (n s₂ s₃ s₄ b₂ b₃ b₄ h₁ h₂ h₃ : Nat)
    (n_eq : n = 4 + s₂ + s₃ + s₄)
    (l₁ : s₂ + b₂ + 2*h₁ = 6)
    (l₂ : s₃ + b₃ + b₂ + 2*h₂ = 2*s₂)
    (l₃ : s₄ + b₄ + b₃ + 2*h₃ = 2*s₃) :
    n + 14*h₁ + 6*h₂ + 2*h₃ + 10*b₂ + 4*b₃ + b₄ = 46 := by omega

theorem defect_one
    (b₂ b₃ b₄ h₁ h₂ h₃ : Nat)
    (e : 45 + 14*h₁ + 6*h₂ + 2*h₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    b₂=0 ∧ b₃=0 ∧ b₄=1 ∧ h₁=0 ∧ h₂=0 ∧ h₃=0 := by omega

theorem defect_three
    (b₂ b₃ b₄ h₁ h₂ h₃ : Nat)
    (e : 43 + 14*h₁ + 6*h₂ + 2*h₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    b₂=0 ∧ b₃=0 ∧ h₁=0 ∧ h₂=0 ∧
      ((h₃=0 ∧ b₄=3) ∨ (h₃=1 ∧ b₄=1)) := by omega

theorem defect_five
    (b₂ b₃ b₄ h₁ h₂ h₃ : Nat)
    (e : 41 + 14*h₁ + 6*h₂ + 2*h₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    b₂=0 ∧ h₁=0 ∧ h₂=0 ∧
      ((b₃=0 ∧ h₃=0 ∧ b₄=5) ∨ (b₃=0 ∧ h₃=1 ∧ b₄=3) ∨
       (b₃=0 ∧ h₃=2 ∧ b₄=1) ∨ (b₃=1 ∧ h₃=0 ∧ b₄=1)) := by
  have A : h₁ = 0 := by omega
  have B : h₂ = 0 := by omega
  have C : b₂ = 0 := by omega
  have D : b₃ = 0 ∨ b₃ = 1 := by omega
  rcases D with d | d <;> omega

theorem hub_45 (s₃ s₄ : Nat) (total : s₃ + s₄ = 32)
    (tree : s₃ ≤ 16) (bounded : s₄ ≤ s₃) : s₃=16 ∧ s₄=16 := by omega

theorem hub_43 (s₃ s₄ : Nat) (total : s₃ + s₄ = 30)
    (tree : s₃ ≤ 16) (bounded : s₄ ≤ s₃) :
    (s₃=15 ∧ s₄=15) ∨ (s₃=16 ∧ s₄=14) := by omega

/-- More than one cycle of length ≥9 cannot fit in the last 16 vertices. -/
theorem unique_large_cycle {m : Nat} (large : 9 ≤ m) (fits : m ≤ 16)
    (rest : 16-m = 0 ∨ 9 ≤ 16-m) : m = 16 := by omega

theorem deficit_zero (a₁ a₂ a₃ b₂ b₃ b₄ : Nat)
    (eq : 46 + 14*a₁ + 6*a₂ + 2*a₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    a₁=0 ∧ a₂=0 ∧ a₃=0 ∧ b₂=0 ∧ b₃=0 ∧ b₄=0 := by omega

theorem deficit_two (a₁ a₂ a₃ b₂ b₃ b₄ : Nat)
    (eq : 44 + 14*a₁ + 6*a₂ + 2*a₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    a₁=0 ∧ a₂=0 ∧ b₂=0 ∧ b₃=0 ∧
      ((a₃=0 ∧ b₄=2) ∨ (a₃=1 ∧ b₄=0)) := by omega

theorem deficit_four (a₁ a₂ a₃ b₂ b₃ b₄ : Nat)
    (eq : 42 + 14*a₁ + 6*a₂ + 2*a₃ + 10*b₂ + 4*b₃ + b₄ = 46) :
    a₁=0 ∧ a₂=0 ∧ b₂=0 ∧ ((b₃=1 ∧ a₃=0 ∧ b₄=0) ∨
      (b₃=0 ∧ ((a₃=0 ∧ b₄=4) ∨ (a₃=1 ∧ b₄=2) ∨ (a₃=2 ∧ b₄=0)))) := by
  have A : a₁ = 0 := by omega
  have B : a₂ = 0 := by omega
  have C : b₂ = 0 := by omega
  have D : b₃ = 0 ∨ b₃ = 1 := by omega
  rcases D with d | d <;> omega

#print axioms deficit_zero
#print axioms deficit_two
#print axioms deficit_four

#print axioms cubic_bfs_defect
#print axioms defect_one
#print axioms defect_three
#print axioms defect_five
#print axioms hub_45
#print axioms hub_43
#print axioms unique_large_cycle
end EGOneHub

namespace EGTwoHubs

theorem exact_defect
    (n t s₂ s₃ s₄ b₂ b₃ b₄ a₁ a₂ a₃ : Nat)
    (card : n = 4 + s₂ + s₃ + s₄)
    (d₁ : s₂+b₂+2*a₁=6)
    (d₂ : s₃+b₃+b₂+2*a₂=2*s₂)
    (d₃ : s₄+b₄+b₃+2*a₃=2*s₃+t) :
    n+14*a₁+6*a₂+2*a₃+10*b₂+4*b₃+b₄=46+t := by omega

theorem small_early_defects
    (n t b₂ b₃ b₄ a₁ a₂ a₃ : Nat)
    (order : 42 ≤ n) (upto : t ≤ 2)
    (d : n+14*a₁+6*a₂+2*a₃+10*b₂+4*b₃+b₄=46+t) :
    a₁=0 ∧ b₂=0 ∧ b₃≤1 ∧
      (a₂=0 ∨ (n=42 ∧ t=2 ∧ a₂=1 ∧ b₃=0 ∧ a₃=0 ∧ b₄=0)) := by
  have A : a₁=0 := by omega
  have B : b₂=0 := by omega
  have C : b₃≤1 := by omega
  by_cases h : a₂=0 <;> omega

#print axioms exact_defect
#print axioms small_early_defects
end EGTwoHubs
