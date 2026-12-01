import Mathlib

namespace TournamentHeart

/-- The edge-count part of a nontrivial oriented component's cost is separate.
This is its leaf-minus-component-start charge at a rooted vertex. -/
def charge (parentEdge : Bool) (children : ℕ) : ℤ :=
  if parentEdge then (if children = 0 then 1 else 0)
  else (if children = 0 then 0 else -1)

theorem add_parent (c : ℕ) : charge true c - charge false c = 1 := by
  by_cases e : c = 0 <;> simp [charge,e]

theorem add_child_at_root (c : ℕ) :
    charge false (c+1) - charge false c = if c = 0 then -1 else 0 := by
  by_cases e : c = 0 <;> simp [charge,e]

/-- Rerooting across x→y adds one downward edge, gains a downward
parent at x, and gains a downward child at y. All other terms cancel. -/
theorem exact_downward_increment (oldCommon : ℤ) (xc yc : ℕ) :
    (oldCommon + 1 + charge true xc + charge false (yc+1)) -
      (oldCommon + charge false xc + charge false yc) =
      1 + (if yc ≥ 1 then 1 else 0) := by
  have hx := add_parent xc
  have hy := add_child_at_root yc
  by_cases e : yc = 0
  · simp [e] at hy ⊢
    omega
  · have h : yc ≥ 1 := by omega
    simp [e,h] at hy ⊢
    omega

/-- At a nonroot vertex one of the two direction-specific forests has
its parent arc. The joint charge depends only on whether there are no
children, children in one direction, or children in both. -/
theorem nonroot_joint (p : Bool) (a b : ℕ) :
    charge p a + charge (!p) b =
      (if a = 0 ∧ b = 0 then 1 else 0) -
      (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) := by
  cases p <;> by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [charge,ha,hb]

theorem root_joint (a b : ℕ) (hn : a ≠ 0 ∨ b ≠ 0) :
    charge false a + charge false b =
      -1 - (if a ≠ 0 ∧ b ≠ 0 then 1 else 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp_all [charge]

/-- Each component of the appropriate forest either contributes at its
root or at its non-root leaves to the two terms of the budget. -/
theorem pointwise_budget (n l rootLeaf rootMixed mixedNonroot charges : ℤ)
    (h : charges = (l-rootLeaf) - mixedNonroot - 1 - rootMixed) :
    (n-1) + charges = n+l-2-(rootLeaf+rootMixed+mixedNonroot) := by omega

#print axioms exact_downward_increment
#print axioms nonroot_joint
#print axioms root_joint
#print axioms pointwise_budget

end TournamentHeart
