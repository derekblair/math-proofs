import Mathlib.Tactic.Linarith

namespace LexPort

def strict (x y : ℤ × ℤ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

/-- A primary-tight non-support arc becomes strict after ranking.
Primary slack arcs retain slack regardless of their secondary offset. -/
theorem outside_arc_strict (px py rx ry w : ℤ)
    (primary : py - px ≤ w) (rank : py - px = w → rx < ry) :
    strict (py - px, rx - ry) (w, 0) := by
  rcases lt_or_eq_of_le primary with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, sub_neg.mpr (rank h)⟩

/-- If both sites have one label's secondary zero, equality with a
shared-level secondary zero forces the other label's secondary zero. -/
theorem both_own_at_shared_level {x y : ℤ} (own : x = 0)
    (level : x - y = 0) : y = 0 := by omega

/-- Scalar telescoping: a tight segment between true support vertices
can be spliced into a walk of the optimal total length. -/
theorem middle_tight_has_shortest_length (p q total len suffix : ℤ)
    (tight : len = q - p) (tailLength : suffix = total - q) :
    p + len + suffix = total := by omega

/-- An arbitrary tie involving exact midpoint secondary is excluded
on a different port whenever one site cannot have three owners. -/
theorem one_port {V I : Type*} (owns : I → V → Prop)
    {v : V} {i j l : I}
    (noThree : owns i v → owns j v → owns l v → False)
    (hi : owns i v) (hj : owns j v) : ¬ owns l v :=
  noThree hi hj

#print axioms outside_arc_strict
#print axioms both_own_at_shared_level
#print axioms middle_tight_has_shortest_length
#print axioms one_port

end LexPort
