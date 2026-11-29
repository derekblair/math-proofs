import Init.Omega

namespace SharedSupportCore

/-- Conditional on the exact shortest-route shapes, only three baselines
can co-exist; each shortcut blocks the preceding baseline and two
designated shortcuts share the nonterminal gate. -/
theorem only_baselines (x y z : Bool)
    (a : x = true → z = true) (b : y = true → x = true)
    (c : z = true → y = true) (gate : ¬(y = true ∧ z = true)) :
    x = false ∧ y = false ∧ z = false := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem spoke_dominance (U N r own other : Int)
    (pos : 0 < U) (ncap : N ≤ U) (r0 : 0 ≤ r)
    (ownPos : 0 ≤ own) (otherBound : other ≤ U) :
    0 < 4*U-(N-r)+own ∧ other-(N-r) < 4*U-(N-r)+own := by omega

theorem into_gate_dominance (U N r z1 z2 : Int)
    (pos : 0 < U) (index : r < N) (a : 0 ≤ z1) (b : z1 ≤ U)
    (c : 0 ≤ z2) :
    0 < 18*U+N-r-z1 ∧
    15*U+N-r < 18*U+N-r-z1 ∧
    10*U+N-r-z2 < 18*U+N-r-z1 := by omega

theorem out_gate_dominance (U N : Int)
    (pos : 0 < U) (n0 : 0 ≤ N) :
    0 < 26*U+3*N ∧ 25*U+3*N < 26*U+3*N ∧
    22*U+3*N < 26*U+3*N := by omega

#print axioms only_baselines
#print axioms spoke_dominance
#print axioms into_gate_dominance
#print axioms out_gate_dominance

end SharedSupportCore
