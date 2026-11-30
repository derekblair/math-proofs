import Mathlib

namespace BlockerRank

/-- If the available blocked extensions all lie in one orientation event,
that event is not rare in a strongly favored direction. -/
theorem blocker_not_rare {forward reverse blocked rare total : ℕ}
    (split : forward+reverse=total)
    (inject : forward≤reverse+blocked)
    (subevent : blocked≤rare)
    (strong : 2*total<3*forward) :
    total<3*rare := by omega

/-- A partial rank order with a forbidden triple can propagate either
one of the two forced orientations. Distinctness rules out equality. -/
theorem restrict_from_left {a b c : ℕ}
    (ab : a<b) (hbc : b≠c) (bad : ¬ (a<b ∧ b<c)) :
    c<b := by omega

theorem restrict_from_right {a b c : ℕ}
    (bc : b<c) (hab : a≠b) (bad : ¬ (a<b ∧ b<c)) :
    b<a := by omega

#print axioms blocker_not_rare
#print axioms restrict_from_left
#print axioms restrict_from_right
end BlockerRank
