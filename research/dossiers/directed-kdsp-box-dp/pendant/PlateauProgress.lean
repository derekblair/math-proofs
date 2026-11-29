import Mathlib.Tactic.Linarith

namespace PendantPlateau

/-- An original leaf arc that stays in one pair layer is tight in
the anchor potential (the integer arithmetic instance). -/
theorem common_increment (Lx Ly Cx Cy w : ℤ)
    (own : Ly-Lx=w) (tie : Cx-Lx=Cy-Ly) :
    Cy-Cx=w := by linarith

theorem orientation_progress (Lx Ly Cx Cy w : ℤ)
    (own : Ly-Lx=w) (tie : Cx-Lx=Cy-Ly) (pos : 0<w) :
    Cx<Cy ∧ -Cy < -Cx := by
  have h := common_increment Lx Ly Cx Cy w own tie
  constructor <;> linarith

/-- Once the earlier token is consumed, any later successor of the
other token cannot reach that vertex, even if there was a score tie. -/
theorem no_future_old_vertex {V : Type*} (score : V → ℤ)
    (v current successor : V)
    (earlier : score v≤score current) (strict : score current<score successor) :
    v ≠ successor := by
  intro e
  subst successor
  exact (not_lt_of_ge earlier) strict

/-- A higher resume level is incompatible with a later revisit
of any vertex of the completed plateau. -/
theorem resume_removes_plateau (old resume future : ℤ)
    (h : old<resume) (hf : resume≤future) : old≠future :=
  ne_of_lt (h.trans_le hf)

#print axioms common_increment
#print axioms orientation_progress
#print axioms no_future_old_vertex
#print axioms resume_removes_plateau
end PendantPlateau
