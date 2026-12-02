import RationalFarkas

namespace RationalFarkas

universe u v w
variable {V : Type u} {E : Type v} {I : Type w}

/-- Boolean certificate checks with no assumption on how the arrays are generated. -/
def checkRows (M : Model V E I) (obj : V → Rat) (y : E → Rat) (l : I → Rat) : Bool :=
  M.leRows.all (fun r => decide (l r ≤ 0)) &&
    M.vars.all (fun j => decide (combined M y l j ≤ obj j))

theorem checkRows_sound (M : Model V E I) (obj : V → Rat) (y : E → Rat)
    (l : I → Rat) (h : checkRows M obj y l = true) :
    (∀ r ∈ M.leRows, l r ≤ 0) ∧ (∀ j ∈ M.vars, combined M y l j ≤ obj j) := by
  have ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp hs r hr)
  · intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hc j hj)

def checkLower (M : Model V E I) (obj : V → Rat) (y : E → Rat) (l : I → Rat)
    (target : Rat) : Bool :=
  checkRows M obj y l && decide (target ≤ bound M y l)

theorem checkLower_sound (M : Model V E I) (obj : V → Rat) (y : E → Rat)
    (l : I → Rat) (target : Rat) (h : checkLower M obj y l target = true)
    (x : V → Rat) (hx : Feasible M x) :
    target ≤ dot M.vars obj x := by
  have ⟨hRows,hTarget⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hs,hc⟩ := checkRows_sound M obj y l hRows
  exact Rat.le_trans (of_decide_eq_true hTarget) (objective_ge_bound M x obj y l hx hs hc)

def checkImpossible (M : Model V E I) (y : E → Rat) (l : I → Rat) : Bool :=
  checkRows M (fun _ => 0) y l && decide (0 < bound M y l)

theorem checkImpossible_sound (M : Model V E I) (y : E → Rat) (l : I → Rat)
    (h : checkImpossible M y l = true) : ¬ ∃ x, Feasible M x := by
  have ⟨hRows,hTarget⟩ := Bool.and_eq_true_iff.mp h
  have ⟨hs,hc⟩ := checkRows_sound M (fun _ => 0) y l hRows
  exact infeasible M y l hs hc (of_decide_eq_true hTarget)

theorem checked_twoVariable (x : Fin 2 → Rat) (hx : Feasible twoVariable x) :
    (2 : Rat)/3 ≤ dot twoVariable.vars secondCoordinate x :=
  checkLower_sound twoVariable secondCoordinate (fun _ => 1) (fun _ => -1)
    ((2 : Rat)/3) (by decide +kernel) x hx

theorem checked_incompatible : ¬ ∃ x, Feasible incompatible x :=
  checkImpossible_sound incompatible (fun _ => 1) (fun _ => -1) (by decide +kernel)

#print axioms checkRows_sound
#print axioms checkLower_sound
#print axioms checkImpossible_sound
#print axioms checked_twoVariable
#print axioms checked_incompatible

end RationalFarkas
