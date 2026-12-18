import Lean

namespace BalancedNine.U92

def defectAt (desired actual : Bool) : Nat :=
  if desired then (if actual then 0 else 2) else (if actual then 1 else 0)

structure Coordinate where
  leftTarget : Bool
  rightTarget : Bool
  leftSupport : Bool
  rightSupport : Bool
  difference : Bool

def admissible (c : Coordinate) : Prop :=
  ¬ (c.leftTarget = true ∧ c.rightTarget = true) ∧
  (c.difference = false → c.leftSupport = c.rightSupport) ∧
  (c.difference = true → c.leftSupport = true ∨ c.rightSupport = true)

def chargeAt (c : Coordinate) : Nat :=
  if c.difference != (c.leftTarget || c.rightTarget) then 1 else 0

def pairCostAt (c : Coordinate) : Nat :=
  defectAt c.leftTarget c.leftSupport + defectAt c.rightTarget c.rightSupport

/-- Outside the Fourier support of the difference, the two spectra agree.
Inside that support, at least one is nonzero. Disjoint targets therefore
cost at least the symmetric difference at each frequency. -/
theorem charge_le_pair_cost (c : Coordinate) (h : admissible c) :
    chargeAt c ≤ pairCostAt c := by
  cases c with
  | mk p q a b d =>
    cases p <;> cases q <;> cases a <;> cases b <;> cases d <;>
      simp_all [admissible, chargeAt, pairCostAt, defectAt]

def targetDiffCharge : List Coordinate → Nat
  | [] => 0
  | c :: cs => chargeAt c + targetDiffCharge cs

def spectrumPairCost : List Coordinate → Nat
  | [] => 0
  | c :: cs => pairCostAt c + spectrumPairCost cs

theorem total_cost_ge_symmetric_difference (cs : List Coordinate)
    (h : ∀ c ∈ cs, admissible c) :
    targetDiffCharge cs ≤ spectrumPairCost cs := by
  induction cs with
  | nil => simp [targetDiffCharge, spectrumPairCost]
  | cons c cs ih =>
    have one := charge_le_pair_cost c (h c (by simp))
    have rest := ih (by
      intro x hx
      exact h x (by simp [hx]))
    simpa [targetDiffCharge, spectrumPairCost] using Nat.add_le_add one rest

theorem forbidden_support_pair_at_cost_twelve (cs : List Coordinate)
    (h : ∀ c ∈ cs, admissible c) (hUnion : targetDiffCharge cs = 18)
    (hPair : spectrumPairCost cs ≤ 12) : False := by
  have lower := total_cost_ge_symmetric_difference cs h
  omega

theorem hyperplane_overlap_requirement (overlap : Nat)
    (h : 34 ≤ 10 + 2 * overlap) : 12 ≤ overlap := by omega

#print axioms charge_le_pair_cost
#print axioms total_cost_ge_symmetric_difference
#print axioms forbidden_support_pair_at_cost_twelve
#print axioms hyperplane_overlap_requirement

end BalancedNine.U92
