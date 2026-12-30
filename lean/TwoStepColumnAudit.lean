import Lean.Util.CollectAxioms
import Mathproofs.NumberTheory.TwoStepColumn

/-! Inspect the exported statements and check the full module's dependencies. -/

open TwoStepColumn

#print TwoStepColumn.Complete
#print TwoStepColumn.diffs
#print TwoStepColumn.Split
#check TwoStepColumn.ap_diffs
#check TwoStepColumn.two_step_reduction
#check TwoStepColumn.min_cost_le

-- A non-progression whose two distinct signed differences coincide modulo ten.
example : diffs 5 1 {0, 4, 6, 8, 12} = {-4, 6} := by decide
example : diffs 5 1 (ap 5 2) = {-4, 6} := by decide
example : cost 5 1 {0, 4, 6, 8, 12} 10 1 = 6 := by decide
example : cost 5 1 (ap 5 2) 10 1 = 6 := by decide

-- The smallest prime, a negative weight and modulus one.
example : diffs 2 1 (ap 2 3) = {-3, 3} := by decide
example : cost 2 1 (ap 2 3) 1 (-2) = 0 := by decide

#print axioms TwoStepColumn.mem_diffs
#print axioms TwoStepColumn.rep_spec
#print axioms TwoStepColumn.rep_eq
#print axioms TwoStepColumn.step_image
#print axioms TwoStepColumn.cycle_image
#print axioms TwoStepColumn.sum_steps
#print axioms TwoStepColumn.split_steps
#print axioms TwoStepColumn.dvd_column
#print axioms TwoStepColumn.scale_column
#print axioms TwoStepColumn.width
#print axioms TwoStepColumn.ap_complete
#print axioms TwoStepColumn.ap_diffs
#print axioms TwoStepColumn.cost_eq
#print axioms TwoStepColumn.two_step_reduction
#print axioms TwoStepColumn.min_cost_le

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Mathproofs.NumberTheory.TwoStepColumn then
      for n in data.constNames do
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "{n} relies on {ax}"
        checked := checked + 1
  if checked == 0 then throwError "Column module missing from audit"
  IO.println s!"Checked {checked} declarations. All axioms are standard."
