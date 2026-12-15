import Lean.Util.CollectAxioms
import MathProofs.PooledExposure

/-! Audit the entire pooled-exposure family, including private declarations. -/

#print axioms PooledExposure.one_cell
#print axioms PooledExposure.pooled
#print axioms PooledExposure.atom_bound
#print axioms PooledExposure.lower
#print axioms PooledExposure.uniform_bits
#print axioms PooledExposure.weight_range
#print axioms PooledExposure.Rows.degree_bound
#print axioms PooledExposure.Rows.constant
#print axioms PooledExposure.Rows.factor
#print axioms PooledExposure.hermite
#print axioms PooledExposure.truncated_det
#print axioms PooledExposure.full_rank
#print axioms PooledExposure.bad_scales
#print axioms PooledExposure.Parameters.recovers
#print axioms PooledExposure.Parameters.interpolate
#print axioms PooledExposure.Parameters.determined
#print axioms PooledExposure.Parameters.square
#print axioms PooledExposure.Parameters.mixed
#print axioms PooledExposure.Parameters.uniform_capped
#print axioms PooledExposure.Parameters.transcript_mass
#print axioms PooledExposure.Tree.exact_history
#print axioms PooledExposure.Tree.simulation
#print axioms PooledExposure.parameters
#print axioms PooledExposure.headline
#print axioms PooledExposure.Example.max_width
#print axioms PooledExposure.Example.large
#print axioms PooledExposure.Example.optimum

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.PooledExposure).isPrefixOf m then
      modules := modules + 1
      for n in data.constNames do
        let axioms ← collectAxioms n
        for ax in axioms do
          unless allowed.contains ax do
            throwError "{n} in {m} relies on {ax}"
        checked := checked + 1
      IO.println s!"{m} {data.constNames.size}"
  if modules != 17 || checked == 0 then throwError "Unexpected audit scope of {modules} modules"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} NONSTANDARD=0"
