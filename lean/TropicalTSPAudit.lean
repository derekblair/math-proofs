import Lean.Util.CollectAxioms
import MathProofs.TropicalTSP

#check TSP.cycle
#check TSP.path
#print TSP.Exact
#print TSP.Correct
#print TSP.DirectedMetric
#check TSP.growth
#check TSP.log_bound
#check TSP.no_subfour

#print axioms TSP.value_add
#print axioms TSP.value_const
#print axioms TSP.mem_join
#print axioms TSP.join_bound
#print axioms TSP.Tree.cost_nonneg
#print axioms TSP.Tree.gate_count
#print axioms TSP.Tree.active
#print axioms TSP.Tree.monotone

#print axioms TSP.Tree.tangent
#print axioms TSP.Tree.unchanged
#print axioms TSP.Tree.uniform_eq
#print axioms TSP.Tree.degree
#print axioms TSP.Tree.expose_self
#print axioms TSP.Tree.expose_min
#print axioms TSP.Tree.extract

#print axioms TSP.pivotChoices
#print axioms TSP.inverseDensity
#print axioms TSP.J_pos
#print axioms TSP.eligible
#print axioms TSP.K_one
#print axioms TSP.split_le
#print axioms TSP.split_eq
#print axioms TSP.K_ge
#print axioms TSP.K_nonneg
#print axioms TSP.H_one
#print axioms TSP.H_split
#print axioms TSP.H_le
#print axioms TSP.leaf_cost

#print axioms TSP.fac_pos
#print axioms TSP.Mass.inc
#print axioms TSP.Mass.bound
#print axioms TSP.Mass.union
#print axioms TSP.weighted_product
#print axioms TSP.Mass.product
#print axioms TSP.Tree.subtree
#print axioms TSP.Tree.lower

#print axioms TSP.order_iff
#print axioms TSP.order_spec
#print axioms TSP.order_length
#print axioms TSP.orders_card
#print axioms TSP.walk_append
#print axioms TSP.tails
#print axioms TSP.heads
#print axioms TSP.distinct_rows
#print axioms TSP.distinct_cols
#print axioms TSP.mem_routes
#print axioms TSP.routes_uniform
#print axioms TSP.compatible
#print axioms TSP.read_cons
#print axioms TSP.decode
#print axioms TSP.routes_card

#print axioms TSP.code_step
#print axioms TSP.pinned
#print axioms TSP.code_bag
#print axioms TSP.same_cols
#print axioms TSP.tail_perm
#print axioms TSP.eq_of_head_tail
#print axioms TSP.capacity

#print axioms TSP.cut_iff
#print axioms TSP.cuts_card
#print axioms TSP.rest_card
#print axioms TSP.separate
#print axioms TSP.combine
#print axioms TSP.route_sum
#print axioms TSP.decomposition

#print axioms TSP.Realizes.add
#print axioms TSP.Realizes.union
#print axioms TSP.alternatives
#print axioms TSP.construct

#print axioms TSP.metric_weights
#print axioms TSP.Tree.diag
#print axioms TSP.test_domain
#print axioms TSP.exact_routes
#print axioms TSP.cycle
#print axioms TSP.path

#print axioms TSP.central_upper
#print axioms TSP.central_lower
#print axioms TSP.balanced
#print axioms TSP.J_upper
#print axioms TSP.last_bound
#print axioms TSP.J_step
#print axioms TSP.rising
#print axioms TSP.falling
#print axioms TSP.J_lower

#print axioms TSP.H_ge
#print axioms TSP.H_nonneg
#print axioms TSP.J_symm
#print axioms TSP.smaller_split
#print axioms TSP.large_child
#print axioms TSP.balanced_child

#print axioms TSP.exponential
#print axioms TSP.dyadic_lower
#print axioms TSP.dyadic_upper

#print axioms TSP.log_bound
#print axioms TSP.growth
#print axioms TSP.eventually_four

#print axioms TSP.no_subfour

open Lean

/-- Count and check every compiled family declaration, including auxiliary names. -/
def auditTropicalTSP : CoreM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.TropicalTSP).isPrefixOf name then
      modules := modules + 1
      for n in data.constNames do
        if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{n} in {name} uses {ax}"
          unless used.contains ax do used := ax :: used
        checked := checked + 1
      IO.println s!"{name} {data.constNames.size}"
  if modules != 14 || checked == 0 then throwError "Unexpected scope {modules} / {checked}"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"

#eval auditTropicalTSP
