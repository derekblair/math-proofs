import MathProofs.PolyspacePoset.Traffic
import MathProofs.PolyspacePoset.Expansion

/-! Trust audit for the count and jump algorithms, including private and generated
declarations. Run separately against the newly built modules. -/

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut entries := 0
  let mut checked := 0
  let mut theorems := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless `MathProofs.PolyspacePoset |>.isPrefixOf m do continue
    seen := seen.insert m
    for ci in data.constants do
      entries := entries + 1
      -- A generated theorem may be serialized by more than one module.
      -- Match the owner of its single entry in the imported environment.
      let some idx := env.getModuleIdxFor? ci.name | throwError "missing owner for {ci.name}"
      unless env.header.moduleNames[idx]! == m do continue
      checked := checked + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      for a in ← Lean.collectAxioms ci.name do
        unless allowed.contains a do throwError "unexpected axiom {a} in {ci.name}"
        used := used.insert a
  IO.println s!"{seen.size} modules, {entries} stored entries, {checked} declarations, {theorems} theorem entries"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless seen.size == 33 && theorems ≥ 232 do throwError "incomplete audit"

#print axioms PolyspacePoset.midpoint_bijection
#print axioms PolyspacePoset.tails_card
#print axioms PolyspacePoset.countRow_split
#print axioms PolyspacePoset.counter_correct
#print axioms PolyspacePoset.row_subsets
#print axioms PolyspacePoset.exactCount_correct
#print axioms PolyspacePoset.entry_bits
#print axioms PolyspacePoset.Active.height
#print axioms PolyspacePoset.Active.lengths
#print axioms PolyspacePoset.work_bound
#print axioms PolyspacePoset.outer_A
#print axioms PolyspacePoset.outer_B
#print axioms PolyspacePoset.totalWork_bound
#print axioms PolyspacePoset.base_counter
#print axioms PolyspacePoset.bumps_put
#print axioms PolyspacePoset.gap_sum
#print axioms PolyspacePoset.tails_score
#print axioms PolyspacePoset.scores_split
#print axioms PolyspacePoset.bins_correct
#print axioms PolyspacePoset.tagged_correct
#print axioms PolyspacePoset.dual_ends
#print axioms PolyspacePoset.histogram_correct
#print axioms PolyspacePoset.minimum_correct
#print axioms PolyspacePoset.inner_operands
#print axioms PolyspacePoset.measured_spec
#print axioms PolyspacePoset.run_peak
#print axioms PolyspacePoset.run_bound
#print axioms PolyspacePoset.count_and_jumps
#print axioms PolyspacePoset.walk_fits
#print axioms PolyspacePoset.checkpoint_fits
#print axioms PolyspacePoset.bank_fits
#print axioms PolyspacePoset.matrix_sweep
#print axioms PolyspacePoset.pull_traffic
#print axioms PolyspacePoset.Volume.five_products
#print axioms PolyspacePoset.Volume.least_price
#print axioms PolyspacePoset.Volume.strict_gate
#print axioms PolyspacePoset.Volume.missing_bound
#print axioms PolyspacePoset.Volume.signed_transition
#print axioms PolyspacePoset.Volume.expand_value
#print axioms PolyspacePoset.Volume.expansion_count
#print axioms PolyspacePoset.Volume.numerator_value
#print axioms PolyspacePoset.Volume.recover
