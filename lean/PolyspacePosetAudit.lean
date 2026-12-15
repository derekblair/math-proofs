import MathProofs.PolyspacePoset.Main

/-! Trust audit for the base counter, including private and generated
declarations. Run separately against the newly built modules. -/

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless `MathProofs.PolyspacePoset |>.isPrefixOf m do continue
    seen := seen.insert m
    for ci in data.constants do
      checked := checked + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      for a in ← Lean.collectAxioms ci.name do
        unless allowed.contains a do throwError "unexpected axiom {a} in {ci.name}"
        used := used.insert a
  IO.println s!"{seen.size} modules, {checked} declarations, {theorems} theorem entries"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless seen.size == 17 && theorems ≥ 116 do throwError "incomplete audit"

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
