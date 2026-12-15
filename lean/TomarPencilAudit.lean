import Lean.Util.CollectAxioms
import MathProofs.TomarPencil

/-! Audit the Tomar pencil modules, including private declarations.
The type checks make any remaining explicit premises visible. -/
open Lean
#check TomarPencil.label_census
#check TomarPencil.complete
#check TomarPencil.Pencil.concentrated
#check TomarPencil.exclude_pencil
#check TomarPencil.exclude_of_labels
#check TomarPencil.exclude_of_parallel
#check TomarPencil.exclude_of_matching
#check TomarPencil.exclude_of_packing
#check TomarPencil.exclude_of_classified
#check TomarPencil.exclude_of_cliques
#print axioms TomarPencil.named
#print axioms TomarPencil.label_census
#print axioms TomarPencil.eight_census
#print axioms TomarPencil.complete
#print axioms TomarPencil.Pencil.concentrated
#print axioms TomarPencil.Atlas.verified
#print axioms TomarPencil.Projections.verified
#print axioms TomarPencil.Catalog.verified
#print axioms TomarPencil.exclude_pencil
#print axioms TomarPencil.exclude_of_labels
#print axioms TomarPencil.exclude_of_cap
#print axioms TomarPencil.exclude_of_parallel
#print axioms TomarPencil.exclude_of_matching
#print axioms TomarPencil.parallel_of_matching
#print axioms TomarPencil.TD.Skeleton.Selection.double_turn
#print axioms TomarPencil.TD.Skeleton.Selection.balanced_targets
#print axioms TomarPencil.TD.Skeleton.reject_nine
#print axioms TomarPencil.TD.Skeleton.afterNine_nonempty
#print axioms TomarPencil.TD.Skeleton.packing
#print axioms TomarPencil.parallel_of_packing
#print axioms TomarPencil.exclude_of_packing
#print axioms TomarPencil.TD.Skeleton.Selection.overlap
#print axioms TomarPencil.TD.Skeleton.Selection.patterns
#print axioms TomarPencil.TD.Skeleton.Selection.uniform_lines
#print axioms TomarPencil.TD.Skeleton.Selection.mixed_six
#print axioms TomarPencil.TD.Skeleton.Selection.classify
#print axioms TomarPencil.packing_of_classified
#print axioms TomarPencil.exclude_of_classified
#print axioms TomarPencil.TD.Skeleton.twelve
#print axioms TomarPencil.TD.Skeleton.clique_of_success
#print axioms TomarPencil.TD.Skeleton.targets_card
#print axioms TomarPencil.TD.Skeleton.afterNine_iff
#print axioms TomarPencil.TD.Skeleton.reject_pattern
#print axioms TomarPencil.TD.Skeleton.reject_anchor
#print axioms TomarPencil.cliques_iff_parallel
#print axioms TomarPencil.cliques_iff_packing
#print axioms TomarPencil.packing_of_cliques
#print axioms TomarPencil.exclude_of_cliques

#eval show CoreM Unit from do
  let env ← getEnv
  let mut seen : Array Name := #[]
  let mut decls := 0
  let mut thms := 0
  let mut mods := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.TomarPencil).isPrefixOf name then
      mods := mods + 1
      IO.println s!"checked {name} {data.constNames.size}"
      for n in data.constNames do
        decls := decls + 1
        if (← getConstInfo n).isTheorem then thms := thms + 1
        for a in (← collectAxioms n) do
          unless [`propext,`Classical.choice,`Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n}"
          unless seen.contains a do seen := seen.push a
  if mods == 0 || decls == 0 then throwError "No Tomar pencil declarations found"
  IO.println s!"modules={mods} declarations={decls} theorems={thms} axioms={seen}"
