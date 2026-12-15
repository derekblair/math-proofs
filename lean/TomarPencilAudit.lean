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
#check TomarPencil.exclude_of_branches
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

#print axioms TomarPencil.TD.Skeleton.Selection.far_trans
#print axioms TomarPencil.TD.Skeleton.Selection.corner_at
#print axioms TomarPencil.TD.Skeleton.Selection.has_layout
#print axioms TomarPencil.TD.Skeleton.Selection.Layout.covers
#print axioms TomarPencil.TD.Skeleton.Selection.Layout.names
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.turn_ne
#print axioms TomarPencil.TD.Skeleton.Selection.both_orders
#print axioms TomarPencil.TD.Skeleton.Selection.paired_count
#print axioms TomarPencil.TD.Skeleton.Selection.remaining_count
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.arms
#print axioms TomarPencil.TD.Skeleton.Selection.Layout.take_rows
#print axioms TomarPencil.TD.Skeleton.Selection.families
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.coupled_next
#print axioms TomarPencil.TD.Skeleton.Selection.couple_cycle
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.shared_right
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.inverse
#print axioms TomarPencil.TD.Skeleton.Selection.shared_classes
#print axioms TomarPencil.TD.Skeleton.Selection.omitted_line
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.diagonal_entries
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.different_classes
#print axioms TomarPencil.Mixed.normalize
#print axioms TomarPencil.Mixed.Numbering.hub
#print axioms TomarPencil.Mixed.affine
#print axioms TomarPencil.Mixed.trajectory
#print axioms TomarPencil.Mixed.coupled
#print axioms TomarPencil.Mixed.checked
#print axioms TomarPencil.Mixed.no_diagram
#print axioms TomarPencil.Mixed.Chart.bound
#print axioms TomarPencil.Mixed.Chart.six_lines
#print axioms TomarPencil.Mixed.Chart.diagram
#print axioms TomarPencil.Mixed.Chart.impossible
#print axioms TomarPencil.TD.Skeleton.aligned_count
#print axioms TomarPencil.TD.Skeleton.Vertex.transport
#print axioms TomarPencil.TD.Skeleton.Clique.hall
#print axioms TomarPencil.TD.Skeleton.reject_of_hall
#print axioms TomarPencil.TD.Skeleton.reject_of_five
#print axioms TomarPencil.TD.Skeleton.internal_agreement
#print axioms TomarPencil.TD.Skeleton.Selection.diagonal_class
#print axioms TomarPencil.TD.Skeleton.five_partners
#print axioms TomarPencil.TD.Skeleton.Clique.five
#print axioms TomarPencil.cliques_of_branches
#print axioms TomarPencil.exclude_of_branches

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
