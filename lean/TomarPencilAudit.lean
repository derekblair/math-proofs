import Lean.Util.CollectAxioms
import MathProofs.TomarPencil

/-! Audit the Tomar pencil modules, including private declarations.
The type checks make any remaining explicit premises visible. -/
-- Require the original type and the page-one formulation with all
-- incidence predicates expanded. Extra proof inputs would fail these checks.
section Statements
open TomarPencil Configuration Finset
open scoped Classical

example {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L} :
    IsEmpty (Pencil A) := no_pencil

example {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    (ord : ProjectivePlane.order P L = 12) (K : Finset P)
    (arc : ∀ l : L, (K.filter (· ∈ l)).card = 0 ∨ (K.filter (· ∈ l)).card = 4)
    (o : P) (X : Fin 4 → Finset P) (sub : ∀ i, X i ⊆ K)
    (plane : ∀ i, (X i).card = 13 ∧ ∀ l : L,
      2 ≤ ((X i).filter (· ∈ l)).card → ((X i).filter (· ∈ l)).card = 4)
    (shared : ∀ i j, i ≠ j → ∃ l : L, o ∈ l ∧ (K.filter (· ∈ l)).Nonempty ∧
      X i ∩ X j = K.filter (· ∈ l))
    (six : ∀ i j k r, i ≠ j → k ≠ r → X i ∩ X j = X k ∩ X r →
      (i = k ∧ j = r) ∨ (i = r ∧ j = k)) : False :=
  no_projective_pencil ord K arc o X sub plane shared six

end Statements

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
#check TomarPencil.mixedPlacement
#check TomarPencil.exclude_of_uniform
#check TomarPencil.exclude_of_seven
#check TomarPencil.Uniform.Exclusion
#check TomarPencil.Uniform.Signs
#check TomarPencil.Uniform.Endings
#check TomarPencil.uniform_of_tables
#check TomarPencil.exclude_of_tables
#check TomarPencil.exclude_of_checks
#check TomarPencil.Uniform.signs
#check TomarPencil.Uniform.endings
#check TomarPencil.Uniform.exclusion
#check TomarPencil.uniformCases
#check TomarPencil.no_pencil
#check TomarPencil.uniformSeven
#check TomarPencil.cliqueCases
#check TomarPencil.packingCases
#check TomarPencil.parallelCases
#check TomarPencil.TD.Skeleton.reject_aligned
#check TomarPencil.TD.Extension.no_aligned_triplet
#check TomarPencil.Axis.mem_of_contains
#check TomarPencil.Axis.disjoint
#check TomarPencil.Arc.inter_block
#check TomarPencil.Axis.off_unique
#check TomarPencil.Arc.eight_of_axis
#check TomarPencil.Arc.three_through
#check TomarPencil.Arc.six_of_cap
#check TomarPencil.Arc.eight_planes
#check TomarPencil.Pencil.six_distinct
#check TomarPencil.SixDistinct.centre_mem
#check TomarPencil.Pencil.ofLines
#check TomarPencil.Ambient.line_size
#check TomarPencil.Ambient.traces_of_embedding
#check TomarPencil.Ambient.arc_size
#check TomarPencil.Ambient.secants
#check TomarPencil.Ambient.closed
#check TomarPencil.no_six_lines
#check TomarPencil.no_projective_pencil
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

#print axioms TomarPencil.Mixed.LatinMap.standardize
#print axioms TomarPencil.Mixed.reordered
#print axioms TomarPencil.Mixed.diagonal_of
#print axioms TomarPencil.Mixed.track_ext
#print axioms TomarPencil.TD.Skeleton.Selection.Corner.same_class
#print axioms TomarPencil.TD.Skeleton.Selection.Cohort.anywhere
#print axioms TomarPencil.TD.Skeleton.Selection.opposite_strip
#print axioms TomarPencil.TD.Skeleton.Selection.pairing
#print axioms TomarPencil.TD.Skeleton.Selection.Names.route
#print axioms TomarPencil.TD.Skeleton.Selection.Names.pair_track
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.assignment
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.unique
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.remaining_pair
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.tile_exists
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.first_tests
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.second_tests
#print axioms TomarPencil.TD.Skeleton.Selection.Band.distinct
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.bands
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.diagonal
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.separate_at
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.place_line
#print axioms TomarPencil.TD.Skeleton.Selection.Pairing.chart
#print axioms TomarPencil.mixedPlacement
#print axioms TomarPencil.cliques_of_uniform
#print axioms TomarPencil.exclude_of_uniform
#print axioms TomarPencil.TD.Skeleton.Separate.bound_overlap
#print axioms TomarPencil.TD.Skeleton.Separate.recognize
#print axioms TomarPencil.TD.Skeleton.Separate.fan_degrees
#print axioms TomarPencil.TD.Skeleton.two_away
#print axioms TomarPencil.TD.Skeleton.Separate.forced
#print axioms TomarPencil.TD.Skeleton.five_split
#print axioms TomarPencil.TD.Skeleton.Separate.fill_eq
#print axioms TomarPencil.TD.Skeleton.Clique.seven
#print axioms TomarPencil.TD.Skeleton.Seven.clique
#print axioms TomarPencil.uniform_iff_seven
#print axioms TomarPencil.exclude_of_seven
#print axioms TomarPencil.Uniform.law
#print axioms TomarPencil.Uniform.Net.read
#print axioms TomarPencil.Uniform.plane
#print axioms TomarPencil.Uniform.grid
#print axioms TomarPencil.Uniform.frame
#print axioms TomarPencil.Uniform.model
#print axioms TomarPencil.Uniform.Model.covers
#print axioms TomarPencil.Uniform.Model.target_rows
#print axioms TomarPencil.Uniform.Model.target_mixed
#print axioms TomarPencil.Uniform.Model.target_lines
#print axioms TomarPencil.Uniform.Model.spread
#print axioms TomarPencil.Uniform.Model.nine
#print axioms TomarPencil.Uniform.Model.passes
#print axioms TomarPencil.Uniform.Fits.cells
#print axioms TomarPencil.Uniform.Positive.third
#print axioms TomarPencil.Uniform.Positive.normal_form
#print axioms TomarPencil.Uniform.Passes.normalize
#print axioms TomarPencil.Uniform.exclusion_of_checks
#print axioms TomarPencil.uniform_of_tables
#print axioms TomarPencil.exclude_of_tables
#print axioms TomarPencil.exclude_of_checks
#print axioms TomarPencil.Uniform.Sign.relations
#print axioms TomarPencil.Uniform.Sign.contradiction
#print axioms TomarPencil.Uniform.Sign.Possible.allowed
#print axioms TomarPencil.Uniform.Sign.white
#print axioms TomarPencil.Uniform.Sign.wide
#print axioms TomarPencil.Uniform.Cover.Matrix.walk
#print axioms TomarPencil.Uniform.Cover.indexed
#print axioms TomarPencil.Uniform.Cover.Catalog.impossible
#print axioms TomarPencil.Uniform.Cover.Case0.impossible
#print axioms TomarPencil.Uniform.Cover.View.choice
#print axioms TomarPencil.exclude_of_signs
#print axioms TomarPencil.Uniform.signs
#print axioms TomarPencil.Uniform.endings
#print axioms TomarPencil.Uniform.exclusion
#print axioms TomarPencil.uniformCases
#print axioms TomarPencil.no_pencil
#print axioms TomarPencil.uniformSeven
#print axioms TomarPencil.cliqueCases
#print axioms TomarPencil.packingCases
#print axioms TomarPencil.parallelCases
#print axioms TomarPencil.TD.Skeleton.reject_aligned
#print axioms TomarPencil.TD.Extension.no_aligned_triplet
#print axioms TomarPencil.Axis.mem_of_contains
#print axioms TomarPencil.Axis.disjoint
#print axioms TomarPencil.Arc.inter_block
#print axioms TomarPencil.Axis.off_unique
#print axioms TomarPencil.Arc.eight_of_axis
#print axioms TomarPencil.Arc.three_through
#print axioms TomarPencil.Arc.six_of_cap
#print axioms TomarPencil.Arc.eight_planes
#print axioms TomarPencil.Pencil.six_distinct
#print axioms TomarPencil.SixDistinct.centre_mem
#print axioms TomarPencil.Pencil.ofLines
#print axioms TomarPencil.Ambient.line_size
#print axioms TomarPencil.Ambient.traces_of_embedding
#print axioms TomarPencil.Ambient.arc_size
#print axioms TomarPencil.Ambient.secants
#print axioms TomarPencil.Ambient.closed
#print axioms TomarPencil.no_six_lines
#print axioms TomarPencil.no_projective_pencil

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
