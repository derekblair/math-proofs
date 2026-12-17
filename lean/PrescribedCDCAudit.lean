import MathProofs.PrescribedCDC
import Lean

/-! Named milestones and a dependency audit of every compiled declaration. -/

#print axioms MarkedTreeCut.sparse_ghosts_rule_out_all_obstructions
#print axioms MarkedTreeCut.robust_has_flow_of_ambient_catalogue
#print axioms MarkedTreeCut.FivePalette.has_flow_of_five_terminal
#print axioms MarkedTreeCut.FivePalette.Valid.solver
#print axioms MarkedTreeCut.FivePalette.Relative.valid
#print axioms MarkedTreeCut.FivePalette.SparseTests.sufficient
#print axioms MarkedTreeCut.FivePalette.separated_pair
#print axioms MarkedTreeCut.FivePalette.Register.first_pair
#print axioms MarkedTreeCut.FivePalette.Register.accepted
#print axioms MarkedTreeCut.FivePalette.Register.solver
#print axioms MarkedTreeCut.TreeOrientation.cubic_inputs_lift_abstract_solver
#print axioms PrescribedCoverAlgebra.prescribed_five_algebra
#print axioms PrescribedCoverAlgebra.unindexed_cubic_to_prescribed_five
#print axioms PrescribedCoverAlgebra.Circuits.labels
#print axioms PrescribedCoverAlgebra.solve_circuits
#print axioms PrescribedCDC.of_checked_table
#print axioms PrescribedCDC.of_relative_check
#print axioms PrescribedCDC.of_register

#print axioms MarkedTreeCut.FivePalette.Register.checkIndex
#print axioms MarkedTreeCut.FivePalette.Register.all_blocks
#print axioms MarkedTreeCut.FivePalette.Register.rows_stable
#print axioms MarkedTreeCut.FivePalette.join_comm_stable
#print axioms MarkedTreeCut.FivePalette.Register.all_safe
#print axioms MarkedTreeCut.FivePalette.Register.many_points
#print axioms MarkedTreeCut.FivePalette.Register.leaf_pass
#print axioms MarkedTreeCut.FivePalette.Contact.pass
#print axioms MarkedTreeCut.FivePalette.Full.join
#print axioms MarkedTreeCut.FivePalette.Register.Orders.flip
#print axioms MarkedTreeCut.FivePalette.Register.screened_sound
#print axioms MarkedTreeCut.FivePalette.Register.accepted_of_residual
#print axioms PrescribedCDC.of_residual

#print axioms MarkedTreeCut.FivePalette.Register.Packed.placement
#print axioms MarkedTreeCut.FivePalette.Register.Packed.cols_valid
#print axioms MarkedTreeCut.FivePalette.Register.Packed.check_left
#print axioms MarkedTreeCut.FivePalette.Register.Packed.check_right
#print axioms MarkedTreeCut.FivePalette.Register.Packed.field_of_mem
#print axioms MarkedTreeCut.FivePalette.Register.Packed.tiny_profiles
#print axioms MarkedTreeCut.FivePalette.Register.Packed.huge_profiles
#print axioms MarkedTreeCut.FivePalette.Register.Packed.atom_pass
#print axioms MarkedTreeCut.FivePalette.Register.Packed.interp_pass
#print axioms MarkedTreeCut.FivePalette.Register.Packed.tail_contact
#print axioms MarkedTreeCut.FivePalette.Register.contact_relative
#print axioms MarkedTreeCut.FivePalette.Register.terminal
#print axioms MarkedTreeCut.FivePalette.Register.residual_of_closure
#print axioms MarkedTreeCut.FivePalette.Register.accepted_of_closure
#print axioms PrescribedCDC.of_closure

#print axioms MarkedTreeCut.FivePalette.Register.Packed.exists_field
#print axioms MarkedTreeCut.FivePalette.Register.Packed.pre_index
#print axioms MarkedTreeCut.FivePalette.Register.Packed.image_eq
#print axioms MarkedTreeCut.FivePalette.Register.Packed.caps_le
#print axioms MarkedTreeCut.FivePalette.Register.Packed.group_correct
#print axioms MarkedTreeCut.FivePalette.Register.Packed.batches
#print axioms MarkedTreeCut.FivePalette.Register.Packed.covered
#print axioms MarkedTreeCut.FivePalette.Register.Packed.leaf_joins
#print axioms MarkedTreeCut.FivePalette.Register.closure_of_tail
#print axioms MarkedTreeCut.FivePalette.Register.accepted_of_tail
#print axioms PrescribedCDC.of_tail

#print axioms MarkedTreeCut.FivePalette.Register.Tail.laneRename_onto
#print axioms MarkedTreeCut.FivePalette.Register.Tail.thin_covers
#print axioms MarkedTreeCut.FivePalette.Register.Tail.Facts.slot_closed
#print axioms MarkedTreeCut.FivePalette.Register.Tail.Facts.ordered
#print axioms MarkedTreeCut.FivePalette.Register.Tail.Facts.tail_closed
#print axioms MarkedTreeCut.FivePalette.Register.Tail.facts
#print axioms MarkedTreeCut.FivePalette.Register.Tail.windows_ok
#print axioms MarkedTreeCut.FivePalette.Register.Tail.Checks.all_chunks
#print axioms MarkedTreeCut.FivePalette.Register.Tail.all_checked
#print axioms MarkedTreeCut.FivePalette.Register.tail_closed
#print axioms MarkedTreeCut.FivePalette.Register.accepted_true
#print axioms PrescribedCDC.main

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.PrescribedCDC).isPrefixOf name then
      modules := modules + 1
      let mut count : Nat := 0
      for n in data.constNames do
        match env.find? n with
        | none => throwError "Missing declaration {n}"
        | some (.thmInfo _) => count := count + 1
        | some (.axiomInfo _) => throwError "Local axiom {n}"
        | _ => pure ()
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{name} / {n} uses {ax}"
          unless used.contains ax do used := ax :: used
      IO.println s!"{name} declarations={data.constNames.size} theorems={count}"
      total := total + data.constNames.size
      thms := thms + count
  unless modules == 125 && thms > 0 do throwError "Wrong module scope"
  IO.println s!"MODULES={modules} DECLARATIONS={total} THEOREMS={thms}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"
