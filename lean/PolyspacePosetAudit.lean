import MathProofs.PolyspacePoset.Headline
import MathProofs.PolyspacePoset.Alternatives
import MathProofs.PolyspacePoset.UniformDevice
import MathProofs.PolyspacePoset.SignedBudget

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
  unless seen.size == 406 && theorems ≥ 2269 do throwError "incomplete audit"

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
#print axioms PolyspacePoset.Machine.coeff_out
#print axioms PolyspacePoset.Machine.descending_out
#print axioms PolyspacePoset.Machine.inner_run
#print axioms PolyspacePoset.Machine.pass_spec
#print axioms PolyspacePoset.Machine.run_correct
#print axioms PolyspacePoset.Machine.run_limits
#print axioms PolyspacePoset.Machine.ripple_spec
#print axioms PolyspacePoset.Machine.mulBits_spec
#print axioms PolyspacePoset.Machine.numbered_scan
#print axioms PolyspacePoset.Machine.store_walk
#print axioms PolyspacePoset.Machine.scan_fits
#print axioms PolyspacePoset.Machine.fork_buffers
#print axioms PolyspacePoset.Machine.headline
#print axioms PolyspacePoset.Volume.midpoint
#print axioms PolyspacePoset.Volume.paths_correct
#print axioms PolyspacePoset.Volume.gate_equivalence
#print axioms PolyspacePoset.Volume.family_legal
#print axioms PolyspacePoset.Volume.generate_value
#print axioms PolyspacePoset.Volume.stream_recovery
#print axioms PolyspacePoset.Volume.stream_estimate
#print axioms PolyspacePoset.Volume.numerator_bits
#print axioms PolyspacePoset.Volume.partition_spec
#print axioms PolyspacePoset.Volume.moved
#print axioms PolyspacePoset.Volume.units_cover
#print axioms PolyspacePoset.Volume.independent_rest
#print axioms PolyspacePoset.Volume.prices_BC
#print axioms PolyspacePoset.Volume.routes
#print axioms PolyspacePoset.Volume.route_recovery
#print axioms PolyspacePoset.Serial.placed
#print axioms PolyspacePoset.Serial.search_sim
#print axioms PolyspacePoset.Serial.descend_sim
#print axioms PolyspacePoset.Serial.solve_sim
#print axioms PolyspacePoset.Serial.serial_count
#print axioms PolyspacePoset.Serial.returned
#print axioms PolyspacePoset.Serial.simultaneous
#print axioms PolyspacePoset.Serial.lookup_bits
#print axioms PolyspacePoset.Serial.inspect_resources
#print axioms PolyspacePoset.Volume.ant_price
#print axioms PolyspacePoset.Volume.route_A
#print axioms PolyspacePoset.Volume.four_bound
#print axioms PolyspacePoset.Volume.all_blocks
#print axioms PolyspacePoset.Volume.route_U
#print axioms PolyspacePoset.Volume.common_bound
#print axioms PolyspacePoset.Volume.chosen_time
#print axioms PolyspacePoset.Volume.prefix_average
#print axioms PolyspacePoset.Volume.deadlines_average
#print axioms PolyspacePoset.Volume.volume_expansion
#print axioms PolyspacePoset.Volume.sym_score
#print axioms PolyspacePoset.Volume.volume_identity
#print axioms PolyspacePoset.Volume.scaled_exact
#print axioms PolyspacePoset.Volume.exact_quotient
#print axioms PolyspacePoset.Volume.chosen_correct
#print axioms PolyspacePoset.Serial.divide_spec
#print axioms PolyspacePoset.Volume.recovery_bits
#print axioms PolyspacePoset.Volume.comparison
#print axioms PolyspacePoset.Volume.selection_spec
#print axioms PolyspacePoset.Volume.selected_run
#print axioms PolyspacePoset.Volume.numbered_results
#print axioms PolyspacePoset.Store.restrict_run
#print axioms PolyspacePoset.Store.bounded_ok
#print axioms PolyspacePoset.Store.transfer_spec
#print axioms PolyspacePoset.Store.sibling_returns
#print axioms PolyspacePoset.Store.board_children
#print axioms PolyspacePoset.Store.Formula.emitted
#print axioms PolyspacePoset.Store.early_ok
#print axioms PolyspacePoset.Store.maxima_ok
#print axioms PolyspacePoset.Store.cardinality
#print axioms PolyspacePoset.Store.ideal_ok
#print axioms PolyspacePoset.Store.cursor_ok
#print axioms PolyspacePoset.Store.cursor_cost
#print axioms PolyspacePoset.Store.word_add
#print axioms PolyspacePoset.Store.load_input
#print axioms PolyspacePoset.Store.read_numbered
#print axioms PolyspacePoset.Volume.tape_ok
#print axioms PolyspacePoset.Volume.generation
#print axioms PolyspacePoset.Volume.finish_ok
#print axioms PolyspacePoset.Volume.matching
#print axioms PolyspacePoset.Volume.generated_run
#print axioms PolyspacePoset.Store.sweep_code
#print axioms PolyspacePoset.Store.update_code
#print axioms PolyspacePoset.Store.board_sweep
#print axioms PolyspacePoset.Store.word_mul
#print axioms PolyspacePoset.Store.factorial_code
#print axioms PolyspacePoset.Store.price_code
#print axioms PolyspacePoset.Volume.weight_eval
#print axioms PolyspacePoset.Volume.generated_weight
#print axioms PolyspacePoset.Volume.word_paths
#print axioms PolyspacePoset.Volume.word_stream
#print axioms PolyspacePoset.Volume.word_route_value
#print axioms PolyspacePoset.Volume.bounded_count
#print axioms PolyspacePoset.Volume.bounded_numbered
#print axioms PolyspacePoset.Store.board_slots
#print axioms PolyspacePoset.Store.update_slots
#print axioms PolyspacePoset.Store.search_rows
#print axioms PolyspacePoset.Store.file_written
#print axioms PolyspacePoset.Store.board_lookup
#print axioms PolyspacePoset.Store.packed_answer
#print axioms PolyspacePoset.Store.choose_ok
#print axioms PolyspacePoset.Store.layers_ok
#print axioms PolyspacePoset.Store.join_code
#print axioms PolyspacePoset.Store.refresh_ok
#print axioms PolyspacePoset.Store.merge_slots
#print axioms PolyspacePoset.Store.singleton_code
#print axioms PolyspacePoset.Store.before_code
#print axioms PolyspacePoset.Store.fork_ok
#print axioms PolyspacePoset.Store.enumerate_ok
#print axioms PolyspacePoset.Store.try_ok
#print axioms PolyspacePoset.Store.descent_code
#print axioms PolyspacePoset.Store.descent_poly
#print axioms PolyspacePoset.Store.scratch_poly
#print axioms PolyspacePoset.Store.end_ok
#print axioms PolyspacePoset.Store.meet_ok
#print axioms PolyspacePoset.Store.pass_ok
#print axioms PolyspacePoset.Store.histogram_ok
#print axioms PolyspacePoset.Store.program_ok
#print axioms PolyspacePoset.Store.bit_execution
#print axioms PolyspacePoset.Store.matrix_execution
#print axioms PolyspacePoset.Store.loaded_execution
#print axioms PolyspacePoset.Store.assembled_run
#print axioms PolyspacePoset.Store.finite_steps
#print axioms PolyspacePoset.Store.tape_execution
#print axioms PolyspacePoset.Store.stream_agrees
#print axioms PolyspacePoset.Store.stream_execution
#print axioms PolyspacePoset.Store.small_step
#print axioms PolyspacePoset.Store.small_root
#print axioms PolyspacePoset.Store.poly_stepSize
#print axioms PolyspacePoset.Store.poly_rootSize
#print axioms PolyspacePoset.Store.putTask_tail
#print axioms PolyspacePoset.Store.putTask_len
#print axioms PolyspacePoset.Store.fetch_emit
#print axioms PolyspacePoset.Store.select_aligned
#print axioms PolyspacePoset.Store.flatten_room
#print axioms PolyspacePoset.Store.realizes
#print axioms PolyspacePoset.Store.online_run
#print axioms PolyspacePoset.Store.online_execution
#print axioms PolyspacePoset.Store.BitCursor.probes
#print axioms PolyspacePoset.Store.cursor_word
#print axioms PolyspacePoset.Store.renders
#print axioms PolyspacePoset.Store.render_bits
#print axioms PolyspacePoset.Store.serial_step
#print axioms PolyspacePoset.Store.journey_limits
#print axioms PolyspacePoset.Store.serial_control
#print axioms PolyspacePoset.Store.Physical.symbol_ok
#print axioms PolyspacePoset.Store.Physical.Path.iterate
#print axioms PolyspacePoset.Store.Physical.read_head
#print axioms PolyspacePoset.Store.Physical.nand_head
#print axioms PolyspacePoset.Store.Physical.write_head
#print axioms PolyspacePoset.Store.Physical.Balanced.arms
#print axioms PolyspacePoset.Store.Physical.exec_local
#print axioms PolyspacePoset.Store.Physical.emitted_size
#print axioms PolyspacePoset.Store.Physical.receive
#print axioms PolyspacePoset.Store.Physical.port_sizes
#print axioms PolyspacePoset.Store.Physical.physical_run
#print axioms PolyspacePoset.Store.Physical.physical_execution
#print axioms PolyspacePoset.Store.Physical.write_growth
#print axioms PolyspacePoset.Store.Physical.write_packet
#print axioms PolyspacePoset.Store.Physical.source_size
#print axioms PolyspacePoset.Store.Physical.write_flight
#print axioms PolyspacePoset.Store.Physical.integrated_run
#print axioms PolyspacePoset.Store.Physical.bare_run
#print axioms PolyspacePoset.Store.Physical.engine_space
#print axioms PolyspacePoset.Store.Physical.link_step
#print axioms PolyspacePoset.Store.Physical.extract_answers
#print axioms PolyspacePoset.Store.Physical.interpreter
#print axioms PolyspacePoset.Store.Physical.uniform_of_generator
#print axioms PolyspacePoset.Store.Physical.Builder.Runs.compile
#print axioms PolyspacePoset.Store.Physical.Builder.produces
#print axioms PolyspacePoset.Store.Physical.Builder.covered_device
#print axioms PolyspacePoset.Store.Physical.Builder.initial_program
#print axioms PolyspacePoset.Store.Physical.Builder.initial_device
#print axioms PolyspacePoset.Store.Physical.Builder.right_program
#print axioms PolyspacePoset.Store.Physical.Builder.handled_device
#print axioms PolyspacePoset.Store.Physical.Builder.generates_of_needed
#print axioms PolyspacePoset.Store.Physical.Builder.uniform_of_needed
#print axioms PolyspacePoset.Store.Physical.Builder.Division.quotient_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.device_divides
#print axioms PolyspacePoset.Store.Physical.Builder.Division.recovery_moves
#print axioms PolyspacePoset.Store.Physical.Builder.Division.recovery_space
#print axioms PolyspacePoset.Store.Physical.Builder.Division.recover_loaded
#print axioms PolyspacePoset.Store.Physical.Builder.Division.decomp_division
#print axioms PolyspacePoset.Store.Physical.Builder.field_run
#print axioms PolyspacePoset.Store.Physical.Builder.Makes.field
#print axioms PolyspacePoset.Store.Physical.Builder.Makes.sum
#print axioms PolyspacePoset.Store.Physical.Builder.Span.filter
#print axioms PolyspacePoset.Store.Physical.Builder.Span.probe
#print axioms PolyspacePoset.Store.Physical.Builder.field_program
#print axioms PolyspacePoset.Store.Physical.Builder.scan_program
#print axioms PolyspacePoset.Store.Physical.Builder.more_program
#print axioms PolyspacePoset.Store.Physical.Builder.Span.boardWrite
#print axioms PolyspacePoset.Store.Physical.Builder.print_core
#print axioms PolyspacePoset.Store.Physical.Builder.core_program
#print axioms PolyspacePoset.Store.Physical.Builder.Makes.search
#print axioms PolyspacePoset.Store.Physical.Builder.HalfAt.finish
#print axioms PolyspacePoset.Store.Physical.Builder.last_program
#print axioms PolyspacePoset.Store.Physical.Builder.Makes.binomial
#print axioms PolyspacePoset.Store.Physical.Builder.AskAt.layers
#print axioms PolyspacePoset.Store.Physical.Builder.RowsAt.join
#print axioms PolyspacePoset.Store.Physical.Builder.print_single
#print axioms PolyspacePoset.Store.Physical.Builder.print_refresh
#print axioms PolyspacePoset.Store.Physical.Builder.finish_program
#print axioms PolyspacePoset.Store.Physical.Builder.all_requests
#print axioms PolyspacePoset.Store.Physical.Builder.generator_exists
#print axioms PolyspacePoset.Store.Physical.Builder.count_and_minimum
#print axioms PolyspacePoset.Store.Physical.Builder.Division.add_pass
#print axioms PolyspacePoset.Store.Physical.Builder.Division.multiply_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.factorial_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.scale_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.prepare_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.post_poly
#print axioms PolyspacePoset.Store.Physical.Builder.Division.post_space
#print axioms PolyspacePoset.Store.Physical.Builder.Division.post_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.recover_stream
#print axioms PolyspacePoset.Store.Physical.Builder.Division.scaled_decomposition
#print axioms PolyspacePoset.Store.Physical.Builder.measured_device
#print axioms PolyspacePoset.Store.Physical.Builder.price_A_execution
#print axioms PolyspacePoset.Store.Physical.Builder.Runs.translate
#print axioms PolyspacePoset.Store.Physical.Builder.Runs.redirect_bits
#print axioms PolyspacePoset.Store.Physical.Builder.Runs.isolate_bits
#print axioms PolyspacePoset.Store.Physical.Builder.Marked.process
#print axioms PolyspacePoset.Store.Physical.Builder.Division.fold_factors
#print axioms PolyspacePoset.Store.Physical.Builder.Division.borrow_scan
#print axioms PolyspacePoset.Store.Physical.Builder.Division.compare_factors
#print axioms PolyspacePoset.Store.Physical.Builder.Division.cross_price
#print axioms PolyspacePoset.Store.Physical.Builder.Division.PriceFields.select
#print axioms PolyspacePoset.Store.Physical.Builder.Division.price_device
#print axioms PolyspacePoset.Store.Physical.Builder.Division.transfer_program
#print axioms PolyspacePoset.Store.Physical.Builder.Division.from_bank
#print axioms PolyspacePoset.Store.Physical.Builder.Division.resident_recovery
#print axioms PolyspacePoset.Store.Physical.Builder.joint_len
#print axioms PolyspacePoset.Store.Physical.Builder.history_stage
#print axioms PolyspacePoset.Store.Physical.Builder.next_partition
#print axioms PolyspacePoset.Store.Physical.Builder.match_pass
#print axioms PolyspacePoset.Store.Physical.Builder.three_matchings
#print axioms PolyspacePoset.Store.Physical.Builder.fields_from_matches
#print axioms PolyspacePoset.Store.Physical.Builder.matrix_selector
#print axioms PolyspacePoset.Store.Physical.Builder.selected_split
#print axioms PolyspacePoset.Store.Physical.Builder.matrix_decomposition
#print axioms PolyspacePoset.Store.Physical.Builder.dispatch_bits
#print axioms PolyspacePoset.Store.Physical.Builder.branch_bound
#print axioms PolyspacePoset.Store.Physical.Builder.terms_for
#print axioms PolyspacePoset.Store.Physical.Builder.extend_form
#print axioms PolyspacePoset.Store.Physical.Builder.missing_lower
#print axioms PolyspacePoset.Store.Physical.Builder.met_upper
#print axioms PolyspacePoset.Store.Physical.Builder.first_at
#print axioms PolyspacePoset.Store.Physical.Builder.degree_at
#print axioms PolyspacePoset.Store.Physical.Builder.Edges.allow
#print axioms PolyspacePoset.Store.Physical.Builder.Edges.accept
#print axioms PolyspacePoset.Store.Physical.Builder.Edges.degree
#print axioms PolyspacePoset.Store.Physical.Builder.LeafRows.degree
#print axioms PolyspacePoset.Store.Physical.Builder.Marked.pipe
#print axioms PolyspacePoset.Store.Physical.Builder.Division.divide_factors
#print axioms PolyspacePoset.Store.Physical.Builder.Division.divide_printed
#print axioms PolyspacePoset.Store.Physical.Builder.LeafRows.weight
#print axioms PolyspacePoset.Store.Physical.Builder.singleton_device
#print axioms PolyspacePoset.Store.Physical.Builder.Division.shift_left
#print axioms PolyspacePoset.Store.Physical.Builder.Division.multiply_add
#print axioms PolyspacePoset.Store.Physical.Builder.Division.join_prog
#print axioms PolyspacePoset.Store.Physical.Builder.Division.join_bits
#print axioms PolyspacePoset.Store.Physical.Builder.Division.join_marked
#print axioms PolyspacePoset.Store.Physical.Builder.Division.word_join_marked
#print axioms PolyspacePoset.Store.Physical.Builder.Division.product_marked
#print axioms PolyspacePoset.Store.Physical.Builder.Division.sum_marked
#print axioms PolyspacePoset.Store.Physical.Builder.Division.delimit_run
#print axioms PolyspacePoset.Store.Physical.Builder.Division.read_residue
#print axioms PolyspacePoset.Store.Physical.Builder.Signed.safe_child
#print axioms PolyspacePoset.Store.Physical.Builder.Signed.calls_eq
#print axioms PolyspacePoset.Store.Physical.Builder.signed_device
#print axioms PolyspacePoset.Store.Physical.Builder.opening_device
#print axioms PolyspacePoset.Store.Physical.Builder.Stacked.step
#print axioms PolyspacePoset.Store.Physical.Builder.Stacked.space
#print axioms PolyspacePoset.Store.Physical.Builder.Signed.collect
#print axioms PolyspacePoset.Store.Physical.Builder.Signed.expand
#print axioms PolyspacePoset.Store.Physical.Builder.deposit_device
#print axioms PolyspacePoset.Store.Physical.Builder.visit_charge
#print axioms PolyspacePoset.Store.Physical.Builder.visit_value
#print axioms PolyspacePoset.Store.Physical.Builder.visits_complete
#print axioms PolyspacePoset.Store.Physical.Builder.signed_budget
