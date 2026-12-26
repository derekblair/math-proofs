import Lean.Util.CollectAxioms
import MathProofs.ATSPCore

#check ATSPCore.tour_iff_reaches
#print ATSPCore.Network.represents
#print ATSPCore.Certified
#check ATSPCore.exact_relaxation
#check ATSPCore.certified_iff
#check ATSPCore.recognized_iff
#check ATSPCore.Network.failure
#check ATSPCore.Network.success
#check ATSPCore.search_size
#check ATSPCore.Word.correct
#check ATSPCore.Word.calls_bound
#print ATSPCore.branch
#check ATSPCore.branch_tilt
#check ATSPCore.plain747
#check ATSPCore.overlay94
#check ATSPCore.physical_cut
#check ATSPCore.split_exact
#check ATSPCore.signal_support
#check ATSPCore.Packing.solve_iff
#check ATSPCore.Hungarian.correct
#print ATSPCore.solve
#check ATSPCore.solver_correct
#check ATSPCore.solver_recognized
#check ATSPCore.candidate_bound
#check ATSPCore.layer_bound
#check ATSPCore.Hungarian.build_bound
#print ATSPCore.Factors
#print ATSPCore.Minimum
#check ATSPCore.plain_minimum
#check ATSPCore.solver_minimum
#check ATSPCore.Stream.plain_optimum
#check ATSPCore.Stream.overlay_optimum
#check ATSPCore.Stream.optimize_eq
#check ATSPCore.Stream.plain_calls
#check ATSPCore.Stream.overlay_calls
#check ATSPCore.Stream.traversal_bound
#check ATSPCore.Stream.word_depth
#check ATSPCore.tilt
#print ATSPCore.Stream.Room
#check ATSPCore.Stream.eventual_room
#check ATSPCore.Stream.fixed_room
#check ATSPCore.Stream.reported_calls
#check ATSPCore.clamp_walks
#check ATSPCore.clamped_failure
#check ATSPCore.clamped_nodes
#check ATSPCore.Fallback.optimum
#check ATSPCore.Fallback.calls
#print ATSPCore.Answer
#print ATSPCore.dispatch
#check ATSPCore.dispatch_correct
#check ATSPCore.factor_dispatch
#print ATSPCore.recover
#check ATSPCore.recover_spec
#check ATSPCore.Hungarian.history_length
#check ATSPCore.Hungarian.history_bound
#print ATSPCore.Hungarian.scanBits
#check ATSPCore.Hungarian.scan_bounds
#check ATSPCore.Hungarian.edge_scans
#print ATSPCore.Circuit.Net
#check ATSPCore.Circuit.Makes.compiled
#check ATSPCore.Circuit.make
#check ATSPCore.Circuit.iterate
#check ATSPCore.Circuit.foldList
#print ATSPCore.Circuit.Instance
#print ATSPCore.Circuit.oracleNet
#check ATSPCore.Circuit.oracle_run
#print ATSPCore.Circuit.searchBits
#print ATSPCore.Circuit.SearchAnswer
#print ATSPCore.Circuit.time
#print ATSPCore.Circuit.live
#check ATSPCore.Circuit.recognition_resources
#check ATSPCore.Circuit.oracle_implements
#check ATSPCore.Circuit.oracle_size
#check ATSPCore.Circuit.generated_recognition
#check ATSPCore.Circuit.after_search
#print ATSPCore.Cells.Cmd
#print ATSPCore.Cells.Runs
#print ATSPCore.Cells.searchCmd
#check ATSPCore.Cells.search_sim
#check ATSPCore.Cells.cell_recognition
#check ATSPCore.Cells.Runs.rename
#check ATSPCore.Cells.binary_run
#check ATSPCore.Cells.pick_run
#print ATSPCore.Cells.frontCmd
#check ATSPCore.Cells.front_run
#check ATSPCore.Cells.cell_front
#print ATSPCore.Cells.evalCmd
#check ATSPCore.Cells.eval_sim
#check ATSPCore.Cells.cell_time_pow
#check ATSPCore.Cells.size_eval
#check ATSPCore.Cells.eval_room
#print ATSPCore.Cells.fallCmd
#check ATSPCore.Cells.fall_run
#check ATSPCore.Cells.fall_optimum
#check ATSPCore.Cells.fall_code
#check ATSPCore.Cells.fall_room
#print ATSPCore.Cells.Optimizes
#print ATSPCore.Cells.recoverCmd
#check ATSPCore.Cells.recover_run
#check ATSPCore.Cells.cell_recover
#print ATSPCore.Circuit.arithmetic
#check ATSPCore.Circuit.packed_inj
#check ATSPCore.Circuit.select_bound
#check ATSPCore.Circuit.evaluation
#check ATSPCore.Circuit.path_bill
#check ATSPCore.Circuit.path_decision
#check ATSPCore.Circuit.compose_search
#check ATSPCore.Circuit.tableProgram
#check ATSPCore.Circuit.build_table
#check ATSPCore.Circuit.path_resources
#check ATSPCore.Circuit.combined
#print ATSPCore.Circuit.pairTime
#print ATSPCore.Circuit.pairSpace
#check ATSPCore.Circuit.price_pair
#print ATSPCore.Chip.Branch
#check ATSPCore.Chip.reduce_correct
#check ATSPCore.Chip.port_count
#print ATSPCore.Chip.width
#print ATSPCore.Chip.matchFee
#print ATSPCore.Chip.matchNet
#check ATSPCore.Chip.match_size
#check ATSPCore.Chip.match_program
#check ATSPCore.Circuit.reachBits
#print ATSPCore.Guard.Guess
#print ATSPCore.Guard.guardNet
#check ATSPCore.Guard.guard_program
#print ATSPCore.Meter.FitsRun
#print ATSPCore.Meter.Kit
#check ATSPCore.Meter.toolkit
#print ATSPCore.Meter.kit
#check ATSPCore.Meter.sequence_bound
#check ATSPCore.Meter.shape_iff
#check ATSPCore.Meter.assign_ok
#check ATSPCore.Meter.slots
#check ATSPCore.Meter.state_count
#check ATSPCore.Meter.route_ok
#check ATSPCore.Meter.price_ok
#check ATSPCore.Meter.optimize_ok
#print ATSPCore.Meter.workCap
#check ATSPCore.Meter.resources
#check ATSPCore.Meter.image_unique
#check ATSPCore.Meter.program_size
#check ATSPCore.Meter.polynomial
#print ATSPCore.Meter.PricedRun
#print ATSPCore.Meter.allowance
#check ATSPCore.Meter.structured_time
#check ATSPCore.Meter.overlay_run
#check ATSPCore.Meter.five_rates
#check ATSPCore.Meter.fallback_ok
#print ATSPCore.Meter.Pick.stepProgram
#check ATSPCore.Meter.Pick.one_step
#check ATSPCore.Meter.decode_ok
#check ATSPCore.Meter.encoded_search
#check ATSPCore.Meter.encoded_generated
#check ATSPCore.Meter.dispatch_ok
#check ATSPCore.Meter.overlay_ok
#check ATSPCore.Meter.recover_ok
#check ATSPCore.Meter.family_size
#check ATSPCore.Meter.peak_poly
#print ATSPCore.Meter.Shelf.Generated
#check ATSPCore.Meter.full_recovery
#print ATSPCore.Meter.detectNet
#check ATSPCore.Meter.generated_detector
#check ATSPCore.Meter.optimize
#check ATSPCore.Meter.chooseRun
#check ATSPCore.Meter.compute
#print ATSPCore.Emit.wiring
#check ATSPCore.Emit.wired
#check ATSPCore.Emit.wiring_length
#check ATSPCore.Meter.prepared_data
#check ATSPCore.Meter.prepared_prices
#check ATSPCore.Meter.prepare_ok
#check ATSPCore.Meter.dispatch_bits
#check ATSPCore.Meter.all_code
#check ATSPCore.Meter.continuation
#check ATSPCore.Tape.Signed.represent
#check ATSPCore.Tape.Signed.correct
#check ATSPCore.Tape.read_ok
#check ATSPCore.Tape.parse_all
#check ATSPCore.Tape.scan_ok
#check ATSPCore.Tape.input_size
#check ATSPCore.Tape.input_length
#check ATSPCore.Tape.collect_ok
#check ATSPCore.Tape.tape_code
#check ATSPCore.Tape.polynomial
#check ATSPCore.Tape.run
#print ATSPCore.Tape.Solved
#check ATSPCore.Tape.plain_time
#check ATSPCore.Tape.overlay_time
#check ATSPCore.Tape.recovery
#print ATSPCore.Typed.OneSided
#print ATSPCore.Typed.Rect
#print ATSPCore.Typed.Tri
#check ATSPCore.Typed.oneSided_iff
#check ATSPCore.Typed.violation_spec
#check ATSPCore.Typed.failure
#check ATSPCore.Typed.success
#check ATSPCore.Typed.fixed_nodes
#print ATSPCore.Typed.Core
#print ATSPCore.Typed.proto
#print ATSPCore.Typed.shift
#print ATSPCore.Typed.Consistent
#print ATSPCore.Typed.conflict
#check ATSPCore.Typed.conflict_spec
#check ATSPCore.Typed.core_of_consistent
#check ATSPCore.Typed.consistent_of_core
#print ATSPCore.Typed.smallSearch
#print ATSPCore.Typed.recognizeCore
#check ATSPCore.Typed.core_success
#check ATSPCore.Typed.core_failure
#print ATSPCore.Typed.recognitionCalls
#check ATSPCore.Typed.recognition_calls
#check ATSPCore.Typed.eight_types
#print ATSPCore.Typed.portNet
#check ATSPCore.Typed.coreNet_factors
#print ATSPCore.Typed.recoverFixed
#check ATSPCore.Typed.recoverFixed_spec
#print ATSPCore.Typed.recoverCore
#check ATSPCore.Typed.recoverCore_spec
#check ATSPCore.Typed.core_composition
#check ATSPCore.Typed.eight_type_rates
#print ATSPCore.special
#print ATSPCore.specialSum
#check ATSPCore.special_bound
#check ATSPCore.special_zero90
#check ATSPCore.special_two90
#check ATSPCore.special_eight90
#check ATSPCore.special_rectangular
#check ATSPCore.special_rectangular_half
#print ATSPCore.Profiles
#check ATSPCore.profiles_card
#print ATSPCore.restrictedOverhead
#check ATSPCore.restrictedOverhead_le
#check ATSPCore.restricted_absorb
#check ATSPCore.restricted_rate
#check ATSPCore.restricted_zero90_slack
#check ATSPCore.restricted_two90_slack
#check ATSPCore.restricted_eight90_slack
#check ATSPCore.Typed.clear_empty
#check ATSPCore.Typed.clear_mono
#check ATSPCore.witnessOf_spec
#check ATSPCore.witnessOf_card
#check ATSPCore.clean_empty
#check ATSPCore.obstruction_obstructions
#check ATSPCore.obstruction_card
#print ATSPCore.Circuit.Serves
#check ATSPCore.Circuit.traversal_bill_of
#check ATSPCore.Circuit.emitted_card
#check ATSPCore.Circuit.fits_univ_min
#print ATSPCore.Circuit.AnswerOf
#check ATSPCore.Circuit.search_answer_of
#check ATSPCore.Cells.cell_search_run
#check ATSPCore.Circuit.typed_size
#check ATSPCore.Circuit.typed_run
#check ATSPCore.Circuit.typed_serves
#check ATSPCore.Meter.Poly.typed_poly
#check ATSPCore.Circuit.typed_obstructions
#check ATSPCore.Circuit.typed_card
#check ATSPCore.Circuit.typed_recognition
#check ATSPCore.Circuit.typed_agrees
#check ATSPCore.Circuit.cell_typed
#print ATSPCore.Typed.consistent_empty
#check ATSPCore.Typed.consistent_mono
#print ATSPCore.Circuit.GuessSlot
#print ATSPCore.Circuit.guessBits
#print ATSPCore.Circuit.guessFields
#print ATSPCore.Circuit.guessLoad
#print ATSPCore.Circuit.GuessEngine
#print ATSPCore.Circuit.GuessBits
#print ATSPCore.Circuit.firstPrice
#print ATSPCore.Circuit.secondPrice
#print ATSPCore.Circuit.protoAt
#print ATSPCore.Circuit.shiftAt
#print ATSPCore.Circuit.agreesAt
#check ATSPCore.Circuit.protoAt_eq
#check ATSPCore.Circuit.proto_eq
#check ATSPCore.Circuit.shiftAt_eq
#check ATSPCore.Circuit.agreesAt_iff
#print ATSPCore.Circuit.selCost
#print ATSPCore.Circuit.subCost
#print ATSPCore.Circuit.muxCost
#print ATSPCore.Circuit.repCost
#print ATSPCore.Circuit.repAtCost
#print ATSPCore.Circuit.protoCost
#print ATSPCore.Circuit.protoAtCost
#print ATSPCore.Circuit.shiftCost
#print ATSPCore.Circuit.agreeCost
#print ATSPCore.Circuit.guessCost
#check ATSPCore.Circuit.proto_fits
#check ATSPCore.Circuit.shift_fits
#check ATSPCore.Circuit.agree_fits
#check ATSPCore.Circuit.proto_first
#check ATSPCore.Circuit.proto_second
#check ATSPCore.Circuit.guess_size
#check ATSPCore.Circuit.guess_run
#check ATSPCore.Circuit.guess_serves
#check ATSPCore.Meter.Poly.guess
#check ATSPCore.Meter.Poly.guess_poly
#check ATSPCore.Circuit.guess_obstructions
#check ATSPCore.Circuit.guess_card
#check ATSPCore.Circuit.guess_recognition
#check ATSPCore.Circuit.guess_agrees
#check ATSPCore.Circuit.cell_guess
#print ATSPCore.Cells.GuessAux
#print ATSPCore.Cells.GCell
#print ATSPCore.Cells.levelTime
#print ATSPCore.Cells.searchTime
#print ATSPCore.Cells.typesTime
#print ATSPCore.Cells.guessTime
#print ATSPCore.Cells.guessSearchCode
#print ATSPCore.Cells.typesCode
#print ATSPCore.Cells.guessCmdCode
#print ATSPCore.Cells.guessCells
#print ATSPCore.Cells.Matches
#print ATSPCore.Cells.Rejected
#print ATSPCore.Cells.GuessFound
#print ATSPCore.Cells.Written
#print ATSPCore.Cells.GuessFixed
#check ATSPCore.Cells.Level.rest_subset
#check ATSPCore.Cells.Level.wrap_sim
#print axioms ATSPCore.Cells.Level.rest_subset
#print axioms ATSPCore.Cells.Level.wrap_sim
#check ATSPCore.Cells.Written.mono
#check ATSPCore.Cells.written_not_data
#check ATSPCore.Cells.hit_not
#check ATSPCore.Cells.GuessFixed.not_hit
#check ATSPCore.Cells.GuessFixed.not_written
#check ATSPCore.Cells.Anchored.not_written
#check ATSPCore.Cells.anchor_quiet
#check ATSPCore.Cells.second_quiet
#check ATSPCore.Cells.reps_quiet
#check ATSPCore.Cells.GuessLoaded.congr
#check ATSPCore.Cells.searchInto
#check ATSPCore.Cells.search_written
#check ATSPCore.Cells.guessSearchAt_writes
#check ATSPCore.Cells.typeLevels_writes
#check ATSPCore.Cells.secondRun_writes
#check ATSPCore.Cells.guessSearchCmd_writes
#check ATSPCore.Cells.typeLevels_dataFree
#check ATSPCore.Cells.secondRun_dataFree
#check ATSPCore.Cells.guessSearchCmd_dataFree
#check ATSPCore.Cells.repsLevel_fixed
#check ATSPCore.Cells.secondLevel_anchored
#check ATSPCore.Cells.repsLevel_body
#check ATSPCore.Cells.secondLevel_body
#check ATSPCore.Cells.anchorLevel_body
#check ATSPCore.Cells.repsLevel_apart
#check ATSPCore.Cells.secondLevel_apart
#check ATSPCore.Cells.anchorLevel_apart
#check ATSPCore.Cells.answer_not_cells
#check ATSPCore.Cells.GuessFound.congr
#check ATSPCore.Cells.answer_of_found
#check ATSPCore.Cells.answer_of_clear
#check ATSPCore.Cells.bits_true
#check ATSPCore.Cells.bits_of_true
#check ATSPCore.Cells.decide_of_eq
#check ATSPCore.Cells.withRep_self
#check ATSPCore.Cells.withSecond_self
#check ATSPCore.Cells.withRep_ne
#check ATSPCore.Cells.reps_withRep
#check ATSPCore.Cells.guessBits_anchor_withRep
#check ATSPCore.Cells.guessBits_second_withRep
#check ATSPCore.Cells.guessBits_anchor_withSecond
#check ATSPCore.Cells.guessBits_withRep_ne
#check ATSPCore.Cells.decide_repBits
#check ATSPCore.Cells.decide_anchorBits
#check ATSPCore.Cells.decide_secondBits
#check ATSPCore.Cells.anchor_of_bits
#check ATSPCore.Cells.second_of_bits
#check ATSPCore.Cells.reps_of_bits
#check ATSPCore.Cells.Matches.ext
#check ATSPCore.Cells.Matches.put
#check ATSPCore.Cells.Matches.second
#check ATSPCore.Cells.Matches.anchored
#check ATSPCore.Cells.guessSearchAt_sim
#check ATSPCore.Cells.typeLevels_sim
#check ATSPCore.Cells.secondRun_sim
#check ATSPCore.Cells.guessSearchCmd_sim
#check ATSPCore.Cells.guessSearchCmd_run
#check ATSPCore.Cells.guessSearchCmd_decides
#check ATSPCore.Cells.reps_count
#check ATSPCore.Cells.guessSearchAt_size
#check ATSPCore.Cells.typeLevels_size
#check ATSPCore.Cells.secondRun_size
#check ATSPCore.Cells.guessSearchCmd_size
#check ATSPCore.Cells.anchor_allowed
#check ATSPCore.Cells.second_allowed
#check ATSPCore.Cells.reps_allowed
#check ATSPCore.Cells.Allowed.mono
#check ATSPCore.Cells.guessSearchAt_uses
#check ATSPCore.Cells.typeLevels_uses
#check ATSPCore.Cells.secondRun_uses
#check ATSPCore.Cells.guessSearchCmd_uses
#check ATSPCore.Cells.mem_gRoom
#check ATSPCore.Cells.card_auxIndex
#check ATSPCore.Cells.card_gRoom
#check ATSPCore.Cells.guessSearchCmd_room
#check ATSPCore.Cells.cell_guessSearch
#check ATSPCore.Cells.nest_mono
#check ATSPCore.Cells.nest_le
#check ATSPCore.Cells.levelTime_nest
#check ATSPCore.Cells.typesTime_nest
#check ATSPCore.Cells.guessTime_le
#check ATSPCore.Cells.count_le
#check ATSPCore.Cells.guessTime_closed
#check ATSPCore.Cells.searchTime_le'
#check ATSPCore.Cells.guessTime_nodes

#check ATSPCore.Typed.clearS_map
#check ATSPCore.Typed.clearS_congr
#check ATSPCore.Typed.candMap_pos
#check ATSPCore.Typed.mem_candSet
#check ATSPCore.Typed.sameOf_cand
#check ATSPCore.Typed.clearS_sameOf
#check ATSPCore.Typed.card_candSet
#check ATSPCore.Typed.core_of_cand
#check ATSPCore.Typed.exists_candSet
#check ATSPCore.Typed.extend_eq
#check ATSPCore.Typed.cand_of_clear
#check ATSPCore.Typed.cand_iff
#check ATSPCore.Typed.smallSearch_none_iff
#check ATSPCore.Typed.smallSearch_none_iff_cand
#check ATSPCore.Circuit.noRectS_iff
#check ATSPCore.Circuit.noTriS_iff
#check ATSPCore.Circuit.members_candSetWire
#check ATSPCore.Circuit.cand_size
#check ATSPCore.Circuit.cand_compiled_set
#check ATSPCore.Circuit.cand_compiled_distinct
#check ATSPCore.Circuit.cand_compiled_clear
#check ATSPCore.Circuit.cand_compiled_clear'
#check ATSPCore.Circuit.cand_run_set
#check ATSPCore.Meter.Poly.same
#check ATSPCore.Meter.Poly.cand
#check ATSPCore.Meter.Poly.cand_poly
#check ATSPCore.Cells.smallWritten_plain
#check ATSPCore.Cells.smallWritten_indexed
#check ATSPCore.Cells.SmallWritten.mono
#check ATSPCore.Cells.small_written_not_data
#check ATSPCore.Cells.small_hit_not
#check ATSPCore.Cells.small_flags_not_answer
#check ATSPCore.Cells.SmallFixed.not_hit
#check ATSPCore.Cells.SmallFixed.not_written
#check ATSPCore.Cells.SmallKeep.not_hit
#check ATSPCore.Cells.SmallKeep.not_written
#check ATSPCore.Cells.smallPosLevel_quiet
#check ATSPCore.Cells.smallTyLevel_quiet
#check ATSPCore.Cells.SmallFixed.not_posLevel
#check ATSPCore.Cells.SmallKeep.not_tyLevel
#check ATSPCore.Cells.SmallFixed.not_tyLevel
#check ATSPCore.Cells.SmallLoaded.congr
#check ATSPCore.Cells.smallBody_writes
#check ATSPCore.Cells.smallTyRun_writes
#check ATSPCore.Cells.smallLevels_writes
#check ATSPCore.Cells.smallLevels_dataFree
#check ATSPCore.Cells.smallTyRun_dataFree
#check ATSPCore.Cells.smallTyLevel_body
#check ATSPCore.Cells.smallTyRun_body
#check ATSPCore.Cells.smallTyLevel_apart
#check ATSPCore.Cells.smallPosLevel_apart
#check ATSPCore.Cells.SmallFound.congr
#check ATSPCore.Cells.withPos_self
#check ATSPCore.Cells.withPos_ne
#check ATSPCore.Cells.withTy_ne
#check ATSPCore.Cells.withTy_self
#check ATSPCore.Cells.small_decide_comm
#check ATSPCore.Cells.CandMatch.ext
#check ATSPCore.Cells.CandMatch.mono
#check ATSPCore.Cells.CandMatch.transfer
#check ATSPCore.Cells.CandMarked.transfer
#check ATSPCore.Cells.CandMarked.any
#check ATSPCore.Cells.CandMarked.cand
#check ATSPCore.Cells.CandMatch.pos_eq
#check ATSPCore.Cells.CandMatch.putTy
#check ATSPCore.Cells.smallWiring
#check ATSPCore.Cells.smallOutCell_inj
#check ATSPCore.Cells.smallBody_sim
#check ATSPCore.Cells.smallLevels_sim
#check ATSPCore.Cells.smallSearchCmd_sim
#check ATSPCore.Cells.smallSearchCmd_run
#check ATSPCore.Cells.smallSearchCmd_decides
#check ATSPCore.Cells.each_blocks
#check ATSPCore.Cells.run_andLits
#check ATSPCore.Build.cell_emit
#check ATSPCore.Build.loaded_unique
#check ATSPCore.Build.emitter_cells
#check ATSPCore.Build.emitter_code
#check ATSPCore.Build.atom_count
#print axioms ATSPCore.Cells.each_blocks
#print axioms ATSPCore.Cells.run_andLits
#print axioms ATSPCore.Build.cell_emit
#print axioms ATSPCore.Build.loaded_unique
#print axioms ATSPCore.Build.emitter_cells
#print axioms ATSPCore.Build.emitter_code
#check ATSPCore.Build.emitTime_le
#check ATSPCore.Build.constructed_of_size
#check ATSPCore.Build.constructed_unique
#check ATSPCore.Build.constructed_cand
#check ATSPCore.Build.card_candPin
#check ATSPCore.Build.constructed_typed
#check ATSPCore.Build.constructed_oracle
#check ATSPCore.Build.constructed_detect
#check ATSPCore.Build.constructed_wiring
#check ATSPCore.Build.constructed_match
#check ATSPCore.Build.constructed_guard
#print axioms ATSPCore.Build.emitTime_le
#print axioms ATSPCore.Build.constructed_of_size
#print axioms ATSPCore.Build.constructed_unique
#print axioms ATSPCore.Build.constructed_cand
#print axioms ATSPCore.Build.constructed_typed
#print axioms ATSPCore.Build.constructed_oracle
#print axioms ATSPCore.Build.constructed_detect
#print axioms ATSPCore.Build.constructed_wiring
#print axioms ATSPCore.Build.constructed_match
#print axioms ATSPCore.Build.constructed_guard
#check ATSPCore.Circuit.GuessSlot.card
#check ATSPCore.Build.Constructed.fifth
#check ATSPCore.Build.plus_size
#check ATSPCore.Build.least_size
#check ATSPCore.Build.constructed_plus
#check ATSPCore.Build.constructed_least
#check ATSPCore.Build.constructed_arithmetic
#check ATSPCore.Build.card_port
#check ATSPCore.Build.card_out
#check ATSPCore.Build.constructed_step
#check ATSPCore.Build.constructed_guess
#check ATSPCore.Build.card_guessPin
#print axioms ATSPCore.Circuit.GuessSlot.card
#print axioms ATSPCore.Build.Constructed.fifth
#print axioms ATSPCore.Build.plus_size
#print axioms ATSPCore.Build.least_size
#print axioms ATSPCore.Build.constructed_plus
#print axioms ATSPCore.Build.constructed_least
#print axioms ATSPCore.Build.constructed_arithmetic
#print axioms ATSPCore.Build.card_port
#print axioms ATSPCore.Build.card_out
#print axioms ATSPCore.Build.constructed_step
#print axioms ATSPCore.Build.constructed_guess
#print axioms ATSPCore.Build.card_guessPin
#check ATSPCore.Cells.Cmd.top
#check ATSPCore.Cells.Cmd.Flat
#check ATSPCore.Build.nodes
#check ATSPCore.Build.rebuild
#check ATSPCore.Build.treeImage
#check ATSPCore.Build.treeBlueprint
#check ATSPCore.Build.treeEmitter
#check ATSPCore.Build.treeTime
#check ATSPCore.Build.TreeConstructed
#check ATSPCore.Build.LaidOut
#check ATSPCore.Build.searchCode
#check ATSPCore.Build.evalCode
#check ATSPCore.Build.evalTop
#check ATSPCore.Build.evalWidth
#check ATSPCore.Build.recoverWidth
#check ATSPCore.Cells.Cmd.top_each
#check ATSPCore.Cells.Cmd.top_each_gate
#check ATSPCore.Cells.Cmd.top_tape
#check ATSPCore.Cells.Cmd.top_net
#check ATSPCore.Cells.Cmd.top_rename
#check ATSPCore.Cells.Cmd.top_andLits
#check ATSPCore.Cells.Cmd.top_orInto
#check ATSPCore.Cells.Cmd.top_each_flat
#check ATSPCore.Cells.Cmd.Flat.top
#check ATSPCore.Cells.Cmd.Flat.put
#check ATSPCore.Cells.Cmd.Flat.copy
#check ATSPCore.Cells.Cmd.Flat.each
#check ATSPCore.Cells.Cmd.Flat.orInto
#check ATSPCore.Cells.Cmd.Flat.andLits
#check ATSPCore.Cells.Cmd.Flat.tape
#check ATSPCore.Cells.Cmd.Flat.net
#check ATSPCore.Cells.Cmd.Flat.rename
#check ATSPCore.Cells.Level.run_top
#check ATSPCore.Build.Node.cellAt_nop
#check ATSPCore.Build.Node.cellAt_seqN
#check ATSPCore.Build.Node.cellAt_gate_first
#check ATSPCore.Build.Node.cellAt_gate_second
#check ATSPCore.Build.Node.cellAt_gate_third
#check ATSPCore.Build.Node.cellAt_testN_first
#check ATSPCore.Build.Node.cellAt_testN_other
#check ATSPCore.Build.Node.cellAt_loopN_first
#check ATSPCore.Build.Node.cellAt_loopN_other
#check ATSPCore.Build.nodes_length
#check ATSPCore.Build.nodes_top
#check ATSPCore.Build.nodes_cells
#check ATSPCore.Build.rebuild_nodes
#check ATSPCore.Build.nodes_inj
#check ATSPCore.Build.nodeBits_code
#check ATSPCore.Build.line_set
#check ATSPCore.Build.line_eq
#check ATSPCore.Build.nodeBits_inj
#check ATSPCore.Build.treeImage_slot
#check ATSPCore.Build.treeBlueprint_slot
#check ATSPCore.Build.treeImage_free
#check ATSPCore.Build.treeBlueprint_free
#check ATSPCore.Build.image_unique
#check ATSPCore.Build.cellNumber_some
#check ATSPCore.Build.cellNumber_none
#check ATSPCore.Build.idxValue_bits
#check ATSPCore.Build.idxValue_congr
#check ATSPCore.Build.idxLine_run
#check ATSPCore.Build.treeAtomValue_congr
#check ATSPCore.Build.treeAtom_run
#check ATSPCore.Build.treeAtom_block
#check ATSPCore.Build.size_treeAtomCmd
#check ATSPCore.Build.uses_treeAtomCmd
#check ATSPCore.Build.treeAtomValue_node
#check ATSPCore.Build.treeAtomValue_free
#check ATSPCore.Build.treeEmitCmd_run
#check ATSPCore.Build.cell_tree
#check ATSPCore.Build.treeEmitter_cells
#check ATSPCore.Build.tree_count
#check ATSPCore.Build.treeEmitter_code
#check ATSPCore.Build.treeTime_le
#check ATSPCore.Build.lineCell_mem
#check ATSPCore.Build.lineCell_surj
#check ATSPCore.Build.lineCell_injective
#check ATSPCore.Build.cellIndex_pos
#check ATSPCore.Build.cellIndex_lt
#check ATSPCore.Build.cellIndex_injective
#check ATSPCore.Build.tree_constructed_of_size
#check ATSPCore.Build.tree_constructed_unique
#check ATSPCore.Build.TreeConstructed.fifth
#check ATSPCore.Cells.Cmd.Flat.clearRow
#check ATSPCore.Cells.Cmd.Flat.shift
#check ATSPCore.Cells.Cmd.Flat.shiftDown
#check ATSPCore.Cells.Cmd.Flat.binaryCmd
#check ATSPCore.Cells.Cmd.top_pickCmd
#check ATSPCore.Cells.Cmd.Flat.orPairs
#check ATSPCore.Cells.Cmd.Flat.unitCmd
#check ATSPCore.Cells.Cmd.Flat.copyScalar
#check ATSPCore.Cells.Cmd.Flat.clearScalar
#check ATSPCore.Cells.Cmd.Flat.tickStep
#check ATSPCore.Cells.Cmd.Flat.tickCmd
#check ATSPCore.Cells.Cmd.Flat.bump
#check ATSPCore.Cells.Cmd.Flat.bumpDown
#check ATSPCore.Cells.Cmd.Flat.countCmd
#check ATSPCore.Cells.Cmd.Flat.halfCmd
#check ATSPCore.Build.top_le_pow
#check ATSPCore.Build.guess_top_bound
#check ATSPCore.Build.eval_top_le
#check ATSPCore.Build.search_size
#check ATSPCore.Build.eval_size
#check ATSPCore.Build.fireAt_top
#check ATSPCore.Build.reportAt_top
#check ATSPCore.Build.goAt_top
#check ATSPCore.Build.pickAt_top
#check ATSPCore.Build.stepAt_top
#check ATSPCore.Build.scanAt_top
#check ATSPCore.Build.nodeAt_top
#check ATSPCore.Build.levelAt_top
#check ATSPCore.Build.search_top
#check ATSPCore.Build.searchAt_top
#check ATSPCore.Build.selectCmd_top
#check ATSPCore.Build.detectCmd_top
#check ATSPCore.Build.wireCmd_top
#check ATSPCore.Build.front_top
#check ATSPCore.Build.fetch_top
#check ATSPCore.Build.min_top
#check ATSPCore.Build.leaf_top
#check ATSPCore.Build.first_top
#check ATSPCore.Build.left_top
#check ATSPCore.Build.right_top
#check ATSPCore.Build.midStep_top
#check ATSPCore.Build.midLoop_top
#check ATSPCore.Build.subsetStep_top
#check ATSPCore.Build.node_top
#check ATSPCore.Build.eval_top
#check ATSPCore.Build.table_top
#check ATSPCore.Build.close_top
#check ATSPCore.Build.args_top
#check ATSPCore.Build.fallUnit_top
#check ATSPCore.Build.guess_top
#check ATSPCore.Build.fall_top
#check ATSPCore.Build.tally_top
#check ATSPCore.Build.flag_top
#check ATSPCore.Build.fallFirst_top
#check ATSPCore.Build.continue_top
#check ATSPCore.Build.recover_top
#check ATSPCore.Build.guessSearchAt_top
#check ATSPCore.Build.typeLevels_top
#check ATSPCore.Build.secondRun_top
#check ATSPCore.Build.guessSearchCmd_top
#check ATSPCore.Build.smallBody_top
#check ATSPCore.Build.smallLevels_top
#check ATSPCore.Build.smallSearchCmd_top
#check ATSPCore.Build.laidOut_search
#check ATSPCore.Build.laidOut_front
#check ATSPCore.Build.laidOut_eval
#check ATSPCore.Build.laidOut_fall
#check ATSPCore.Build.laidOut_recover
#check ATSPCore.Build.laidOut_guessSearch
#check ATSPCore.Build.laidOut_smallSearch
#check ATSPCore.Build.LaidOut.time
#check ATSPCore.Cells.sourceCells
#check ATSPCore.Cells.sourceValue
#check ATSPCore.Cells.listTime
#check ATSPCore.Cells.sourceTime
#check ATSPCore.Cells.listBlock
#check ATSPCore.Cells.sourceBlock
#check ATSPCore.Cells.listTime_le
#check ATSPCore.Cells.sourceTime_le
#check ATSPCore.Cells.listBlock_run
#check ATSPCore.Cells.sourceBlock_run
#check ATSPCore.Cells.writeFrom
#check ATSPCore.Cells.writeFrom_run
#check ATSPCore.Cells.uses_listBlock
#check ATSPCore.Cells.uses_sourceBlock
#check ATSPCore.Cells.writeFrom_uses
#check ATSPCore.Cells.size_listBlock
#check ATSPCore.Cells.size_sourceBlock
#check ATSPCore.Cells.writeFrom_size
#check ATSPCore.Build.pinCell
#check ATSPCore.Build.pinCell_time
#check ATSPCore.Build.pinCell_cells
#check ATSPCore.Build.pinCell_bits
#check ATSPCore.Build.putPin
#check ATSPCore.Build.count_pinCells
#check ATSPCore.Build.putPin_run
#check ATSPCore.Build.slotCell
#check ATSPCore.Build.slotCell_time
#check ATSPCore.Build.slotCell_cells
#check ATSPCore.Build.slotCell_bits
#check ATSPCore.Build.putSlot
#check ATSPCore.Build.count_slotCells
#check ATSPCore.Build.putSlot_run
#check ATSPCore.Build.netCell
#check ATSPCore.Build.netCell_time
#check ATSPCore.Build.netCell_cells
#check ATSPCore.Build.netCell_bits
#check ATSPCore.Build.count_bp
#check ATSPCore.Build.emitCmd_size
#check ATSPCore.Build.writeNet
#check ATSPCore.Build.writeNet_uses
#check ATSPCore.Build.writeNet_size
#check ATSPCore.Build.writeNet_run
#check ATSPCore.Build.numbersCmd
#check ATSPCore.Build.count_numbers
#check ATSPCore.Build.numbersCmd_run
#check ATSPCore.Build.assembleCmd
#check ATSPCore.Build.buildTime
#check ATSPCore.Build.assembleCmd_run
#check ATSPCore.Build.assembler
#check ATSPCore.Build.cell_assemble
#check ATSPCore.Build.assembler_cells
#check ATSPCore.Build.assembler_size
#check ATSPCore.Build.linear_le_pow5
#check ATSPCore.Build.buildTime_le
#check ATSPCore.Build.Assembled
#check ATSPCore.Build.assembled_of_size
#check ATSPCore.Build.Assembled.sixth
#check ATSPCore.Build.Assembled.unique
#check ATSPCore.Build.Assembled.cells
#check ATSPCore.Build.assembled_cand
#check ATSPCore.Build.assembled_typed
#check ATSPCore.Build.assembled_oracle
#check ATSPCore.Build.assembled_detect
#check ATSPCore.Build.assembled_wiring
#check ATSPCore.Build.assembled_match
#check ATSPCore.Build.assembled_guard
#check ATSPCore.Build.assembled_plus
#check ATSPCore.Build.assembled_least
#check ATSPCore.Build.assembled_arithmetic
#check ATSPCore.Build.assembled_step
#check ATSPCore.Build.assembled_guess
#check ATSPCore.Build.exists_of_map_inl
#check ATSPCore.Build.nodeCell
#check ATSPCore.Build.freeCell
#check ATSPCore.Build.treeCell
#check ATSPCore.Build.nodeCell_number
#check ATSPCore.Build.nodeCell_none
#check ATSPCore.Build.nodeCell_time
#check ATSPCore.Build.nodeCell_cells
#check ATSPCore.Build.nodeCell_bits
#check ATSPCore.Build.treeCell_slot
#check ATSPCore.Build.treeCell_free
#check ATSPCore.Build.treeCell_time
#check ATSPCore.Build.treeCell_cells
#check ATSPCore.Build.treeCell_bits
#check ATSPCore.Build.count_tbp
#check ATSPCore.Build.writeTree
#check ATSPCore.Build.writeTree_uses
#check ATSPCore.Build.writeTree_size
#check ATSPCore.Build.writeTree_run
#check ATSPCore.Build.lineNumbersCmd
#check ATSPCore.Build.count_lineNumbers
#check ATSPCore.Build.lineNumbersCmd_run
#check ATSPCore.Build.lineNumbersCmd_size
#check ATSPCore.Build.treeAssembleCmd
#check ATSPCore.Build.treeBuildTime
#check ATSPCore.Build.treeBuildTime_le
#check ATSPCore.Build.treeAssembleCmd_run
#check ATSPCore.Build.treeAssembler
#check ATSPCore.Build.cell_treeAssemble
#check ATSPCore.Build.treeAssembler_cells
#check ATSPCore.Build.treeAssembler_size
#check ATSPCore.Build.roomNumber
#check ATSPCore.Build.roomNumber_line
#check ATSPCore.Build.TreeAssembled
#check ATSPCore.Build.treeAssembled_of_size
#check ATSPCore.Build.TreeAssembled.sixth
#check ATSPCore.Build.TreeAssembled.unique
#check ATSPCore.Build.Assembles
#check ATSPCore.Build.LaidOut.assemble
#check ATSPCore.Build.LaidOut.assembles
#check ATSPCore.Build.Assembles.run
#check ATSPCore.Build.inputIs
#check ATSPCore.Build.pinDesc
#check ATSPCore.Build.slotDesc
#check ATSPCore.Build.description
#check ATSPCore.Build.descCell
#check ATSPCore.Build.descCell_time
#check ATSPCore.Build.descCell_cells
#check ATSPCore.Build.descCell_bits
#check ATSPCore.Build.slotDescCell
#check ATSPCore.Build.slotDescCell_time
#check ATSPCore.Build.slotDescCell_cells
#check ATSPCore.Build.slotDescCell_bits
#check ATSPCore.Build.descSource
#check ATSPCore.Build.descSource_time
#check ATSPCore.Build.descSource_cells
#check ATSPCore.Build.descSource_bits
#check ATSPCore.Build.writeDesc
#check ATSPCore.Build.writeDesc_uses
#check ATSPCore.Build.writeDesc_size
#check ATSPCore.Build.writeDesc_run
#check ATSPCore.Build.descAssembler
#check ATSPCore.Build.descTime
#check ATSPCore.Build.cell_descAssemble
#check ATSPCore.Build.descAssembler_cells
#check ATSPCore.Build.Described
#check ATSPCore.Build.described_of_size
#check ATSPCore.Build.cube_le_pow5
#check ATSPCore.Build.descTime_le
#check ATSPCore.Build.Described.sixth
#check ATSPCore.Build.Described.unique
#check ATSPCore.Build.assembled_search
#check ATSPCore.Build.assembled_front
#check ATSPCore.Build.assembled_eval
#check ATSPCore.Build.assembled_fall
#check ATSPCore.Build.assembled_recover
#check ATSPCore.Build.assembled_guessSearch
#check ATSPCore.Build.assembled_smallSearch
#print axioms ATSPCore.Cells.Cmd.top_each
#print axioms ATSPCore.Cells.Cmd.top_each_gate
#print axioms ATSPCore.Cells.Cmd.top_tape
#print axioms ATSPCore.Cells.Cmd.top_net
#print axioms ATSPCore.Cells.Cmd.top_rename
#print axioms ATSPCore.Cells.Cmd.top_andLits
#print axioms ATSPCore.Cells.Cmd.top_orInto
#print axioms ATSPCore.Cells.Cmd.top_each_flat
#print axioms ATSPCore.Cells.Cmd.Flat.top
#print axioms ATSPCore.Cells.Cmd.Flat.put
#print axioms ATSPCore.Cells.Cmd.Flat.copy
#print axioms ATSPCore.Cells.Cmd.Flat.each
#print axioms ATSPCore.Cells.Cmd.Flat.orInto
#print axioms ATSPCore.Cells.Cmd.Flat.andLits
#print axioms ATSPCore.Cells.Cmd.Flat.tape
#print axioms ATSPCore.Cells.Cmd.Flat.net
#print axioms ATSPCore.Cells.Cmd.Flat.rename
#print axioms ATSPCore.Cells.Level.run_top
#print axioms ATSPCore.Build.Node.cellAt_nop
#print axioms ATSPCore.Build.Node.cellAt_seqN
#print axioms ATSPCore.Build.Node.cellAt_gate_first
#print axioms ATSPCore.Build.Node.cellAt_gate_second
#print axioms ATSPCore.Build.Node.cellAt_gate_third
#print axioms ATSPCore.Build.Node.cellAt_testN_first
#print axioms ATSPCore.Build.Node.cellAt_testN_other
#print axioms ATSPCore.Build.Node.cellAt_loopN_first
#print axioms ATSPCore.Build.Node.cellAt_loopN_other
#print axioms ATSPCore.Build.nodes_length
#print axioms ATSPCore.Build.nodes_top
#print axioms ATSPCore.Build.nodes_cells
#print axioms ATSPCore.Build.rebuild_nodes
#print axioms ATSPCore.Build.nodes_inj
#print axioms ATSPCore.Build.nodeBits_code
#print axioms ATSPCore.Build.line_set
#print axioms ATSPCore.Build.line_eq
#print axioms ATSPCore.Build.nodeBits_inj
#print axioms ATSPCore.Build.treeImage_slot
#print axioms ATSPCore.Build.treeBlueprint_slot
#print axioms ATSPCore.Build.treeImage_free
#print axioms ATSPCore.Build.treeBlueprint_free
#print axioms ATSPCore.Build.image_unique
#print axioms ATSPCore.Build.cellNumber_some
#print axioms ATSPCore.Build.cellNumber_none
#print axioms ATSPCore.Build.idxValue_bits
#print axioms ATSPCore.Build.idxValue_congr
#print axioms ATSPCore.Build.idxLine_run
#print axioms ATSPCore.Build.treeAtomValue_congr
#print axioms ATSPCore.Build.treeAtom_run
#print axioms ATSPCore.Build.treeAtom_block
#print axioms ATSPCore.Build.size_treeAtomCmd
#print axioms ATSPCore.Build.uses_treeAtomCmd
#print axioms ATSPCore.Build.treeAtomValue_node
#print axioms ATSPCore.Build.treeAtomValue_free
#print axioms ATSPCore.Build.treeEmitCmd_run
#print axioms ATSPCore.Build.cell_tree
#print axioms ATSPCore.Build.treeEmitter_cells
#print axioms ATSPCore.Build.tree_count
#print axioms ATSPCore.Build.treeEmitter_code
#print axioms ATSPCore.Build.treeTime_le
#print axioms ATSPCore.Build.lineCell_mem
#print axioms ATSPCore.Build.lineCell_surj
#print axioms ATSPCore.Build.lineCell_injective
#print axioms ATSPCore.Build.cellIndex_pos
#print axioms ATSPCore.Build.cellIndex_lt
#print axioms ATSPCore.Build.cellIndex_injective
#print axioms ATSPCore.Build.tree_constructed_of_size
#print axioms ATSPCore.Build.tree_constructed_unique
#print axioms ATSPCore.Build.TreeConstructed.fifth
#print axioms ATSPCore.Cells.Cmd.Flat.clearRow
#print axioms ATSPCore.Cells.Cmd.Flat.shift
#print axioms ATSPCore.Cells.Cmd.Flat.shiftDown
#print axioms ATSPCore.Cells.Cmd.Flat.binaryCmd
#print axioms ATSPCore.Cells.Cmd.top_pickCmd
#print axioms ATSPCore.Cells.Cmd.Flat.orPairs
#print axioms ATSPCore.Cells.Cmd.Flat.unitCmd
#print axioms ATSPCore.Cells.Cmd.Flat.copyScalar
#print axioms ATSPCore.Cells.Cmd.Flat.clearScalar
#print axioms ATSPCore.Cells.Cmd.Flat.tickStep
#print axioms ATSPCore.Cells.Cmd.Flat.tickCmd
#print axioms ATSPCore.Cells.Cmd.Flat.bump
#print axioms ATSPCore.Cells.Cmd.Flat.bumpDown
#print axioms ATSPCore.Cells.Cmd.Flat.countCmd
#print axioms ATSPCore.Cells.Cmd.Flat.halfCmd
#print axioms ATSPCore.Build.top_le_pow
#print axioms ATSPCore.Build.guess_top_bound
#print axioms ATSPCore.Build.eval_top_le
#print axioms ATSPCore.Build.search_size
#print axioms ATSPCore.Build.eval_size
#print axioms ATSPCore.Build.fireAt_top
#print axioms ATSPCore.Build.reportAt_top
#print axioms ATSPCore.Build.goAt_top
#print axioms ATSPCore.Build.pickAt_top
#print axioms ATSPCore.Build.stepAt_top
#print axioms ATSPCore.Build.scanAt_top
#print axioms ATSPCore.Build.nodeAt_top
#print axioms ATSPCore.Build.levelAt_top
#print axioms ATSPCore.Build.search_top
#print axioms ATSPCore.Build.searchAt_top
#print axioms ATSPCore.Build.selectCmd_top
#print axioms ATSPCore.Build.detectCmd_top
#print axioms ATSPCore.Build.wireCmd_top
#print axioms ATSPCore.Build.front_top
#print axioms ATSPCore.Build.fetch_top
#print axioms ATSPCore.Build.min_top
#print axioms ATSPCore.Build.leaf_top
#print axioms ATSPCore.Build.first_top
#print axioms ATSPCore.Build.left_top
#print axioms ATSPCore.Build.right_top
#print axioms ATSPCore.Build.midStep_top
#print axioms ATSPCore.Build.midLoop_top
#print axioms ATSPCore.Build.subsetStep_top
#print axioms ATSPCore.Build.node_top
#print axioms ATSPCore.Build.eval_top
#print axioms ATSPCore.Build.table_top
#print axioms ATSPCore.Build.close_top
#print axioms ATSPCore.Build.args_top
#print axioms ATSPCore.Build.fallUnit_top
#print axioms ATSPCore.Build.guess_top
#print axioms ATSPCore.Build.fall_top
#print axioms ATSPCore.Build.tally_top
#print axioms ATSPCore.Build.flag_top
#print axioms ATSPCore.Build.fallFirst_top
#print axioms ATSPCore.Build.continue_top
#print axioms ATSPCore.Build.recover_top
#print axioms ATSPCore.Build.guessSearchAt_top
#print axioms ATSPCore.Build.typeLevels_top
#print axioms ATSPCore.Build.secondRun_top
#print axioms ATSPCore.Build.guessSearchCmd_top
#print axioms ATSPCore.Build.smallBody_top
#print axioms ATSPCore.Build.smallLevels_top
#print axioms ATSPCore.Build.smallSearchCmd_top
#print axioms ATSPCore.Build.laidOut_search
#print axioms ATSPCore.Build.laidOut_front
#print axioms ATSPCore.Build.laidOut_eval
#print axioms ATSPCore.Build.laidOut_fall
#print axioms ATSPCore.Build.laidOut_recover
#print axioms ATSPCore.Build.laidOut_guessSearch
#print axioms ATSPCore.Build.laidOut_smallSearch
#print axioms ATSPCore.Build.LaidOut.time
#print axioms ATSPCore.Cells.listTime_le
#print axioms ATSPCore.Cells.sourceTime_le
#print axioms ATSPCore.Cells.listBlock_run
#print axioms ATSPCore.Cells.sourceBlock_run
#print axioms ATSPCore.Cells.writeFrom_run
#print axioms ATSPCore.Cells.uses_listBlock
#print axioms ATSPCore.Cells.uses_sourceBlock
#print axioms ATSPCore.Cells.writeFrom_uses
#print axioms ATSPCore.Cells.size_listBlock
#print axioms ATSPCore.Cells.size_sourceBlock
#print axioms ATSPCore.Cells.writeFrom_size
#print axioms ATSPCore.Build.pinCell_time
#print axioms ATSPCore.Build.pinCell_cells
#print axioms ATSPCore.Build.pinCell_bits
#print axioms ATSPCore.Build.count_pinCells
#print axioms ATSPCore.Build.putPin_run
#print axioms ATSPCore.Build.slotCell_time
#print axioms ATSPCore.Build.slotCell_cells
#print axioms ATSPCore.Build.slotCell_bits
#print axioms ATSPCore.Build.count_slotCells
#print axioms ATSPCore.Build.putSlot_run
#print axioms ATSPCore.Build.netCell_time
#print axioms ATSPCore.Build.netCell_cells
#print axioms ATSPCore.Build.netCell_bits
#print axioms ATSPCore.Build.count_bp
#print axioms ATSPCore.Build.emitCmd_size
#print axioms ATSPCore.Build.writeNet_uses
#print axioms ATSPCore.Build.writeNet_size
#print axioms ATSPCore.Build.writeNet_run
#print axioms ATSPCore.Build.count_numbers
#print axioms ATSPCore.Build.numbersCmd_run
#print axioms ATSPCore.Build.assembleCmd_run
#print axioms ATSPCore.Build.cell_assemble
#print axioms ATSPCore.Build.assembler_cells
#print axioms ATSPCore.Build.assembler_size
#print axioms ATSPCore.Build.linear_le_pow5
#print axioms ATSPCore.Build.buildTime_le
#print axioms ATSPCore.Build.assembled_of_size
#print axioms ATSPCore.Build.Assembled.sixth
#print axioms ATSPCore.Build.Assembled.unique
#print axioms ATSPCore.Build.Assembled.cells
#print axioms ATSPCore.Build.assembled_cand
#print axioms ATSPCore.Build.assembled_typed
#print axioms ATSPCore.Build.assembled_oracle
#print axioms ATSPCore.Build.assembled_detect
#print axioms ATSPCore.Build.assembled_wiring
#print axioms ATSPCore.Build.assembled_match
#print axioms ATSPCore.Build.assembled_guard
#print axioms ATSPCore.Build.assembled_plus
#print axioms ATSPCore.Build.assembled_least
#print axioms ATSPCore.Build.assembled_arithmetic
#print axioms ATSPCore.Build.assembled_step
#print axioms ATSPCore.Build.assembled_guess
#print axioms ATSPCore.Build.exists_of_map_inl
#print axioms ATSPCore.Build.nodeCell_number
#print axioms ATSPCore.Build.nodeCell_none
#print axioms ATSPCore.Build.nodeCell_time
#print axioms ATSPCore.Build.nodeCell_cells
#print axioms ATSPCore.Build.nodeCell_bits
#print axioms ATSPCore.Build.treeCell_slot
#print axioms ATSPCore.Build.treeCell_free
#print axioms ATSPCore.Build.treeCell_time
#print axioms ATSPCore.Build.treeCell_cells
#print axioms ATSPCore.Build.treeCell_bits
#print axioms ATSPCore.Build.count_tbp
#print axioms ATSPCore.Build.writeTree_uses
#print axioms ATSPCore.Build.writeTree_size
#print axioms ATSPCore.Build.writeTree_run
#print axioms ATSPCore.Build.count_lineNumbers
#print axioms ATSPCore.Build.lineNumbersCmd_run
#print axioms ATSPCore.Build.lineNumbersCmd_size
#print axioms ATSPCore.Build.treeBuildTime_le
#print axioms ATSPCore.Build.treeAssembleCmd_run
#print axioms ATSPCore.Build.cell_treeAssemble
#print axioms ATSPCore.Build.treeAssembler_cells
#print axioms ATSPCore.Build.treeAssembler_size
#print axioms ATSPCore.Build.roomNumber_line
#print axioms ATSPCore.Build.treeAssembled_of_size
#print axioms ATSPCore.Build.TreeAssembled.sixth
#print axioms ATSPCore.Build.TreeAssembled.unique
#print axioms ATSPCore.Build.LaidOut.assemble
#print axioms ATSPCore.Build.LaidOut.assembles
#print axioms ATSPCore.Build.Assembles.run
#print axioms ATSPCore.Build.descCell_time
#print axioms ATSPCore.Build.descCell_cells
#print axioms ATSPCore.Build.descCell_bits
#print axioms ATSPCore.Build.slotDescCell_time
#print axioms ATSPCore.Build.slotDescCell_cells
#print axioms ATSPCore.Build.slotDescCell_bits
#print axioms ATSPCore.Build.descSource_time
#print axioms ATSPCore.Build.descSource_cells
#print axioms ATSPCore.Build.descSource_bits
#print axioms ATSPCore.Build.writeDesc_uses
#print axioms ATSPCore.Build.writeDesc_size
#print axioms ATSPCore.Build.writeDesc_run
#print axioms ATSPCore.Build.cell_descAssemble
#print axioms ATSPCore.Build.descAssembler_cells
#print axioms ATSPCore.Build.described_of_size
#print axioms ATSPCore.Build.cube_le_pow5
#print axioms ATSPCore.Build.descTime_le
#print axioms ATSPCore.Build.Described.sixth
#print axioms ATSPCore.Build.Described.unique
#print axioms ATSPCore.Build.assembled_search
#print axioms ATSPCore.Build.assembled_front
#print axioms ATSPCore.Build.assembled_eval
#print axioms ATSPCore.Build.assembled_fall
#print axioms ATSPCore.Build.assembled_recover
#print axioms ATSPCore.Build.assembled_guessSearch
#print axioms ATSPCore.Build.assembled_smallSearch
#check ATSPCore.Cells.smallOuts_length
#check ATSPCore.Cells.smallBody_size
#check ATSPCore.Cells.smallLevels_size
#check ATSPCore.Cells.smallSearchCmd_size
#check ATSPCore.Cells.smallIn_allowed
#check ATSPCore.Cells.smallOutCell_allowed
#check ATSPCore.Cells.smallPosLevel_allowed
#check ATSPCore.Cells.smallTyLevel_allowed
#check ATSPCore.Cells.smallBody_uses
#check ATSPCore.Cells.smallLevels_uses
#check ATSPCore.Cells.smallSearchCmd_uses
#check ATSPCore.Cells.mem_smallRoom
#check ATSPCore.Cells.card_smallRoom
#check ATSPCore.Cells.smallSearchCmd_room
#check ATSPCore.Cells.cell_smallSearch
#check ATSPCore.Cells.cell_smallSearch_decides
#check ATSPCore.Cells.smallLevelsTime_le
#check ATSPCore.Cells.smallTime_le
#check ATSPCore.Cells.smallTime_closed
#check ATSPCore.Cells.Level.not_cells_of
#check ATSPCore.Cells.Level.not_rest_of
#check ATSPCore.Cells.nest_mono
#check ATSPCore.Cells.nest_le
#check ATSPCore.Cells.levelTime_nest
#check ATSPCore.Cells.levelTime_le
#check ATSPCore.Cells.bits_true
#check ATSPCore.Cells.bits_of_true
#check ATSPCore.Cells.decide_iff
#check ATSPCore.Cells.decide_of_eq
#print ATSPCore.Typed.RectS
#print ATSPCore.Typed.TriS
#print ATSPCore.Typed.ClearS
#print ATSPCore.Typed.candMap
#print ATSPCore.Typed.candSet
#print ATSPCore.Typed.SameType
#print ATSPCore.Typed.sameOf
#print ATSPCore.Circuit.noRectS
#print ATSPCore.Circuit.noTriS
#print ATSPCore.Circuit.rectSCost
#print ATSPCore.Circuit.triSCost
#print ATSPCore.Circuit.sameCost
#print ATSPCore.Circuit.sameClean
#print ATSPCore.Circuit.sameCleanTest
#print ATSPCore.Circuit.Cand
#print ATSPCore.Circuit.CandPin
#print ATSPCore.Circuit.CandOut
#print ATSPCore.Circuit.candLoad
#print ATSPCore.Circuit.posGiven
#print ATSPCore.Circuit.tyGiven
#print ATSPCore.Circuit.candPrices
#print ATSPCore.Circuit.candSetWire
#print ATSPCore.Circuit.candTypeWire
#print ATSPCore.Circuit.candSetCost
#print ATSPCore.Circuit.candSetWires
#print ATSPCore.Circuit.candTypeCost
#print ATSPCore.Circuit.candTypeWires
#print ATSPCore.Circuit.candBaseCost
#print ATSPCore.Circuit.candBase
#print ATSPCore.Circuit.candBank
#print ATSPCore.Circuit.candSetInto
#print ATSPCore.Circuit.candSameRel
#print ATSPCore.Circuit.distinctCost
#print ATSPCore.Circuit.candDistinct
#print ATSPCore.Circuit.typeGiven
#print ATSPCore.Circuit.candSame
#print ATSPCore.Circuit.candClear
#print ATSPCore.Circuit.candOutWire
#print ATSPCore.Circuit.candRawBank
#print ATSPCore.Circuit.candOutInto
#print ATSPCore.Circuit.candCost
#print ATSPCore.Circuit.candProgram
#print ATSPCore.Circuit.candNet
#print ATSPCore.Cells.SmallAux
#print ATSPCore.Cells.SCell
#print ATSPCore.Cells.smallPosCell
#print ATSPCore.Cells.smallTyCell
#print ATSPCore.Cells.smallHit
#print ATSPCore.Cells.smallDistinct
#print ATSPCore.Cells.smallClear
#print ATSPCore.Cells.smallPosLevel
#print ATSPCore.Cells.smallTyLevel
#print ATSPCore.Cells.smallIn
#print ATSPCore.Cells.smallOuts
#print ATSPCore.Cells.smallOutCell
#print ATSPCore.Cells.smallBody
#print ATSPCore.Cells.smallTyRun
#print ATSPCore.Cells.smallLevels
#print ATSPCore.Cells.smallSearchCmd
#print ATSPCore.Cells.smallBodyTime
#print ATSPCore.Cells.smallLevelsTime
#print ATSPCore.Cells.smallTime
#print ATSPCore.Cells.smallBodyCode
#print ATSPCore.Cells.smallLevelsCode
#print ATSPCore.Cells.smallCode
#print ATSPCore.Cells.smallCells
#print ATSPCore.Cells.SmallLoaded
#print ATSPCore.Cells.SmallData
#print ATSPCore.Cells.SmallAnswer
#print ATSPCore.Cells.smallIndex
#print ATSPCore.Cells.SmallPlain
#print ATSPCore.Cells.SmallWritten
#print ATSPCore.Cells.SmallFixed
#print ATSPCore.Cells.SmallKeep
#print ATSPCore.Cells.SmallRejected
#print ATSPCore.Cells.SmallFound
#print ATSPCore.Cells.CandMatch
#print ATSPCore.Cells.CandMarked
#print ATSPCore.Cells.withPos
#print ATSPCore.Cells.withTy
#print ATSPCore.Cells.SmallAllowed
#print ATSPCore.Cells.smallWork
#print ATSPCore.Cells.smallPlace
#print ATSPCore.Cells.smallRoom
#print ATSPCore.Cells.levelTime
#print ATSPCore.Cells.nest
#print ATSPCore.Circuit.rectEq
#print ATSPCore.Circuit.triEq
#print axioms ATSPCore.Cells.Written.mono
#print axioms ATSPCore.Cells.written_not_data
#print axioms ATSPCore.Cells.hit_not
#print axioms ATSPCore.Cells.GuessFixed.not_hit
#print axioms ATSPCore.Cells.GuessFixed.not_written
#print axioms ATSPCore.Cells.Anchored.not_written
#print axioms ATSPCore.Cells.anchor_quiet
#print axioms ATSPCore.Cells.second_quiet
#print axioms ATSPCore.Cells.reps_quiet
#print axioms ATSPCore.Cells.GuessLoaded.congr
#print axioms ATSPCore.Cells.searchInto
#print axioms ATSPCore.Cells.search_written
#print axioms ATSPCore.Cells.guessSearchAt_writes
#print axioms ATSPCore.Cells.typeLevels_writes
#print axioms ATSPCore.Cells.secondRun_writes
#print axioms ATSPCore.Cells.guessSearchCmd_writes
#print axioms ATSPCore.Cells.typeLevels_dataFree
#print axioms ATSPCore.Cells.secondRun_dataFree
#print axioms ATSPCore.Cells.guessSearchCmd_dataFree
#print axioms ATSPCore.Cells.repsLevel_fixed
#print axioms ATSPCore.Cells.secondLevel_anchored
#print axioms ATSPCore.Cells.repsLevel_body
#print axioms ATSPCore.Cells.secondLevel_body
#print axioms ATSPCore.Cells.anchorLevel_body
#print axioms ATSPCore.Cells.repsLevel_apart
#print axioms ATSPCore.Cells.secondLevel_apart
#print axioms ATSPCore.Cells.anchorLevel_apart
#print axioms ATSPCore.Cells.answer_not_cells
#print axioms ATSPCore.Cells.GuessFound.congr
#print axioms ATSPCore.Cells.answer_of_found
#print axioms ATSPCore.Cells.answer_of_clear
#print axioms ATSPCore.Cells.bits_true
#print axioms ATSPCore.Cells.bits_of_true
#print axioms ATSPCore.Cells.decide_of_eq
#print axioms ATSPCore.Cells.withRep_self
#print axioms ATSPCore.Cells.withSecond_self
#print axioms ATSPCore.Cells.withRep_ne
#print axioms ATSPCore.Cells.reps_withRep
#print axioms ATSPCore.Cells.guessBits_anchor_withRep
#print axioms ATSPCore.Cells.guessBits_second_withRep
#print axioms ATSPCore.Cells.guessBits_anchor_withSecond
#print axioms ATSPCore.Cells.guessBits_withRep_ne
#print axioms ATSPCore.Cells.decide_repBits
#print axioms ATSPCore.Cells.decide_anchorBits
#print axioms ATSPCore.Cells.decide_secondBits
#print axioms ATSPCore.Cells.anchor_of_bits
#print axioms ATSPCore.Cells.second_of_bits
#print axioms ATSPCore.Cells.reps_of_bits
#print axioms ATSPCore.Cells.Matches.ext
#print axioms ATSPCore.Cells.Matches.put
#print axioms ATSPCore.Cells.Matches.second
#print axioms ATSPCore.Cells.Matches.anchored
#print axioms ATSPCore.Cells.guessSearchAt_sim
#print axioms ATSPCore.Cells.typeLevels_sim
#print axioms ATSPCore.Cells.secondRun_sim
#print axioms ATSPCore.Cells.guessSearchCmd_sim
#print axioms ATSPCore.Cells.guessSearchCmd_run
#print axioms ATSPCore.Cells.guessSearchCmd_decides
#print axioms ATSPCore.Cells.reps_count
#print axioms ATSPCore.Cells.guessSearchAt_size
#print axioms ATSPCore.Cells.typeLevels_size
#print axioms ATSPCore.Cells.secondRun_size
#print axioms ATSPCore.Cells.guessSearchCmd_size
#print axioms ATSPCore.Cells.anchor_allowed
#print axioms ATSPCore.Cells.second_allowed
#print axioms ATSPCore.Cells.reps_allowed
#print axioms ATSPCore.Cells.Allowed.mono
#print axioms ATSPCore.Cells.guessSearchAt_uses
#print axioms ATSPCore.Cells.typeLevels_uses
#print axioms ATSPCore.Cells.secondRun_uses
#print axioms ATSPCore.Cells.guessSearchCmd_uses
#print axioms ATSPCore.Cells.mem_gRoom
#print axioms ATSPCore.Cells.card_auxIndex
#print axioms ATSPCore.Cells.card_gRoom
#print axioms ATSPCore.Cells.guessSearchCmd_room
#print axioms ATSPCore.Cells.cell_guessSearch
#print axioms ATSPCore.Cells.nest_mono
#print axioms ATSPCore.Cells.nest_le
#print axioms ATSPCore.Cells.levelTime_nest
#print axioms ATSPCore.Cells.typesTime_nest
#print axioms ATSPCore.Cells.guessTime_le
#print axioms ATSPCore.Cells.count_le
#print axioms ATSPCore.Cells.guessTime_closed
#print axioms ATSPCore.Cells.searchTime_le'
#print axioms ATSPCore.Cells.guessTime_nodes

#print axioms ATSPCore.Typed.clearS_map
#print axioms ATSPCore.Typed.clearS_congr
#print axioms ATSPCore.Typed.candMap_pos
#print axioms ATSPCore.Typed.mem_candSet
#print axioms ATSPCore.Typed.sameOf_cand
#print axioms ATSPCore.Typed.clearS_sameOf
#print axioms ATSPCore.Typed.card_candSet
#print axioms ATSPCore.Typed.core_of_cand
#print axioms ATSPCore.Typed.exists_candSet
#print axioms ATSPCore.Typed.extend_eq
#print axioms ATSPCore.Typed.cand_of_clear
#print axioms ATSPCore.Typed.cand_iff
#print axioms ATSPCore.Typed.smallSearch_none_iff
#print axioms ATSPCore.Typed.smallSearch_none_iff_cand
#print axioms ATSPCore.Circuit.noRectS_iff
#print axioms ATSPCore.Circuit.noTriS_iff
#print axioms ATSPCore.Circuit.members_candSetWire
#print axioms ATSPCore.Circuit.cand_size
#print axioms ATSPCore.Circuit.cand_compiled_set
#print axioms ATSPCore.Circuit.cand_compiled_distinct
#print axioms ATSPCore.Circuit.cand_compiled_clear
#print axioms ATSPCore.Circuit.cand_compiled_clear'
#print axioms ATSPCore.Circuit.cand_run_set
#print axioms ATSPCore.Meter.Poly.same
#print axioms ATSPCore.Meter.Poly.cand
#print axioms ATSPCore.Meter.Poly.cand_poly
#print axioms ATSPCore.Cells.smallWritten_plain
#print axioms ATSPCore.Cells.smallWritten_indexed
#print axioms ATSPCore.Cells.SmallWritten.mono
#print axioms ATSPCore.Cells.small_written_not_data
#print axioms ATSPCore.Cells.small_hit_not
#print axioms ATSPCore.Cells.small_flags_not_answer
#print axioms ATSPCore.Cells.SmallFixed.not_hit
#print axioms ATSPCore.Cells.SmallFixed.not_written
#print axioms ATSPCore.Cells.SmallKeep.not_hit
#print axioms ATSPCore.Cells.SmallKeep.not_written
#print axioms ATSPCore.Cells.smallPosLevel_quiet
#print axioms ATSPCore.Cells.smallTyLevel_quiet
#print axioms ATSPCore.Cells.SmallFixed.not_posLevel
#print axioms ATSPCore.Cells.SmallKeep.not_tyLevel
#print axioms ATSPCore.Cells.SmallFixed.not_tyLevel
#print axioms ATSPCore.Cells.SmallLoaded.congr
#print axioms ATSPCore.Cells.smallBody_writes
#print axioms ATSPCore.Cells.smallTyRun_writes
#print axioms ATSPCore.Cells.smallLevels_writes
#print axioms ATSPCore.Cells.smallLevels_dataFree
#print axioms ATSPCore.Cells.smallTyRun_dataFree
#print axioms ATSPCore.Cells.smallTyLevel_body
#print axioms ATSPCore.Cells.smallTyRun_body
#print axioms ATSPCore.Cells.smallTyLevel_apart
#print axioms ATSPCore.Cells.smallPosLevel_apart
#print axioms ATSPCore.Cells.SmallFound.congr
#print axioms ATSPCore.Cells.withPos_self
#print axioms ATSPCore.Cells.withPos_ne
#print axioms ATSPCore.Cells.withTy_ne
#print axioms ATSPCore.Cells.withTy_self
#print axioms ATSPCore.Cells.small_decide_comm
#print axioms ATSPCore.Cells.CandMatch.ext
#print axioms ATSPCore.Cells.CandMatch.mono
#print axioms ATSPCore.Cells.CandMatch.transfer
#print axioms ATSPCore.Cells.CandMarked.transfer
#print axioms ATSPCore.Cells.CandMarked.any
#print axioms ATSPCore.Cells.CandMarked.cand
#print axioms ATSPCore.Cells.CandMatch.pos_eq
#print axioms ATSPCore.Cells.CandMatch.putTy
#print axioms ATSPCore.Cells.smallWiring
#print axioms ATSPCore.Cells.smallOutCell_inj
#print axioms ATSPCore.Cells.smallBody_sim
#print axioms ATSPCore.Cells.smallLevels_sim
#print axioms ATSPCore.Cells.smallSearchCmd_sim
#print axioms ATSPCore.Cells.smallSearchCmd_run
#print axioms ATSPCore.Cells.smallSearchCmd_decides
#print axioms ATSPCore.Cells.smallOuts_length
#print axioms ATSPCore.Cells.smallBody_size
#print axioms ATSPCore.Cells.smallLevels_size
#print axioms ATSPCore.Cells.smallSearchCmd_size
#print axioms ATSPCore.Cells.smallIn_allowed
#print axioms ATSPCore.Cells.smallOutCell_allowed
#print axioms ATSPCore.Cells.smallPosLevel_allowed
#print axioms ATSPCore.Cells.smallTyLevel_allowed
#print axioms ATSPCore.Cells.smallBody_uses
#print axioms ATSPCore.Cells.smallLevels_uses
#print axioms ATSPCore.Cells.smallSearchCmd_uses
#print axioms ATSPCore.Cells.mem_smallRoom
#print axioms ATSPCore.Cells.card_smallRoom
#print axioms ATSPCore.Cells.smallSearchCmd_room
#print axioms ATSPCore.Cells.cell_smallSearch
#print axioms ATSPCore.Cells.cell_smallSearch_decides
#print axioms ATSPCore.Cells.smallLevelsTime_le
#print axioms ATSPCore.Cells.smallTime_le
#print axioms ATSPCore.Cells.smallTime_closed
#print axioms ATSPCore.Cells.Level.not_cells_of
#print axioms ATSPCore.Cells.Level.not_rest_of
#print axioms ATSPCore.Cells.nest_mono
#print axioms ATSPCore.Cells.nest_le
#print axioms ATSPCore.Cells.levelTime_nest
#print axioms ATSPCore.Cells.levelTime_le
#print axioms ATSPCore.Cells.bits_true
#print axioms ATSPCore.Cells.bits_of_true
#print axioms ATSPCore.Cells.decide_iff
#print axioms ATSPCore.Cells.decide_of_eq

#check ATSPCore.Circuit.cell_guess

#print axioms ATSPCore.Stable.sum
#print axioms ATSPCore.splice_stable
#print axioms ATSPCore.splice_decreases
#print axioms ATSPCore.splice
#print axioms ATSPCore.tour_iff_reaches
#print axioms ATSPCore.Tour.no_loop

#print axioms ATSPCore.shifts
#print axioms ATSPCore.Network.valid_swap
#print axioms ATSPCore.Network.total_swap
#print axioms ATSPCore.lift_tour
#print axioms ATSPCore.realize
#print axioms ATSPCore.exact_relaxation

#print axioms ATSPCore.Origin.unique
#print axioms ATSPCore.Origin.source
#print axioms ATSPCore.Tour.covered
#print axioms ATSPCore.crosses
#print axioms ATSPCore.small_witness
#print axioms ATSPCore.pinned_connected

#print axioms ATSPCore.node_bound
#print axioms ATSPCore.found
#print axioms ATSPCore.rejected

#print axioms ATSPCore.starts_mono
#print axioms ATSPCore.trace_spec
#print axioms ATSPCore.obstruct
#print axioms ATSPCore.clean_spec
#print axioms ATSPCore.search_size

#print axioms ATSPCore.Network.canonical_valid
#print axioms ATSPCore.Network.admits_iff
#print axioms ATSPCore.Network.recognition_spec
#print axioms ATSPCore.Network.failure
#print axioms ATSPCore.Network.success

#print axioms ATSPCore.starts_inside
#print axioms ATSPCore.count_direct
#print axioms ATSPCore.factor_exists
#print axioms ATSPCore.matching_rank
#print axioms ATSPCore.certified_iff
#print axioms ATSPCore.recognized_iff

#print axioms ATSPCore.Word.le_better
#print axioms ATSPCore.Word.le_combine
#print axioms ATSPCore.Word.le_best
#print axioms ATSPCore.Word.run_append
#print axioms ATSPCore.Word.order_length
#print axioms ATSPCore.Word.split

#print axioms ATSPCore.Word.single
#print axioms ATSPCore.Word.correct
#print axioms ATSPCore.Word.half
#print axioms ATSPCore.Word.calls_bound

#print axioms ATSPCore.choose_mono_left
#print axioms ATSPCore.binom_term
#print axioms ATSPCore.tilt
#print axioms ATSPCore.branch_tilt
#print axioms ATSPCore.plain
#print axioms ATSPCore.depth_one
#print axioms ATSPCore.last_tilt
#print axioms ATSPCore.proportion

#print axioms ATSPCore.plain90
#print axioms ATSPCore.plain75
#print axioms ATSPCore.plain747
#print axioms ATSPCore.overlay85
#print axioms ATSPCore.overlay94

#print axioms ATSPCore.Parts.alphabet_size
#print axioms ATSPCore.Parts.recover
#print axioms ATSPCore.Prefix.inside
#print axioms ATSPCore.suffix_bound
#print axioms ATSPCore.physical_cut

#print axioms ATSPCore.Route.trans
#print axioms ATSPCore.Route.change
#print axioms ATSPCore.Route.compare
#print axioms ATSPCore.Route.stop
#print axioms ATSPCore.Route.unique
#print axioms ATSPCore.Signal.inside
#print axioms ATSPCore.Signal.mono
#print axioms ATSPCore.mem_rows
#print axioms ATSPCore.mem_letters
#print axioms ATSPCore.Matching.column
#print axioms ATSPCore.cover_of_tour
#print axioms ATSPCore.Arrives.along
#print axioms ATSPCore.forced_link

#print axioms ATSPCore.account
#print axioms ATSPCore.pin_one
#print axioms ATSPCore.pin_tree
#print axioms ATSPCore.signal_support

#print axioms ATSPCore.join_bijections
#print axioms ATSPCore.Matching.replace
#print axioms ATSPCore.origin_stable
#print axioms ATSPCore.matching_covered
#print axioms ATSPCore.joined_cost

#print axioms ATSPCore.combine_components
#print axioms ATSPCore.split_exact

#print axioms ATSPCore.Packing.Board.start
#print axioms ATSPCore.Packing.Board.rest
#print axioms ATSPCore.Packing.Board.shrink
#print axioms ATSPCore.Packing.Bij_erase
#print axioms ATSPCore.Packing.extend
#print axioms ATSPCore.Packing.drop_route
#print axioms ATSPCore.Packing.pop_route
#print axioms ATSPCore.Packing.grow_route

#print axioms ATSPCore.Packing.Paths.congr
#print axioms ATSPCore.Packing.peel
#print axioms ATSPCore.Packing.restore
#print axioms ATSPCore.Packing.finish

#print axioms ATSPCore.Packing.order_cons
#print axioms ATSPCore.Packing.encode
#print axioms ATSPCore.Packing.decode
#print axioms ATSPCore.Packing.initial_board
#print axioms ATSPCore.Packing.paths_iff
#print axioms ATSPCore.Packing.packed_iff

#print axioms ATSPCore.Packing.state_bound
#print axioms ATSPCore.Packing.state_at
#print axioms ATSPCore.Packing.advance_mem
#print axioms ATSPCore.Packing.run_iff
#print axioms ATSPCore.Packing.solve_iff

#print axioms ATSPCore.Signal.copy
#print axioms ATSPCore.Locks.apply
#print axioms ATSPCore.lock_exists

#print axioms ATSPCore.edge_iff
#print axioms ATSPCore.matching_sound
#print axioms ATSPCore.matching_iff
#print axioms ATSPCore.hybrid_split
#print axioms ATSPCore.hybrid_exact
#print axioms ATSPCore.recognized_hybrid

#print axioms ATSPCore.Hungarian.image_eq
#print axioms ATSPCore.Hungarian.size_eq
#print axioms ATSPCore.Hungarian.sum_columns
#print axioms ATSPCore.Hungarian.exact_cost
#print axioms ATSPCore.Hungarian.optimum
#print axioms ATSPCore.Hungarian.seed_inv

#print axioms ATSPCore.Hungarian.on_boundary
#print axioms ATSPCore.Hungarian.stuck
#print axioms ATSPCore.Hungarian.pick_spec
#print axioms ATSPCore.Hungarian.raise_min
#print axioms ATSPCore.Hungarian.raise_inv

#print axioms ATSPCore.Hungarian.patch_tight
#print axioms ATSPCore.Hungarian.switch
#print axioms ATSPCore.Hungarian.grow_inv

#print axioms ATSPCore.Hungarian.augment_spec
#print axioms ATSPCore.Hungarian.base_spec
#print axioms ATSPCore.Hungarian.build_spec
#print axioms ATSPCore.Hungarian.correct

#print axioms ATSPCore.Hungarian.raise_bound
#print axioms ATSPCore.Hungarian.augment_bound
#print axioms ATSPCore.Hungarian.build_bound

#print axioms ATSPCore.union_bound
#print axioms ATSPCore.cuts_count
#print axioms ATSPCore.cuts_complete
#print axioms ATSPCore.Parts.square
#print axioms ATSPCore.sequence_count
#print axioms ATSPCore.sequence_mono
#print axioms ATSPCore.small_complete
#print axioms ATSPCore.settings_complete

#print axioms ATSPCore.guard_iff
#print axioms ATSPCore.change_locks
#print axioms ATSPCore.branch_iff
#print axioms ATSPCore.cut_iff
#print axioms ATSPCore.solver_split
#print axioms ATSPCore.solver_correct
#print axioms ATSPCore.solver_recognized

#print axioms ATSPCore.Factors.represents
#print axioms ATSPCore.tour_exists
#print axioms ATSPCore.minimum_of_thresholds
#print axioms ATSPCore.solver_minimum
#print axioms ATSPCore.plain_minimum

#print axioms ATSPCore.sum_ceiling
#print axioms ATSPCore.small_size
#print axioms ATSPCore.small_count
#print axioms ATSPCore.candidate_bound
#print axioms ATSPCore.cut_sizes
#print axioms ATSPCore.visits_bound
#print axioms ATSPCore.layer_bound

#print axioms ATSPCore.Stream.ext_cost
#print axioms ATSPCore.Stream.choose_spec
#print axioms ATSPCore.Stream.choose_eq
#print axioms ATSPCore.Stream.nodes_bound
#print axioms ATSPCore.Stream.subset_spec
#print axioms ATSPCore.Stream.subsets_eq
#print axioms ATSPCore.Stream.choices_eq

#print axioms ATSPCore.flood_sub
#print axioms ATSPCore.flood_fixed
#print axioms ATSPCore.reach_start
#print axioms ATSPCore.reach_step
#print axioms ATSPCore.reach_induction
#print axioms ATSPCore.visible_iff
#print axioms ATSPCore.joins_iff

#print axioms ATSPCore.Stream.best_image
#print axioms ATSPCore.Stream.best_union
#print axioms ATSPCore.Stream.word_eq
#print axioms ATSPCore.Stream.visit_eq
#print axioms ATSPCore.Stream.link_test
#print axioms ATSPCore.Stream.tree_test
#print axioms ATSPCore.Stream.assign_eq
#print axioms ATSPCore.Stream.small_eq
#print axioms ATSPCore.Stream.price_eq
#print axioms ATSPCore.Stream.optimize_eq
#print axioms ATSPCore.Stream.overlay_optimum
#print axioms ATSPCore.Stream.plain_optimum

#print axioms ATSPCore.Stream.tally_bound
#print axioms ATSPCore.Stream.repeat_bound
#print axioms ATSPCore.Stream.batch_bound
#print axioms ATSPCore.Stream.layer_limit

#print axioms ATSPCore.Stream.extras_bound
#print axioms ATSPCore.Stream.log_factor
#print axioms ATSPCore.Stream.total_bound
#print axioms ATSPCore.Stream.plain_calls
#print axioms ATSPCore.Stream.overlay_calls

#print axioms ATSPCore.best_attains
#print axioms ATSPCore.charge_bound
#print axioms ATSPCore.edge_bound
#print axioms ATSPCore.run_bound
#print axioms ATSPCore.word_bound
#print axioms ATSPCore.packing_bound
#print axioms ATSPCore.assignment_bound
#print axioms ATSPCore.tour_bound

#print axioms ATSPCore.Stream.choose_depth
#print axioms ATSPCore.Stream.word_depth
#print axioms ATSPCore.Stream.events_bound
#print axioms ATSPCore.Stream.traversal_bound

#print axioms ATSPCore.Stream.overhead_exp
#print axioms ATSPCore.Stream.cube
#print axioms ATSPCore.Stream.cube_log
#print axioms ATSPCore.Stream.eventual_room
#print axioms ATSPCore.Stream.fixed_room
#print axioms ATSPCore.Stream.slack
#print axioms ATSPCore.Stream.inflate
#print axioms ATSPCore.Stream.power_slack
#print axioms ATSPCore.Stream.absorb
#print axioms ATSPCore.Stream.call_rate
#print axioms ATSPCore.Stream.reported_calls

#print axioms ATSPCore.starts_sub
#print axioms ATSPCore.starts_drop
#print axioms ATSPCore.clamp_walks
#print axioms ATSPCore.clamp_admits
#print axioms ATSPCore.clamped_failure
#print axioms ATSPCore.clamped_nodes

#print axioms ATSPCore.Fallback.exits
#print axioms ATSPCore.Fallback.from_tour
#print axioms ATSPCore.Fallback.close
#print axioms ATSPCore.Fallback.cost
#print axioms ATSPCore.Fallback.path_iff
#print axioms ATSPCore.Fallback.optimum

#print axioms ATSPCore.Fallback.visit_one
#print axioms ATSPCore.Fallback.calls
#print axioms ATSPCore.Answer.attained
#print axioms ATSPCore.dispatch_correct
#print axioms ATSPCore.factor_dispatch
#print axioms ATSPCore.recover_spec

#print axioms ATSPCore.Hungarian.scans_length
#print axioms ATSPCore.Hungarian.history_length
#print axioms ATSPCore.Hungarian.Within.mono
#print axioms ATSPCore.Hungarian.scans_bound
#print axioms ATSPCore.Hungarian.history_bound

#print axioms ATSPCore.Hungarian.exp_bound
#print axioms ATSPCore.Hungarian.scan_bounds
#print axioms ATSPCore.Hungarian.edge_scans

#print axioms ATSPCore.Circuit.Makes.trans
#print axioms ATSPCore.Circuit.Makes.both
#print axioms ATSPCore.Circuit.Makes.weaken
#print axioms ATSPCore.Circuit.Makes.pair
#print axioms ATSPCore.Circuit.Makes.mono
#print axioms ATSPCore.Circuit.Makes.out
#print axioms ATSPCore.Circuit.Has.input
#print axioms ATSPCore.Circuit.Has.lit
#print axioms ATSPCore.Circuit.Has.mono
#print axioms ATSPCore.Circuit.Has.convert
#print axioms ATSPCore.Circuit.Has.weaken
#print axioms ATSPCore.Circuit.Has.bin
#print axioms ATSPCore.Circuit.Has.neg
#print axioms ATSPCore.Circuit.Makes.thenBit
#print axioms ATSPCore.Circuit.make
#print axioms ATSPCore.Circuit.any
#print axioms ATSPCore.Circuit.every
#print axioms ATSPCore.Circuit.Bank.bits_iff
#print axioms ATSPCore.Circuit.Bank.bits_eq
#print axioms ATSPCore.Circuit.Bank.union_bits
#print axioms ATSPCore.Circuit.Makes.spec
#print axioms ATSPCore.Circuit.Has.spec
#print axioms ATSPCore.Circuit.stack_length
#print axioms ATSPCore.Circuit.stack_run
#print axioms ATSPCore.Circuit.given_bits

#print axioms ATSPCore.starts_subdomain
#print axioms ATSPCore.Clean.sub
#print axioms ATSPCore.shrinking
#print axioms ATSPCore.shrink_spec
#print axioms ATSPCore.witnessIn_spec
#print axioms ATSPCore.witness_spec
#print axioms ATSPCore.witnessOf_spec
#print axioms ATSPCore.witnessOf_card
#print axioms ATSPCore.clean_empty
#print axioms ATSPCore.obstruction_obstructions
#print axioms ATSPCore.obstruction_card

#print axioms ATSPCore.Circuit.tail_succ
#print axioms ATSPCore.Circuit.sign
#print axioms ATSPCore.Circuit.complement
#print axioms ATSPCore.Circuit.carry_range
#print axioms ATSPCore.Circuit.carry_step
#print axioms ATSPCore.Circuit.sum_bit
#print axioms ATSPCore.Circuit.read_signed
#print axioms ATSPCore.Circuit.WordBits.inv
#print axioms ATSPCore.Circuit.carry_gates
#print axioms ATSPCore.Circuit.WordBits.add
#print axioms ATSPCore.Circuit.WordBits.negative

#print axioms ATSPCore.Circuit.TableBits.compare
#print axioms ATSPCore.Circuit.Inputs.high
#print axioms ATSPCore.Circuit.Inputs.low
#print axioms ATSPCore.Circuit.unit_size
#print axioms ATSPCore.Circuit.unit_performs

#print axioms ATSPCore.Circuit.mem_members
#print axioms ATSPCore.Circuit.members_of
#print axioms ATSPCore.Circuit.members_erase
#print axioms ATSPCore.Circuit.member
#print axioms ATSPCore.Circuit.Makes.keep
#print axioms ATSPCore.Circuit.erase_mask
#print axioms ATSPCore.Circuit.Edges.weaken
#print axioms ATSPCore.Circuit.walk_gates
#print axioms ATSPCore.Circuit.clean_gates

#print axioms ATSPCore.Circuit.prune_gates
#print axioms ATSPCore.Circuit.shrink_gates
#print axioms ATSPCore.Circuit.oracle_gates

#print axioms ATSPCore.Circuit.registers

#print axioms ATSPCore.Circuit.loaded
#print axioms ATSPCore.Circuit.mask_loaded
#print axioms ATSPCore.Circuit.fields_count

#print axioms ATSPCore.Circuit.issue_exact
#print axioms ATSPCore.Circuit.fire_exact
#print axioms ATSPCore.Circuit.marked_exact
#print axioms ATSPCore.Circuit.scan_some
#print axioms ATSPCore.Circuit.scan_none
#print axioms ATSPCore.Circuit.scan_bill

#print axioms ATSPCore.Circuit.drop_vector
#print axioms ATSPCore.Circuit.population_vector
#print axioms ATSPCore.Circuit.check_vector
#print axioms ATSPCore.Circuit.node_value
#print axioms ATSPCore.Circuit.implements_of
#print axioms ATSPCore.Circuit.node_bill
#print axioms ATSPCore.Circuit.traversal_bill
#print axioms ATSPCore.Circuit.ImplementsIn.serves
#print axioms ATSPCore.Circuit.traversal_bill_of

#print axioms ATSPCore.Circuit.emitted_spec
#print axioms ATSPCore.Circuit.emitted_card
#print axioms ATSPCore.Circuit.traverse_found
#print axioms ATSPCore.Circuit.traverse_rejected
#print axioms ATSPCore.Circuit.capped_fit
#print axioms ATSPCore.Circuit.fits_univ_min
#print axioms ATSPCore.Circuit.start_mask
#print axioms ATSPCore.Circuit.search_answer
#print axioms ATSPCore.Circuit.search_answer_of
#print axioms ATSPCore.Circuit.generated_recognition
#print axioms ATSPCore.Circuit.recognition_resources
#print axioms ATSPCore.Circuit.unpack
#print axioms ATSPCore.Circuit.after_search

#print axioms ATSPCore.Circuit.safe_zero
#print axioms ATSPCore.Circuit.digit_zero
#print axioms ATSPCore.Circuit.signed_unique
#print axioms ATSPCore.Circuit.packed_inj
#print axioms ATSPCore.Circuit.Encoded.bits
#print axioms ATSPCore.Circuit.less
#print axioms ATSPCore.Circuit.prefer_spec
#print axioms ATSPCore.Circuit.min_bit
#print axioms ATSPCore.Circuit.sum_output

#print axioms ATSPCore.Circuit.scalar_bill

#print axioms ATSPCore.Circuit.Models.mono
#print axioms ATSPCore.Circuit.Models.pre
#print axioms ATSPCore.Circuit.literal_ok
#print axioms ATSPCore.Circuit.missing_ok
#print axioms ATSPCore.Circuit.Models.join
#print axioms ATSPCore.Circuit.Models.best
#print axioms ATSPCore.Circuit.fold_bound

#print axioms ATSPCore.Circuit.select_bill
#print axioms ATSPCore.Circuit.select_bound

#print axioms ATSPCore.Circuit.event_pos
#print axioms ATSPCore.Circuit.frame_time
#print axioms ATSPCore.Circuit.frame_space

#print axioms ATSPCore.Circuit.safe_of_abs
#print axioms ATSPCore.Circuit.child_sum_safe
#print axioms ATSPCore.Circuit.evaluation

#print axioms ATSPCore.Circuit.headroom
#print axioms ATSPCore.Circuit.state_limit
#print axioms ATSPCore.Circuit.path_bill
#print axioms ATSPCore.Circuit.path_decision

#print axioms ATSPCore.Circuit.winner
#print axioms ATSPCore.Circuit.Wins.unique
#print axioms ATSPCore.Circuit.elected
#print axioms ATSPCore.Circuit.vacant
#print axioms ATSPCore.Circuit.dispatch_bit
#print axioms ATSPCore.Circuit.election

#print axioms ATSPCore.Chip.frozen
#print axioms ATSPCore.Chip.finish

#print axioms ATSPCore.Chip.process_spec
#print axioms ATSPCore.Chip.reduce_correct

#print axioms ATSPCore.Chip.layout
#print axioms ATSPCore.Chip.Ready.get
#print axioms ATSPCore.Chip.Ready.active
#print axioms ATSPCore.Chip.Ready.row
#print axioms ATSPCore.Chip.Ready.col
#print axioms ATSPCore.Chip.Ready.left
#print axioms ATSPCore.Chip.Ready.right
#print axioms ATSPCore.Chip.Ready.result
#print axioms ATSPCore.Chip.Ready.alt
#print axioms ATSPCore.Chip.Ready.p
#print axioms ATSPCore.Chip.Ready.q
#print axioms ATSPCore.Chip.Data.keep
#print axioms ATSPCore.Chip.Data.read

#print axioms ATSPCore.Chip.Small.mono
#print axioms ATSPCore.Chip.Small.next
#print axioms ATSPCore.Chip.Small.slack
#print axioms ATSPCore.Chip.Small.diff

#print axioms ATSPCore.Chip.subtract
#print axioms ATSPCore.Chip.slackBits
#print axioms ATSPCore.Chip.compareBits
#print axioms ATSPCore.Chip.pivotBits
#print axioms ATSPCore.Chip.holderBits

#print axioms ATSPCore.Chip.mux
#print axioms ATSPCore.Chip.inserted
#print axioms ATSPCore.Chip.Writes.save
#print axioms ATSPCore.Chip.Writes.select
#print axioms ATSPCore.Chip.reset

#print axioms ATSPCore.Chip.dualP
#print axioms ATSPCore.Chip.dualQ
#print axioms ATSPCore.Chip.patched
#print axioms ATSPCore.Chip.changeState

#print axioms ATSPCore.Chip.rolls_succ
#print axioms ATSPCore.Chip.ownerNet
#print axioms ATSPCore.Chip.stepNet
#print axioms ATSPCore.Chip.layers

#print axioms ATSPCore.Chip.rowNet
#print axioms ATSPCore.Chip.processNet
#print axioms ATSPCore.Chip.finalNet

#print axioms ATSPCore.Chip.digits
#print axioms ATSPCore.Chip.recordBits
#print axioms ATSPCore.Chip.collect
#print axioms ATSPCore.Chip.gather
#print axioms ATSPCore.Chip.gatherAll

#print axioms ATSPCore.Chip.readout
#print axioms ATSPCore.Chip.tableSolve
#print axioms ATSPCore.Chip.output_safe

#print axioms ATSPCore.Chip.fit_of_bound
#print axioms ATSPCore.Chip.rates
#print axioms ATSPCore.Chip.rowPort
#print axioms ATSPCore.Chip.colPort
#print axioms ATSPCore.Chip.port_count

#print axioms ATSPCore.Chip.enabled
#print axioms ATSPCore.Chip.priceBits
#print axioms ATSPCore.Chip.cheaper

#print axioms ATSPCore.Chip.oneEntry
#print axioms ATSPCore.Chip.quoteBit
#print axioms ATSPCore.Chip.entry
#print axioms ATSPCore.Chip.pricedAll

#print axioms ATSPCore.Circuit.compose_search

#print axioms ATSPCore.Circuit.roadValue
#print axioms ATSPCore.Circuit.roadCheck
#print axioms ATSPCore.Circuit.transitionBit

#print axioms ATSPCore.Circuit.table_size
#print axioms ATSPCore.Circuit.build_table

#print axioms ATSPCore.Circuit.path_resources

#print axioms ATSPCore.Circuit.extended
#print axioms ATSPCore.Circuit.safe_larger
#print axioms ATSPCore.Circuit.Models.widened
#print axioms ATSPCore.Circuit.total_safe
#print axioms ATSPCore.Circuit.combined

#print axioms ATSPCore.Circuit.price_pair

#print axioms ATSPCore.Circuit.saturated
#print axioms ATSPCore.Circuit.reachBits

#print axioms ATSPCore.Guard.setting_size
#print axioms ATSPCore.Guard.row
#print axioms ATSPCore.Guard.col
#print axioms ATSPCore.Guard.active
#print axioms ATSPCore.Guard.link
#print axioms ATSPCore.Guard.pin
#print axioms ATSPCore.Guard.fixed
#print axioms ATSPCore.Guard.opt
#print axioms ATSPCore.Guard.target

#print axioms ATSPCore.Guard.seedBit
#print axioms ATSPCore.Guard.sight
#print axioms ATSPCore.Guard.port
#print axioms ATSPCore.Guard.connected

#print axioms ATSPCore.Guard.tree
#print axioms ATSPCore.Guard.paid
#print axioms ATSPCore.Guard.forced
#print axioms ATSPCore.Guard.links

#print axioms ATSPCore.Meter.factor
#print axioms ATSPCore.Meter.FitsRun.lift
#print axioms ATSPCore.Meter.FitsRun.pay
#print axioms ATSPCore.Meter.miss
#print axioms ATSPCore.Meter.unit_le
#print axioms ATSPCore.Meter.scanFloor
#print axioms ATSPCore.Meter.scan_bound

#print axioms ATSPCore.Meter.positive_mul
#print axioms ATSPCore.Meter.next_bound
#print axioms ATSPCore.Meter.sequence_bound
#print axioms ATSPCore.Meter.seqCap.mono

#print axioms ATSPCore.Meter.all_bound
#print axioms ATSPCore.Meter.pick_bound

#print axioms ATSPCore.Emit.relocated
#print axioms ATSPCore.Emit.older
#print axioms ATSPCore.Emit.suffix
#print axioms ATSPCore.Emit.keep
#print axioms ATSPCore.Emit.Pin.widen
#print axioms ATSPCore.Emit.Pin.front
#print axioms ATSPCore.Emit.ordered_append
#print axioms ATSPCore.Emit.execute_append

#print axioms ATSPCore.Emit.Order.nodup
#print axioms ATSPCore.Emit.Enum.full
#print axioms ATSPCore.Emit.Enum.count
#print axioms ATSPCore.Emit.Enum.nodup
#print axioms ATSPCore.Emit.Enum.toFinset
#print axioms ATSPCore.Emit.Enum.sum_items

#print axioms ATSPCore.Circuit.relocate_length
#print axioms ATSPCore.Circuit.movePin_valid
#print axioms ATSPCore.Circuit.movePin_get
#print axioms ATSPCore.Circuit.relocate_ordered
#print axioms ATSPCore.Circuit.relocate_exec
#print axioms ATSPCore.Circuit.Net.chain_run
#print axioms ATSPCore.Circuit.Net.chain_length
#print axioms ATSPCore.Circuit.renamePin_valid
#print axioms ATSPCore.Circuit.renamePin_get
#print axioms ATSPCore.Circuit.rename_ordered
#print axioms ATSPCore.Circuit.rename_exec
#print axioms ATSPCore.Circuit.Net.rename_run
#print axioms ATSPCore.Circuit.Net.rename_length
#print axioms ATSPCore.Circuit.Net.pick_run
#print axioms ATSPCore.Circuit.Net.blank_length
#print axioms ATSPCore.Circuit.Net.pass_run
#print axioms ATSPCore.Circuit.Net.pair_run
#print axioms ATSPCore.Circuit.Net.pair_length
#print axioms ATSPCore.Circuit.Net.gate_run
#print axioms ATSPCore.Circuit.Net.gate_length
#print axioms ATSPCore.Circuit.Net.const_run
#print axioms ATSPCore.Circuit.Net.const_length
#print axioms ATSPCore.Circuit.Net.extend_run
#print axioms ATSPCore.Circuit.Net.extend_length

#print axioms ATSPCore.Meter.toolkit
#print axioms ATSPCore.Meter.filtered_ok

#print axioms ATSPCore.Meter.packet_roads

#print axioms ATSPCore.Meter.shape_iff
#print axioms ATSPCore.Meter.skipped

#print axioms ATSPCore.Meter.trial_ok
#print axioms ATSPCore.Meter.assign_ok

#print axioms ATSPCore.Meter.Checks.more
#print axioms ATSPCore.Meter.Checks.congr
#print axioms ATSPCore.Meter.Checks.both
#print axioms ATSPCore.Meter.allBits_ok
#print axioms ATSPCore.Meter.same_ok
#print axioms ATSPCore.Meter.key_ok

#print axioms ATSPCore.Meter.fetch_value
#print axioms ATSPCore.Meter.keyLength
#print axioms ATSPCore.Meter.permit_ok
#print axioms ATSPCore.Meter.permit_step

#print axioms ATSPCore.Meter.table_cost
#print axioms ATSPCore.Meter.read_ok

#print axioms ATSPCore.Meter.slot_length
#print axioms ATSPCore.Meter.slot_ne
#print axioms ATSPCore.Meter.last_unique
#print axioms ATSPCore.Meter.slots
#print axioms ATSPCore.Meter.state_count

#print axioms ATSPCore.Meter.indexCount
#print axioms ATSPCore.Meter.indices_length
#print axioms ATSPCore.Meter.indices_full
#print axioms ATSPCore.Meter.layout_ok
#print axioms ATSPCore.Meter.route_ok

#print axioms ATSPCore.Meter.plus_ok
#print axioms ATSPCore.Meter.rows_pos
#print axioms ATSPCore.Meter.start_mem
#print axioms ATSPCore.Meter.pricePins_ok

#print axioms ATSPCore.Meter.small_bound
#print axioms ATSPCore.Meter.price_ok

#print axioms ATSPCore.Meter.leading_eq
#print axioms ATSPCore.Meter.extra_pos
#print axioms ATSPCore.Meter.load_pos
#print axioms ATSPCore.Meter.enough
#print axioms ATSPCore.Meter.visit_ok

#print axioms ATSPCore.Meter.Leads.pos
#print axioms ATSPCore.Meter.max_leading
#print axioms ATSPCore.Meter.layer_ok

#print axioms ATSPCore.Meter.optimize_ok
#print axioms ATSPCore.Meter.resources

#print axioms ATSPCore.Meter.Poly.mono
#print axioms ATSPCore.Meter.Poly.input
#print axioms ATSPCore.Meter.Poly.c
#print axioms ATSPCore.Meter.Poly.mul
#print axioms ATSPCore.Meter.Poly.power
#print axioms ATSPCore.Meter.Poly.join
#print axioms ATSPCore.Meter.Poly.add

#print axioms ATSPCore.Meter.Poly.adder
#print axioms ATSPCore.Meter.Poly.minus
#print axioms ATSPCore.Meter.Poly.scalar
#print axioms ATSPCore.Meter.Poly.choose

#print axioms ATSPCore.Meter.Poly.width
#print axioms ATSPCore.Meter.Poly.edge
#print axioms ATSPCore.Meter.Poly.adjust
#print axioms ATSPCore.Meter.Poly.table
#print axioms ATSPCore.Meter.Poly.matching
#print axioms ATSPCore.Meter.Poly.guards
#print axioms ATSPCore.Meter.Poly.memory
#print axioms ATSPCore.Meter.Poly.sequence
#print axioms ATSPCore.Meter.Poly.assignment

#print axioms ATSPCore.Meter.Poly.roads
#print axioms ATSPCore.Meter.Poly.output
#print axioms ATSPCore.Meter.Poly.pins
#print axioms ATSPCore.Meter.Poly.prices
#print axioms ATSPCore.Meter.Poly.layers
#print axioms ATSPCore.Meter.Poly.optimum

#print axioms ATSPCore.Meter.address_unique
#print axioms ATSPCore.Meter.line_unique
#print axioms ATSPCore.Meter.longer
#print axioms ATSPCore.Meter.lookup
#print axioms ATSPCore.Meter.image_unique
#print axioms ATSPCore.Meter.image_size

#print axioms ATSPCore.Meter.nets
#print axioms ATSPCore.Meter.EncodableIn.pair
#print axioms ATSPCore.Meter.EncodableIn.via
#print axioms ATSPCore.Meter.arithmetic_size
#print axioms ATSPCore.Meter.test_size
#print axioms ATSPCore.Meter.program_size

#print axioms ATSPCore.Meter.fall_pos
#print axioms ATSPCore.Meter.direct_rate
#print axioms ATSPCore.Meter.fallback_ok

#print axioms ATSPCore.Meter.Poly.net
#print axioms ATSPCore.Meter.Poly.arithmetic
#print axioms ATSPCore.Meter.Poly.program
#print axioms ATSPCore.Meter.Poly.log
#print axioms ATSPCore.Meter.Poly.backup

#print axioms ATSPCore.Meter.polynomial
#print axioms ATSPCore.Meter.input_majorizes
#print axioms ATSPCore.Meter.budget_large

#print axioms ATSPCore.Meter.allowance_ok
#print axioms ATSPCore.Meter.priced
#print axioms ATSPCore.Meter.large_run

#print axioms ATSPCore.Meter.plain_run
#print axioms ATSPCore.Meter.overlay_run
#print axioms ATSPCore.Meter.structured_time

#print axioms ATSPCore.Meter.load_le
#print axioms ATSPCore.Meter.ticks_rate
#print axioms ATSPCore.Meter.five_rates

#print axioms ATSPCore.Meter.shift_ok
#print axioms ATSPCore.Meter.binary_ok
#print axioms ATSPCore.Meter.scan_ok
#print axioms ATSPCore.Meter.decode_ok

#print axioms ATSPCore.Meter.Pick.want
#print axioms ATSPCore.Meter.Pick.possible
#print axioms ATSPCore.Meter.Pick.grow
#print axioms ATSPCore.Meter.Pick.decrease
#print axioms ATSPCore.Meter.Pick.one_step

#print axioms ATSPCore.Meter.encoded_generated
#print axioms ATSPCore.Meter.encoded_search

#print axioms ATSPCore.Meter.scale_pos
#print axioms ATSPCore.Meter.dispatch_ok

#print axioms ATSPCore.Emit.out_count
#print axioms ATSPCore.Emit.in_count
#print axioms ATSPCore.Emit.wired
#print axioms ATSPCore.Emit.wiring_length

#print axioms ATSPCore.Meter.pad_digit
#print axioms ATSPCore.Meter.magnitude
#print axioms ATSPCore.Meter.prepared_data
#print axioms ATSPCore.Meter.prepared_prices

#print axioms ATSPCore.Meter.prepare_ok
#print axioms ATSPCore.Meter.dispatch_bits

#print axioms ATSPCore.Meter.generated_detector
#print axioms ATSPCore.Meter.detector
#print axioms ATSPCore.Meter.revector
#print axioms ATSPCore.Meter.overlay_ok

#print axioms ATSPCore.Meter.recover_ok

#print axioms ATSPCore.Meter.EncodableIn.pad
#print axioms ATSPCore.Meter.EncodableIn.array
#print axioms ATSPCore.Meter.monotone_gates
#print axioms ATSPCore.Meter.family_size
#print axioms ATSPCore.Meter.adapter_size
#print axioms ATSPCore.Meter.all_code

#print axioms ATSPCore.Meter.Poly.checks
#print axioms ATSPCore.Meter.Poly.engine
#print axioms ATSPCore.Meter.Poly.spare
#print axioms ATSPCore.Meter.recovery_poly
#print axioms ATSPCore.Meter.peak_poly

#print axioms ATSPCore.Meter.continuation

#print axioms ATSPCore.Meter.full_recovery

#print axioms ATSPCore.Tape.Signed.fits_aux
#print axioms ATSPCore.Tape.Signed.bounded
#print axioms ATSPCore.Tape.Signed.digit_cons
#print axioms ATSPCore.Tape.Signed.correct
#print axioms ATSPCore.Tape.Signed.represent
#print axioms ATSPCore.Tape.field_correct

#print axioms ATSPCore.Tape.payload_ok
#print axioms ATSPCore.Tape.read_ok
#print axioms ATSPCore.Tape.field_length
#print axioms ATSPCore.Tape.size_lower
#print axioms ATSPCore.Tape.parse_ok
#print axioms ATSPCore.Tape.parse_all

#print axioms ATSPCore.Tape.seek_ok
#print axioms ATSPCore.Tape.project_ok
#print axioms ATSPCore.Tape.scan_ok

#print axioms ATSPCore.Tape.query_bound
#print axioms ATSPCore.Tape.key_count
#print axioms ATSPCore.Tape.input_size
#print axioms ATSPCore.Tape.Table.exception_fit

#print axioms ATSPCore.Tape.stream_length
#print axioms ATSPCore.Tape.field_size
#print axioms ATSPCore.Tape.serial_length
#print axioms ATSPCore.Tape.input_length

#print axioms ATSPCore.Tape.fill_ok
#print axioms ATSPCore.Tape.project_port
#print axioms ATSPCore.Tape.collect_ok

#print axioms ATSPCore.Tape.frontend_poly
#print axioms ATSPCore.Tape.polynomial
#print axioms ATSPCore.Tape.tape_code

#print axioms ATSPCore.Tape.load_ok
#print axioms ATSPCore.Tape.joined
#print axioms ATSPCore.Tape.seq_result
#print axioms ATSPCore.Tape.use_job
#print axioms ATSPCore.Tape.transfer

#print axioms ATSPCore.Tape.plain_rep
#print axioms ATSPCore.Tape.cost
#print axioms ATSPCore.Tape.plain_time
#print axioms ATSPCore.Tape.overlay_time

#print axioms ATSPCore.Tape.recovery

#print axioms ATSPCore.Circuit.Makes.compiled
#print axioms ATSPCore.Circuit.vector_iff
#print axioms ATSPCore.Circuit.oracle_run
#print axioms ATSPCore.Circuit.oracle_size
#print axioms ATSPCore.Circuit.oracle_implements
#print axioms ATSPCore.Chip.match_size
#print axioms ATSPCore.Chip.match_program
#print axioms ATSPCore.Guard.guard_program

#print axioms ATSPCore.Cells.Runs.det
#print axioms ATSPCore.Cells.Cmd.Into.writes
#print axioms ATSPCore.Cells.Cmd.Into.mono
#print axioms ATSPCore.Cells.not_mem_of_into
#print axioms ATSPCore.Cells.Runs.frame
#print axioms ATSPCore.Cells.Runs.exit_of
#print axioms ATSPCore.Cells.each_nil
#print axioms ATSPCore.Cells.each_cons
#print axioms ATSPCore.Cells.into_each
#print axioms ATSPCore.Cells.into_put
#print axioms ATSPCore.Cells.into_copy
#print axioms ATSPCore.Cells.size_each
#print axioms ATSPCore.Cells.size_each_gate
#print axioms ATSPCore.Cells.size_each_pair
#print axioms ATSPCore.Cells.Cmd.Uses.mono
#print axioms ATSPCore.Cells.uses_each
#print axioms ATSPCore.Cells.Cmd.Uses.cells
#print axioms ATSPCore.Cells.uses_cells
#print axioms ATSPCore.Cells.mem_writes_each
#print axioms ATSPCore.Cells.mem_cells_each
#print axioms ATSPCore.Cells.each_gates
#print axioms ATSPCore.Cells.any_eq_of
#print axioms ATSPCore.Cells.each_or
#print axioms ATSPCore.Cells.Runs.cast
#print axioms ATSPCore.Cells.run_put
#print axioms ATSPCore.Cells.run_copy
#print axioms ATSPCore.Cells.run_orInto
#print axioms ATSPCore.Cells.into_orInto
#print axioms ATSPCore.Cells.mem_writes_orInto
#print axioms ATSPCore.Cells.firstMark_seen
#print axioms ATSPCore.Cells.firstMark_head
#print axioms ATSPCore.Cells.each_first
#print axioms ATSPCore.Cells.size_tape
#print axioms ATSPCore.Cells.into_tape
#print axioms ATSPCore.Cells.into_net
#print axioms ATSPCore.Cells.uses_pin
#print axioms ATSPCore.Cells.uses_tape
#print axioms ATSPCore.Cells.uses_net
#print axioms ATSPCore.Cells.pin_cases
#print axioms ATSPCore.Cells.mem_writes_tape
#print axioms ATSPCore.Cells.mem_writes_net
#print axioms ATSPCore.Cells.tape_run
#print axioms ATSPCore.Cells.net_run
#print axioms ATSPCore.Cells.scratch_succ
#print axioms ATSPCore.Cells.level_into
#print axioms ATSPCore.Cells.Reports.of_eq
#print axioms ATSPCore.Cells.answer_of
#print axioms ATSPCore.Cells.any_mem
#print axioms ATSPCore.Cells.any_onehot
#print axioms ATSPCore.Cells.run_go
#print axioms ATSPCore.Cells.node_eval
#print axioms ATSPCore.Cells.step_sim
#print axioms ATSPCore.Cells.scan_sim
#print axioms ATSPCore.Cells.node_sim
#print axioms ATSPCore.Cells.level_sim
#print axioms ATSPCore.Cells.search_sim
#print axioms ATSPCore.Cells.level_code
#print axioms ATSPCore.Cells.search_code
#print axioms ATSPCore.Cells.allowed_succ
#print axioms ATSPCore.Cells.level_uses
#print axioms ATSPCore.Cells.mem_room
#print axioms ATSPCore.Cells.card_room
#print axioms ATSPCore.Cells.search_room
#print axioms ATSPCore.Cells.cell_search_run
#print axioms ATSPCore.Cells.cell_recognition
#print axioms ATSPCore.Cells.size_rename
#print axioms ATSPCore.Cells.uses_rename
#print axioms ATSPCore.Cells.into_rename
#print axioms ATSPCore.Cells.cells_rename
#print axioms ATSPCore.Cells.Runs.rename
#print axioms ATSPCore.Cells.size_shiftAt
#print axioms ATSPCore.Cells.size_shiftDown
#print axioms ATSPCore.Cells.size_binary
#print axioms ATSPCore.Cells.size_pick
#print axioms ATSPCore.Cells.uses_shiftAt
#print axioms ATSPCore.Cells.uses_shiftDown
#print axioms ATSPCore.Cells.uses_binary
#print axioms ATSPCore.Cells.uses_pick
#print axioms ATSPCore.Cells.shift_value
#print axioms ATSPCore.Cells.shiftAt_run
#print axioms ATSPCore.Cells.shiftDown_run
#print axioms ATSPCore.Cells.clear_run
#print axioms ATSPCore.Cells.binary_run
#print axioms ATSPCore.Cells.pick_run
#print axioms ATSPCore.Cells.inl_injective
#print axioms ATSPCore.Cells.depth_lane
#print axioms ATSPCore.Cells.budget_lane
#print axioms ATSPCore.Cells.search_into
#print axioms ATSPCore.Cells.select_run
#print axioms ATSPCore.Cells.handoff_run
#print axioms ATSPCore.Cells.front_run
#print axioms ATSPCore.Cells.size_net
#print axioms ATSPCore.Cells.allowed_mono
#print axioms ATSPCore.Cells.card_aux
#print axioms ATSPCore.Cells.mem_frontRoom
#print axioms ATSPCore.Cells.card_frontRoom
#print axioms ATSPCore.Cells.searchAt_size
#print axioms ATSPCore.Cells.searchAt_uses
#print axioms ATSPCore.Cells.front_code
#print axioms ATSPCore.Cells.front_room
#print axioms ATSPCore.Cells.cell_front
#print axioms ATSPCore.Cells.mem_lanes
#print axioms ATSPCore.Cells.lanes_nodup
#print axioms ATSPCore.Cells.lanes_length
#print axioms ATSPCore.Cells.packed_none
#print axioms ATSPCore.Cells.size_unit
#print axioms ATSPCore.Cells.size_copyScalar
#print axioms ATSPCore.Cells.size_clearScalar
#print axioms ATSPCore.Cells.uses_unit
#print axioms ATSPCore.Cells.uses_copyScalar
#print axioms ATSPCore.Cells.uses_clearScalar
#print axioms ATSPCore.Cells.mem_writes_unit
#print axioms ATSPCore.Cells.unit_run
#print axioms ATSPCore.Cells.copyScalar_run
#print axioms ATSPCore.Cells.clearScalar_run
#print axioms ATSPCore.Cells.loop_passes
#print axioms ATSPCore.Cells.digits_congr
#print axioms ATSPCore.Cells.places_congr
#print axioms ATSPCore.Cells.digits_none
#print axioms ATSPCore.Cells.digits_lt
#print axioms ATSPCore.Cells.digits_inj
#print axioms ATSPCore.Cells.places_eq_card
#print axioms ATSPCore.Cells.tick_out
#print axioms ATSPCore.Cells.tick_off
#print axioms ATSPCore.Cells.tick_spec
#print axioms ATSPCore.Cells.visit_sub
#print axioms ATSPCore.Cells.visit_digits
#print axioms ATSPCore.Cells.visit_carry
#print axioms ATSPCore.Cells.visit_cover
#print axioms ATSPCore.Cells.visit_inj
#print axioms ATSPCore.Cells.pow_le_central
#print axioms ATSPCore.Cells.size_tick
#print axioms ATSPCore.Cells.size_bumpDown
#print axioms ATSPCore.Cells.size_count
#print axioms ATSPCore.Cells.size_half
#print axioms ATSPCore.Cells.uses_tick
#print axioms ATSPCore.Cells.uses_bumpDown
#print axioms ATSPCore.Cells.uses_count
#print axioms ATSPCore.Cells.uses_half
#print axioms ATSPCore.Cells.tickStep_run
#print axioms ATSPCore.Cells.ticks_run
#print axioms ATSPCore.Cells.tick_run
#print axioms ATSPCore.Cells.bump_value
#print axioms ATSPCore.Cells.bumpAt_run
#print axioms ATSPCore.Cells.bumpDown_run
#print axioms ATSPCore.Cells.bumps_run
#print axioms ATSPCore.Cells.count_run
#print axioms ATSPCore.Cells.all_eq_of
#print axioms ATSPCore.Cells.each_all
#print axioms ATSPCore.Cells.half_iff
#print axioms ATSPCore.Cells.half_run
#print axioms ATSPCore.Cells.size_orPairs
#print axioms ATSPCore.Cells.uses_orPairs
#print axioms ATSPCore.Cells.any_pick
#print axioms ATSPCore.Cells.orPairs_run
#print axioms ATSPCore.Cells.each_set
#print axioms ATSPCore.Cells.copy_row
#print axioms ATSPCore.Cells.gate_row
#print axioms ATSPCore.Cells.put_row
#print axioms ATSPCore.Cells.low_succ
#print axioms ATSPCore.Cells.Tabled.keep
#print axioms ATSPCore.Cells.Tabled.keep'
#print axioms ATSPCore.Cells.Args.keep
#print axioms ATSPCore.Cells.fetch_run
#print axioms ATSPCore.Cells.better_safe
#print axioms ATSPCore.Cells.price_safe
#print axioms ATSPCore.Cells.solve_safe
#print axioms ATSPCore.Cells.le_scan
#print axioms ATSPCore.Cells.packed_lit
#print axioms ATSPCore.Cells.unit_wiring
#print axioms ATSPCore.Cells.min_run
#print axioms ATSPCore.Cells.leaf_fold
#print axioms ATSPCore.Cells.leaf_run
#print axioms ATSPCore.Cells.midW_of_low
#print axioms ATSPCore.Cells.midW_of_arg
#print axioms ATSPCore.Cells.first_run
#print axioms ATSPCore.Cells.left_run
#print axioms ATSPCore.Cells.right_run
#print axioms ATSPCore.Cells.mid_step
#print axioms ATSPCore.Cells.le_fold
#print axioms ATSPCore.Cells.fold_safe
#print axioms ATSPCore.Cells.mid_loop
#print axioms ATSPCore.Cells.passW_of_mid
#print axioms ATSPCore.Cells.low_of_pass
#print axioms ATSPCore.Cells.mem_pick
#print axioms ATSPCore.Cells.pick_sub
#print axioms ATSPCore.Cells.toFinset_items
#print axioms ATSPCore.Cells.places_mask
#print axioms ATSPCore.Cells.acc_safe
#print axioms ATSPCore.Cells.le_acc
#print axioms ATSPCore.Cells.acc_solve
#print axioms ATSPCore.Cells.subset_pass
#print axioms ATSPCore.Cells.node_word
#print axioms ATSPCore.Cells.eval_sim
#print axioms ATSPCore.Cells.size_fetch
#print axioms ATSPCore.Cells.size_leaf
#print axioms ATSPCore.Cells.size_midStep
#print axioms ATSPCore.Cells.size_node
#print axioms ATSPCore.Cells.size_eval
#print axioms ATSPCore.Cells.cell_time
#print axioms ATSPCore.Cells.cell_time_pow
#print axioms ATSPCore.Cells.uses_fetch
#print axioms ATSPCore.Cells.uses_min
#print axioms ATSPCore.Cells.uses_leaf
#print axioms ATSPCore.Cells.uses_node
#print axioms ATSPCore.Cells.uses_eval
#print axioms ATSPCore.Cells.length_wordList
#print axioms ATSPCore.Cells.mem_wordList
#print axioms ATSPCore.Cells.eval_room
#print axioms ATSPCore.Fallback.hop_some
#print axioms ATSPCore.Fallback.hop_last
#print axioms ATSPCore.Fallback.end_run
#print axioms ATSPCore.Fallback.run_hop
#print axioms ATSPCore.Fallback.cut_sinks
#print axioms ATSPCore.Fallback.cut_letters
#print axioms ATSPCore.Fallback.hop_feasible
#print axioms ATSPCore.Fallback.erase_card_le
#print axioms ATSPCore.Fallback.path_hop
#print axioms ATSPCore.Fallback.hopSolve_eq
#print axioms ATSPCore.Fallback.hop_minimum
#print axioms ATSPCore.Fallback.minimum_unique
#print axioms ATSPCore.Cells.length_tableItems
#print axioms ATSPCore.Cells.Priced.keep
#print axioms ATSPCore.Cells.Primed.keep
#print axioms ATSPCore.Cells.lane_value
#print axioms ATSPCore.Cells.table_run
#print axioms ATSPCore.Cells.close_run
#print axioms ATSPCore.Cells.args_run
#print axioms ATSPCore.Cells.erase_le
#print axioms ATSPCore.Cells.hop_bound
#print axioms ATSPCore.Cells.closed_safe
#print axioms ATSPCore.Cells.guess_run
#print axioms ATSPCore.Cells.guesses_run
#print axioms ATSPCore.Cells.fall_run
#print axioms ATSPCore.Cells.fall_optimum
#print axioms ATSPCore.Cells.fall_time_pow
#print axioms ATSPCore.Cells.fall_width
#print axioms ATSPCore.Cells.size_close
#print axioms ATSPCore.Cells.size_guess
#print axioms ATSPCore.Cells.fall_code
#print axioms ATSPCore.Cells.uses_fall
#print axioms ATSPCore.Cells.mem_fallList
#print axioms ATSPCore.Cells.length_fallList
#print axioms ATSPCore.Cells.fall_room
#print axioms ATSPCore.Cells.fallAt_injective
#print axioms ATSPCore.Cells.packed_zero
#print axioms ATSPCore.Cells.continue_run
#print axioms ATSPCore.Cells.recover_run
#print axioms ATSPCore.Cells.continue_code
#print axioms ATSPCore.Cells.recover_code
#print axioms ATSPCore.Cells.card_selection
#print axioms ATSPCore.Cells.continue_uses
#print axioms ATSPCore.Cells.recover_room
#print axioms ATSPCore.Cells.cell_recover

#print axioms ATSPCore.Typed.clear_of_oneSided
#print axioms ATSPCore.Typed.single
#print axioms ATSPCore.Typed.oneSided_of_clear
#print axioms ATSPCore.Typed.oneSided_iff
#print axioms ATSPCore.Typed.oneSided_congr
#print axioms ATSPCore.Typed.oneSided_mono
#print axioms ATSPCore.Typed.clear_empty
#print axioms ATSPCore.Typed.clear_mono
#print axioms ATSPCore.Typed.witness_card
#print axioms ATSPCore.Typed.witness_nonempty
#print axioms ATSPCore.Typed.clear_iff
#print axioms ATSPCore.Typed.violation_card
#print axioms ATSPCore.Typed.violation_spec
#print axioms ATSPCore.Typed.failure
#print axioms ATSPCore.Typed.success
#print axioms ATSPCore.Typed.fixed_nodes
#print axioms ATSPCore.Typed.Core.mono
#print axioms ATSPCore.Typed.protoOf_some
#print axioms ATSPCore.Typed.conflict_card
#print axioms ATSPCore.Typed.miss_spec
#print axioms ATSPCore.Typed.conflict_spec
#print axioms ATSPCore.Typed.core_of_consistent
#print axioms ATSPCore.Typed.reps_spec
#print axioms ATSPCore.Typed.pairSet_card
#print axioms ATSPCore.Typed.consistent_of_core
#print axioms ATSPCore.Typed.guess_found
#print axioms ATSPCore.Typed.guess_rejected
#print axioms ATSPCore.Typed.small_iff
#print axioms ATSPCore.Typed.small_found
#print axioms ATSPCore.Typed.small_rejected
#print axioms ATSPCore.Typed.core_success
#print axioms ATSPCore.Typed.core_failure
#print axioms ATSPCore.Typed.card_guess
#print axioms ATSPCore.Typed.guess_count
#print axioms ATSPCore.Typed.recognition_calls
#print axioms ATSPCore.Typed.eight_types
#print axioms ATSPCore.Typed.portNet_factors
#print axioms ATSPCore.Typed.fixedNet_factors
#print axioms ATSPCore.Typed.coreNet_factors
#print axioms ATSPCore.Typed.recoverFixed_spec
#print axioms ATSPCore.Typed.recoverCore_spec
#print axioms ATSPCore.Typed.core_composition
#print axioms ATSPCore.Typed.eight_type_rates
#print axioms ATSPCore.specialSum_mono
#print axioms ATSPCore.special_bound
#print axioms ATSPCore.special_zero90
#print axioms ATSPCore.special_two90
#print axioms ATSPCore.special_eight90
#print axioms ATSPCore.special_rectangular
#print axioms ATSPCore.special_rectangular_half
#print axioms ATSPCore.profiles_card
#print axioms ATSPCore.restrictedOverhead_le
#print axioms ATSPCore.restricted_absorb
#print axioms ATSPCore.restricted_rate
#print axioms ATSPCore.restricted_zero90_slack
#print axioms ATSPCore.restricted_two90_slack
#print axioms ATSPCore.restricted_eight90_slack
#print axioms ATSPCore.Circuit.fits_sub_pairs
#print axioms ATSPCore.Circuit.fits_sub_triples
#print axioms ATSPCore.Circuit.noRect_iff
#print axioms ATSPCore.Circuit.noTri_iff
#print axioms ATSPCore.Circuit.typed_size
#print axioms ATSPCore.Circuit.typed_run
#print axioms ATSPCore.Circuit.typed_serves
#print axioms ATSPCore.Meter.Poly.typed
#print axioms ATSPCore.Meter.Poly.typed_poly
#print axioms ATSPCore.Circuit.clear_obstructions
#print axioms ATSPCore.Circuit.typed_obstructions
#print axioms ATSPCore.Circuit.typed_card
#print axioms ATSPCore.Circuit.typed_recognition
#print axioms ATSPCore.Circuit.typed_agrees
#print axioms ATSPCore.Circuit.cell_typed
#print axioms ATSPCore.Typed.consistent_empty
#print axioms ATSPCore.Typed.consistent_mono
#print axioms ATSPCore.Circuit.protoAt_eq
#print axioms ATSPCore.Circuit.proto_eq
#print axioms ATSPCore.Circuit.shiftAt_eq
#print axioms ATSPCore.Circuit.agreesAt_iff
#print axioms ATSPCore.Circuit.proto_fits
#print axioms ATSPCore.Circuit.shift_fits
#print axioms ATSPCore.Circuit.agree_fits
#print axioms ATSPCore.Circuit.proto_first
#print axioms ATSPCore.Circuit.proto_second
#print axioms ATSPCore.Circuit.guess_size
#print axioms ATSPCore.Circuit.guess_run
#print axioms ATSPCore.Circuit.guess_serves
#print axioms ATSPCore.Meter.Poly.sel
#print axioms ATSPCore.Meter.Poly.sub
#print axioms ATSPCore.Meter.Poly.mux
#print axioms ATSPCore.Meter.Poly.guess
#print axioms ATSPCore.Meter.Poly.guess_poly
#print axioms ATSPCore.Circuit.guess_obstructions
#print axioms ATSPCore.Circuit.guess_card
#print axioms ATSPCore.Circuit.guess_recognition
#print axioms ATSPCore.Circuit.guess_agrees
#print axioms ATSPCore.Circuit.cell_guess
#print axioms ATSPCore.Circuit.GuessSlot.card
#print axioms ATSPCore.Build.Constructed.fifth
#print axioms ATSPCore.Build.plus_size
#print axioms ATSPCore.Build.least_size
#print axioms ATSPCore.Build.constructed_plus
#print axioms ATSPCore.Build.constructed_least
#print axioms ATSPCore.Build.constructed_arithmetic
#print axioms ATSPCore.Build.card_port
#print axioms ATSPCore.Build.card_out
#print axioms ATSPCore.Build.constructed_step
#print axioms ATSPCore.Build.constructed_guess
#print axioms ATSPCore.Build.card_guessPin
#print axioms ATSPCore.Circuit.GuessSlot.card
#print axioms ATSPCore.Build.Constructed.fifth
#print axioms ATSPCore.Build.plus_size
#print axioms ATSPCore.Build.least_size
#print axioms ATSPCore.Build.constructed_plus
#print axioms ATSPCore.Build.constructed_least
#print axioms ATSPCore.Build.constructed_arithmetic
#print axioms ATSPCore.Build.card_port
#print axioms ATSPCore.Build.card_out
#print axioms ATSPCore.Build.constructed_step
#print axioms ATSPCore.Build.constructed_guess
#print axioms ATSPCore.Build.card_guessPin
#print axioms ATSPCore.Cells.Cmd.top_each
#print axioms ATSPCore.Cells.Cmd.top_each_gate
#print axioms ATSPCore.Cells.Cmd.top_tape
#print axioms ATSPCore.Cells.Cmd.top_net
#print axioms ATSPCore.Cells.Cmd.top_rename
#print axioms ATSPCore.Cells.Cmd.top_andLits
#print axioms ATSPCore.Cells.Cmd.top_orInto
#print axioms ATSPCore.Cells.Cmd.top_each_flat
#print axioms ATSPCore.Cells.Cmd.Flat.top
#print axioms ATSPCore.Cells.Cmd.Flat.put
#print axioms ATSPCore.Cells.Cmd.Flat.copy
#print axioms ATSPCore.Cells.Cmd.Flat.each
#print axioms ATSPCore.Cells.Cmd.Flat.orInto
#print axioms ATSPCore.Cells.Cmd.Flat.andLits
#print axioms ATSPCore.Cells.Cmd.Flat.tape
#print axioms ATSPCore.Cells.Cmd.Flat.net
#print axioms ATSPCore.Cells.Cmd.Flat.rename
#print axioms ATSPCore.Cells.Level.run_top
#print axioms ATSPCore.Build.Node.cellAt_nop
#print axioms ATSPCore.Build.Node.cellAt_seqN
#print axioms ATSPCore.Build.Node.cellAt_gate_first
#print axioms ATSPCore.Build.Node.cellAt_gate_second
#print axioms ATSPCore.Build.Node.cellAt_gate_third
#print axioms ATSPCore.Build.Node.cellAt_testN_first
#print axioms ATSPCore.Build.Node.cellAt_testN_other
#print axioms ATSPCore.Build.Node.cellAt_loopN_first
#print axioms ATSPCore.Build.Node.cellAt_loopN_other
#print axioms ATSPCore.Build.nodes_length
#print axioms ATSPCore.Build.nodes_top
#print axioms ATSPCore.Build.nodes_cells
#print axioms ATSPCore.Build.rebuild_nodes
#print axioms ATSPCore.Build.nodes_inj
#print axioms ATSPCore.Build.nodeBits_code
#print axioms ATSPCore.Build.line_set
#print axioms ATSPCore.Build.line_eq
#print axioms ATSPCore.Build.nodeBits_inj
#print axioms ATSPCore.Build.treeImage_slot
#print axioms ATSPCore.Build.treeBlueprint_slot
#print axioms ATSPCore.Build.treeImage_free
#print axioms ATSPCore.Build.treeBlueprint_free
#print axioms ATSPCore.Build.image_unique
#print axioms ATSPCore.Build.cellNumber_some
#print axioms ATSPCore.Build.cellNumber_none
#print axioms ATSPCore.Build.idxValue_bits
#print axioms ATSPCore.Build.idxValue_congr
#print axioms ATSPCore.Build.idxLine_run
#print axioms ATSPCore.Build.treeAtomValue_congr
#print axioms ATSPCore.Build.treeAtom_run
#print axioms ATSPCore.Build.treeAtom_block
#print axioms ATSPCore.Build.size_treeAtomCmd
#print axioms ATSPCore.Build.uses_treeAtomCmd
#print axioms ATSPCore.Build.treeAtomValue_node
#print axioms ATSPCore.Build.treeAtomValue_free
#print axioms ATSPCore.Build.treeEmitCmd_run
#print axioms ATSPCore.Build.cell_tree
#print axioms ATSPCore.Build.treeEmitter_cells
#print axioms ATSPCore.Build.tree_count
#print axioms ATSPCore.Build.treeEmitter_code
#print axioms ATSPCore.Build.treeTime_le
#print axioms ATSPCore.Build.lineCell_mem
#print axioms ATSPCore.Build.lineCell_surj
#print axioms ATSPCore.Build.lineCell_injective
#print axioms ATSPCore.Build.cellIndex_pos
#print axioms ATSPCore.Build.cellIndex_lt
#print axioms ATSPCore.Build.cellIndex_injective
#print axioms ATSPCore.Build.tree_constructed_of_size
#print axioms ATSPCore.Build.tree_constructed_unique
#print axioms ATSPCore.Build.TreeConstructed.fifth
#print axioms ATSPCore.Cells.Cmd.Flat.clearRow
#print axioms ATSPCore.Cells.Cmd.Flat.shift
#print axioms ATSPCore.Cells.Cmd.Flat.shiftDown
#print axioms ATSPCore.Cells.Cmd.Flat.binaryCmd
#print axioms ATSPCore.Cells.Cmd.top_pickCmd
#print axioms ATSPCore.Cells.Cmd.Flat.orPairs
#print axioms ATSPCore.Cells.Cmd.Flat.unitCmd
#print axioms ATSPCore.Cells.Cmd.Flat.copyScalar
#print axioms ATSPCore.Cells.Cmd.Flat.clearScalar
#print axioms ATSPCore.Cells.Cmd.Flat.tickStep
#print axioms ATSPCore.Cells.Cmd.Flat.tickCmd
#print axioms ATSPCore.Cells.Cmd.Flat.bump
#print axioms ATSPCore.Cells.Cmd.Flat.bumpDown
#print axioms ATSPCore.Cells.Cmd.Flat.countCmd
#print axioms ATSPCore.Cells.Cmd.Flat.halfCmd
#print axioms ATSPCore.Build.top_le_pow
#print axioms ATSPCore.Build.guess_top_bound
#print axioms ATSPCore.Build.eval_top_le
#print axioms ATSPCore.Build.search_size
#print axioms ATSPCore.Build.eval_size
#print axioms ATSPCore.Build.fireAt_top
#print axioms ATSPCore.Build.reportAt_top
#print axioms ATSPCore.Build.goAt_top
#print axioms ATSPCore.Build.pickAt_top
#print axioms ATSPCore.Build.stepAt_top
#print axioms ATSPCore.Build.scanAt_top
#print axioms ATSPCore.Build.nodeAt_top
#print axioms ATSPCore.Build.levelAt_top
#print axioms ATSPCore.Build.search_top
#print axioms ATSPCore.Build.searchAt_top
#print axioms ATSPCore.Build.selectCmd_top
#print axioms ATSPCore.Build.detectCmd_top
#print axioms ATSPCore.Build.wireCmd_top
#print axioms ATSPCore.Build.front_top
#print axioms ATSPCore.Build.fetch_top
#print axioms ATSPCore.Build.min_top
#print axioms ATSPCore.Build.leaf_top
#print axioms ATSPCore.Build.first_top
#print axioms ATSPCore.Build.left_top
#print axioms ATSPCore.Build.right_top
#print axioms ATSPCore.Build.midStep_top
#print axioms ATSPCore.Build.midLoop_top
#print axioms ATSPCore.Build.subsetStep_top
#print axioms ATSPCore.Build.node_top
#print axioms ATSPCore.Build.eval_top
#print axioms ATSPCore.Build.table_top
#print axioms ATSPCore.Build.close_top
#print axioms ATSPCore.Build.args_top
#print axioms ATSPCore.Build.fallUnit_top
#print axioms ATSPCore.Build.guess_top
#print axioms ATSPCore.Build.fall_top
#print axioms ATSPCore.Build.tally_top
#print axioms ATSPCore.Build.flag_top
#print axioms ATSPCore.Build.fallFirst_top
#print axioms ATSPCore.Build.continue_top
#print axioms ATSPCore.Build.recover_top
#print axioms ATSPCore.Build.guessSearchAt_top
#print axioms ATSPCore.Build.typeLevels_top
#print axioms ATSPCore.Build.secondRun_top
#print axioms ATSPCore.Build.guessSearchCmd_top
#print axioms ATSPCore.Build.smallBody_top
#print axioms ATSPCore.Build.smallLevels_top
#print axioms ATSPCore.Build.smallSearchCmd_top
#print axioms ATSPCore.Build.laidOut_search
#print axioms ATSPCore.Build.laidOut_front
#print axioms ATSPCore.Build.laidOut_eval
#print axioms ATSPCore.Build.laidOut_fall
#print axioms ATSPCore.Build.laidOut_recover
#print axioms ATSPCore.Build.laidOut_guessSearch
#print axioms ATSPCore.Build.laidOut_smallSearch
#print axioms ATSPCore.Build.LaidOut.time
#print axioms ATSPCore.Build.LaidOut.unique
#print axioms ATSPCore.Build.card_room_union
#print axioms ATSPCore.Build.laidOut_room
#print axioms ATSPCore.Build.card_searchInputs
#print axioms ATSPCore.Build.card_frontInputs
#print axioms ATSPCore.Build.card_evalInputs
#print axioms ATSPCore.Build.card_fallInputs
#print axioms ATSPCore.Build.card_recoverInputs
#print axioms ATSPCore.Build.card_guessInputs
#print axioms ATSPCore.Build.card_smallInputs
#print axioms ATSPCore.Build.mem_cells_congr
#print axioms ATSPCore.Build.mem_biUnion_inst
#print axioms ATSPCore.Build.search_outside
#print axioms ATSPCore.Build.front_uses
#print axioms ATSPCore.Build.mem_frontInputs
#print axioms ATSPCore.Build.found_mem
#print axioms ATSPCore.Build.front_outside
#print axioms ATSPCore.Build.eval_outside
#print axioms ATSPCore.Build.fall_outside
#print axioms ATSPCore.Build.mem_recoverInputs
#print axioms ATSPCore.Build.price_recoverInput
#print axioms ATSPCore.Build.recover_outside
#print axioms ATSPCore.Build.guess_outside
#print axioms ATSPCore.Build.small_outside

#print axioms ATSPCore.Cells.Cmd.rename_rename
#print axioms ATSPCore.Cells.rename_each
#print axioms ATSPCore.Cells.SCmd.Binds.mono
#print axioms ATSPCore.Cells.SCmd.binds_of_uses
#print axioms ATSPCore.Cells.SCmd.uses_of_inline
#print axioms ATSPCore.Cells.SCmd.rename_ofCmd
#print axioms ATSPCore.Cells.SCmd.inline_rename
#print axioms ATSPCore.Cells.SCmd.enc_rename
#print axioms ATSPCore.Cells.SCmd.calls_rename
#print axioms ATSPCore.Cells.SCmd.binds_rename
#print axioms ATSPCore.Cells.SCmd.binds_ofCmd
#print axioms ATSPCore.Cells.SCmd.inline_levelRun
#print axioms ATSPCore.Cells.SCmd.calls_levelRun
#print axioms ATSPCore.Cells.SCmd.binds_levelRun
#print axioms ATSPCore.Cells.SCmd.size_enc_levelRun
#print axioms ATSPCore.Cells.guessAt_share
#print axioms ATSPCore.Cells.typeLevels_share
#print axioms ATSPCore.Cells.share_guess
#print axioms ATSPCore.Cells.typeLevelsS_size
#print axioms ATSPCore.Cells.shareGuess_size
#print axioms ATSPCore.Cells.typeLevelsS_binds
#print axioms ATSPCore.Cells.shareGuess_binds
#print axioms ATSPCore.Build.shareGuess_outside
#print axioms ATSPCore.Build.guessBody_outside
#print axioms ATSPCore.Build.sLaidOut_guess
#print axioms ATSPCore.Build.share_guess_unique
#print axioms ATSPCore.Cells.pickCmd_congr
#print axioms ATSPCore.Cells.SCmd.inline_reindex
#print axioms ATSPCore.Cells.SCmd.enc_reindex
#print axioms ATSPCore.Cells.SCmd.binds_reindex
#print axioms ATSPCore.Cells.SCmd.inline_pick
#print axioms ATSPCore.Cells.SCmd.enc_pick
#print axioms ATSPCore.Cells.SCmd.binds_pick
#print axioms ATSPCore.Cells.searchAt_share
#print axioms ATSPCore.Cells.select_share
#print axioms ATSPCore.Cells.share_front
#print axioms ATSPCore.Cells.searchAtS_size
#print axioms ATSPCore.Cells.shareFront_size
#print axioms ATSPCore.Cells.searchAtS_binds
#print axioms ATSPCore.Cells.shareFront_binds
#print axioms ATSPCore.Build.shareFront_outside
#print axioms ATSPCore.Build.frontBody_outside
#print axioms ATSPCore.Build.sLaidOut_front
#print axioms ATSPCore.Cells.Cmd.rename_self
#print axioms ATSPCore.Cells.compact_inline
#print axioms ATSPCore.Cells.compactCont_size
#print axioms ATSPCore.Cells.compact_size
#print axioms ATSPCore.Build.layout_of_nodes
#print axioms ATSPCore.Build.sLaidOut_compact
#print axioms ATSPCore.Cells.inline_unit
#print axioms ATSPCore.Cells.share_eval
#print axioms ATSPCore.Cells.SCmd.bodyNodes_ofCmd
#print axioms ATSPCore.Cells.eval_sites
#print axioms ATSPCore.Cells.mem_unitParams
#print axioms ATSPCore.Cells.unitParams_length
#print axioms ATSPCore.Cells.shareEval_size
#print axioms ATSPCore.Build.sLaidOut_eval
#print axioms ATSPCore.Cells.inline_fallOp
#print axioms ATSPCore.Cells.share_fall
#print axioms ATSPCore.Cells.share_first
#print axioms ATSPCore.Cells.Exec.sound
#print axioms ATSPCore.Cells.exec_iff
#print axioms ATSPCore.Cells.Exec.bound
#print axioms ATSPCore.Cells.leaf_implements
#print axioms ATSPCore.Cells.leaf_zero
#print axioms ATSPCore.Cells.Exec.det
#print axioms ATSPCore.Cells.leaf_unique
#print axioms ATSPCore.Cells.recovery_implements
#print axioms ATSPCore.Cells.direct_recovery
#print axioms ATSPCore.Cells.recovery_calls
#print axioms ATSPCore.Build.fold_value
#print axioms ATSPCore.Build.fold_slot
#print axioms ATSPCore.Build.foldBit_eq
#print axioms ATSPCore.Build.family_size
#print axioms ATSPCore.Build.family_uses
#print axioms ATSPCore.Build.family_run
#print axioms ATSPCore.Build.netBits_length
#print axioms ATSPCore.Build.netBits_unique
#print axioms ATSPCore.Build.unitBits_length
#print axioms ATSPCore.Build.unitWriter_run
#print axioms ATSPCore.Build.unit_cap
#print axioms ATSPCore.Build.unitWriter_size
#print axioms ATSPCore.Build.treeBits_length
#print axioms ATSPCore.Build.treeBits_unique
#print axioms ATSPCore.Build.command_run
#print axioms ATSPCore.Build.portBits_length
#print axioms ATSPCore.Build.rank_injection
#print axioms ATSPCore.Build.numbered_unique
#print axioms ATSPCore.Build.testBits_length
#print axioms ATSPCore.Build.test_cap
#print axioms ATSPCore.Build.testWriter_size
#print axioms ATSPCore.Build.testWriter_run
#print axioms ATSPCore.Build.foldGen_size
#print axioms ATSPCore.Build.foldGen_run
#print axioms ATSPCore.Build.template_nodes
#print axioms ATSPCore.Build.templateSource_ok
#print axioms ATSPCore.Build.templateGen_size
#print axioms ATSPCore.Build.templateGen_run
#print axioms ATSPCore.Build.template_top
#print axioms ATSPCore.Build.template_exact
#print axioms ATSPCore.Build.fetch_size
#print axioms ATSPCore.Build.fetch_run
#print axioms ATSPCore.Build.fetch_image
#print axioms ATSPCore.Build.fetch_node
#print axioms ATSPCore.Build.fetch_gate
#print axioms ATSPCore.Build.foldGen_uses
#print axioms ATSPCore.Build.fetch_uses
#print axioms ATSPCore.Cells.cell_direct_fallback
#print axioms ATSPCore.Cells.recovery_unique
#print axioms ATSPCore.Cells.nested_recovery
#print axioms ATSPCore.Cells.SCmd.calls_le_inline
#print axioms ATSPCore.Build.sLaidOut_first
#print axioms ATSPCore.Cells.fallFirst_size
#print axioms ATSPCore.Cells.fallback_optimizes
#print axioms ATSPCore.Cells.Cmd.card_cells_le_size_mul
#print axioms ATSPCore.Cells.cell_recover_fallback
#print axioms ATSPCore.Build.sLaidOut_recover_fallback
#print axioms ATSPCore.Cells.share_recover
#print axioms ATSPCore.Cells.shareRecover_size
#print axioms ATSPCore.Build.shareRecover_outside
#print axioms ATSPCore.Build.recoverBody_outside
#print axioms ATSPCore.Build.sLaidOut_recover
#print axioms ATSPCore.Cells.SCmd.inline_ofCmd
#print axioms ATSPCore.Cells.SCmd.bodyNodes_const
#print axioms ATSPCore.Cells.SCmd.calls_ofCmd
#print axioms ATSPCore.Cells.SCmd.enc_ofCmd
#print axioms ATSPCore.Cells.SCmd.callCode_inj
#print axioms ATSPCore.Cells.SCmd.enc_inj
#print axioms ATSPCore.Cells.SCmd.size_callCode
#print axioms ATSPCore.Cells.SCmd.size_enc
#print axioms ATSPCore.Cells.SCmd.top_enc
#print axioms ATSPCore.Cells.SCmd.uses_ofCmd
#print axioms ATSPCore.Cells.SCmd.uses_enc
#print axioms ATSPCore.Cells.rename_pinCell
#print axioms ATSPCore.Cells.rename_tapeCmd
#print axioms ATSPCore.Cells.rename_netCmd
#print axioms ATSPCore.Build.SLaidOut.assemble
#print axioms ATSPCore.Build.SLaidOut.unique
#print axioms ATSPCore.Cells.fire_share
#print axioms ATSPCore.Cells.level_share
#print axioms ATSPCore.Cells.share_search
#print axioms ATSPCore.Cells.calls_levelS
#print axioms ATSPCore.Cells.calls_shareSearch
#print axioms ATSPCore.Cells.searchBody_size
#print axioms ATSPCore.Cells.shareSearch_size
#print axioms ATSPCore.Cells.shareSearch_uses
#print axioms ATSPCore.Build.share_outside
#print axioms ATSPCore.Build.body_outside
#print axioms ATSPCore.Build.sLaidOut_search
#print axioms ATSPCore.Build.share_search_unique

#print axioms ATSPCore.Build.ranks_length
#print axioms ATSPCore.Build.ranks_take
#print axioms ATSPCore.Build.portBits_rank
#print axioms ATSPCore.Build.cutAt_le
#print axioms ATSPCore.Build.cutAt_spec
#print axioms ATSPCore.Build.prefixWriter_size
#print axioms ATSPCore.Build.prefixWriter_uses
#print axioms ATSPCore.Build.prefixWriter_run
#print axioms ATSPCore.Build.shiftOut_inj
#print axioms ATSPCore.Build.packWriter_size
#print axioms ATSPCore.Build.packWriter_uses
#print axioms ATSPCore.Build.packWriter_run
#print axioms ATSPCore.Build.packedTest_size
#print axioms ATSPCore.Build.packedTest_uses
#print axioms ATSPCore.Build.packedTest_run
#print axioms ATSPCore.Build.packedTest_unique
#print axioms ATSPCore.Build.slide_size
#print axioms ATSPCore.Build.slide_uses
#print axioms ATSPCore.Build.slide_run
#print axioms ATSPCore.Build.barrel_size
#print axioms ATSPCore.Build.barrel_uses
#print axioms ATSPCore.Build.barrel_run
#print axioms ATSPCore.Build.attach_size
#print axioms ATSPCore.Build.attach_uses
#print axioms ATSPCore.Build.attach_run
#print axioms ATSPCore.Build.attach_net
#print axioms ATSPCore.Build.test_records
#print axioms ATSPCore.Build.test_room
#print axioms ATSPCore.Build.slideTest_size
#print axioms ATSPCore.Build.slideTest_uses
#print axioms ATSPCore.Build.slideTest_run
#print axioms ATSPCore.Build.dimensions_bound
#print axioms ATSPCore.Build.dimensions_run
#print axioms ATSPCore.Build.candidateWriter_bound
#print axioms ATSPCore.Build.candidateWriter_run
#print axioms ATSPCore.Build.paired_run

open Lean

/-- The generated programs. Each must have compiled code. -/
def generatedPrograms : List Name :=
  [``ATSPCore.Circuit.arithmetic, ``ATSPCore.Guard.guardNet, ``ATSPCore.Chip.matchNet,
    ``ATSPCore.Circuit.oracleNet, ``ATSPCore.Meter.generatedBank, ``ATSPCore.Meter.detectNet,
    ``ATSPCore.Emit.wiring, ``ATSPCore.Meter.Pick.stepProgram, ``ATSPCore.Meter.kit,
    ``ATSPCore.Cells.searchCmd, ``ATSPCore.Cells.frontCmd,
    ``ATSPCore.Cells.evalCmd, ``ATSPCore.Cells.fallCmd, ``ATSPCore.Cells.recoverCmd,
    ``ATSPCore.Circuit.typedNet, ``ATSPCore.Circuit.guessNet, ``ATSPCore.Cells.guessSearchCmd,
    ``ATSPCore.Circuit.candNet, ``ATSPCore.Cells.smallSearchCmd, ``ATSPCore.Build.emitter,
    ``ATSPCore.Build.treeEmitter, ``ATSPCore.Build.putPin, ``ATSPCore.Build.putSlot,
    ``ATSPCore.Build.writeNet, ``ATSPCore.Build.numbersCmd, ``ATSPCore.Build.assembler,
    ``ATSPCore.Build.writeTree, ``ATSPCore.Build.lineNumbersCmd, ``ATSPCore.Build.treeAssembler,
    ``ATSPCore.Build.writeDesc, ``ATSPCore.Build.descAssembler,
    ``ATSPCore.Cells.searchBody, ``ATSPCore.Cells.shareSearch,
    ``ATSPCore.Cells.guessBody, ``ATSPCore.Cells.shareGuess,
    ``ATSPCore.Cells.frontBody, ``ATSPCore.Cells.shareFront,
    ``ATSPCore.Cells.recoverBody, ``ATSPCore.Cells.shareRecover,
    ``ATSPCore.Cells.fallFirst,
    ``ATSPCore.Cells.compactBody, ``ATSPCore.Cells.compactRecover,
    ``ATSPCore.Cells.unitBody, ``ATSPCore.Cells.shareEval,
    ``ATSPCore.Cells.fallBody, ``ATSPCore.Cells.shareFall,
    ``ATSPCore.Cells.firstBody, ``ATSPCore.Cells.shareFirst,
    ``ATSPCore.Build.foldGen, ``ATSPCore.Build.templateGen, ``ATSPCore.Build.fetchAll,
    ``ATSPCore.Build.family, ``ATSPCore.Build.unitWriter, ``ATSPCore.Build.commandBits,
    ``ATSPCore.Build.testWriter, ``ATSPCore.Build.prefixWriter,
    ``ATSPCore.Build.packWriter, ``ATSPCore.Build.packedTest,
    ``ATSPCore.Build.slide, ``ATSPCore.Build.barrel, ``ATSPCore.Build.attach, ``ATSPCore.Build.slideTest,
    ``ATSPCore.Build.dimensions, ``ATSPCore.Build.candidateWriter, ``ATSPCore.Build.pairedTable]

/-- Inspect all imported declarations of the library, including auxiliary names. -/
def auditATSPCore : CoreM Unit := do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : List Name := []
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.ATSPCore).isPrefixOf name then
      modules := modules + 1
      for n in data.constNames do
        if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do throwError "{n} in {name} uses {ax}"
          unless used.contains ax do used := ax :: used
        checked := checked + 1
      IO.println s!"{name} {data.constNames.size}"
  if modules != 200 || checked == 0 then throwError "Unexpected scope {modules} / {checked}"
  for n in generatedPrograms do
    if isNoncomputable env n || (IR.findEnvDecl env n).isNone then
      throwError "{n} has no compiled code"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"COMPILED={generatedPrograms.length} {generatedPrograms}"
  IO.println s!"AXIOMS={used.length} {used} NONSTANDARD=0"

#eval auditATSPCore
