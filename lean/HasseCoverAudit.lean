import AuxiliaryLift
import BinaryTreeProductionSize
import BoundedFibreDegree
import CartierDigitArithmetic
import CayleyCarry
import ClockBinomial
import CoMoMExactLoop
import ExactBumpScore
import ExtensionFibre
import FacetDeficit
import HasseMatrixAccess
import HasseReadoutTime
import HasseSuffixCover
import IntervalDifference
import JumpMoments
import LastEventWindows
import MixedRadixLift
import ModularJumpExchange
import ModularMarkerOrder
import ModularPrefix
import ModularRankPolynomial
import NormalCapacity
import OnePointFibre
import PrimeFibreUnits
import PrimePowerWindow
import RadialBranchArithmetic
import RankWindowArithmetic
import RowForcing
import SmallBoxFrobenius
import StablePrecision
import TwinWidthCounting
import UnimodularVertex
import VertexCoverGap
import WilsonLift
import HasseSignedDivide
import HasseRecords
import HasseLoops
import HasseCensusFlow
import HasseOrderSetup
import HasseOrderLoop
import HasseWordFlow
import HasseOrderTerm
import HasseTableFlow

/-! Run against fresh copies of the two standalone report trees.
Only declarations owned by the listed modules enter the totals. -/
open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let names : List Name := [
    `HasseGapReconstruction, `HasseFixedCoreCount, `VertexCoverFPTTarget,
    `VertexCoverMoments, `GapWords, `GapWordCoefficients,
    `GapTupleCoefficients, `TypeWordLabeling, `CoMoMDuality,
    `CoMoMContraction, `CoMoMSectorMatrix, `CoMoMLocalSupport,
    `LeonStarUnisolvence, `ConcreteStarForms, `ConcreteStarDualKernel,
    `CoMoMSectorIndices, `CoMoMRestrictionPolynomial, `CoMoMDualMatrixKernel,
    `CoMoMSupportDescent, `CoMoMGlobalKernel, `CoMoMIndexAdapter,
    `CoMoMSquareSystem, `CoMoMActualStep, `CoMoMActualLoop,
    `CoMoMRecursiveEvaluator, `GeneralizedVandermonde, `CoMoMGenericMinors,
    `ExactPerturbation, `CoMoMParameterDegree, `CoMoMCoefficientGrowth,
    `CoMoMRecursiveGeneric, `AuxiliaryLift, `BinaryTreeProductionSize,
    `BoundedFibreDegree, `CartierDigitArithmetic, `CayleyCarry,
    `ClockBinomial, `CoMoMExactLoop, `ExactBumpScore,
    `ExtensionFibre, `FacetDeficit, `HasseFiniteTarget,
    `HasseStackCode, `HasseWords, `HasseAddTrace,
    `HasseRows, `HassePositions, `HasseLabelCount,
    `HasseGapBoard, `HasseInterpolation, `HasseIntervals,
    `HasseOrders, `HasseInput, `HasseGreedy,
    `HasseCount, `HasseBatch, `HasseMagnitude,
    `HasseStages, `HasseSampling, `HasseCost,
    `HasseSamples, `HasseStored, `HasseBitBudget,
    `HasseFractions, `HasseDeterminants, `HasseSystemSize,
    `HasseCramer, `HasseSolveBudget, `HasseInterpolationSize,
    `HasseReconstructionSize, `HasseRecovery, `HasseEnumeration,
    `HasseMinorOrder, `HasseMinorChecks, `HasseTable,
    `HasseQuotient, `HasseExecutableRows, `HasseExecutableLoop,
    `HasseExecutablePoint, `HasseExecutableGrid, `HasseNumbering,
    `HasseExecutableCount, `HasseDecode, `HasseSeek,
    `HassePorts, `HasseOutputTrace, `HasseUniform,
    `HasseBitAddress, `HasseProduct, `HasseDivideDigit,
    `HasseMultiplier, `HasseTimesTrace, `HasseDivision,
    `HasseDivider, `HasseDivideTrace, `HasseRowAddress,
    `HasseMatrixAccess, `HasseReadoutTrace, `HasseReadoutTime,
    `HasseSuffixCover, `IntervalDifference, `JumpMoments,
    `LastEventWindows, `MixedRadixLift, `ModularJumpExchange,
    `ModularMarkerOrder, `ModularPrefix, `ModularRankPolynomial,
    `NormalCapacity, `OnePointFibre, `PrimeFibreUnits,
    `PrimePowerWindow, `RadialBranchArithmetic, `RankWindowArithmetic,
    `RowForcing, `SmallBoxFrobenius, `StablePrecision,
    `TwinWidthCounting, `UnimodularVertex, `VertexCoverGap,
    `WilsonLift, `HasseMount, `HasseWordRoutines,
    `HasseTwos, `HasseALU, `HasseSignedDivide,
    `HasseRecords, `HasseLoops, `HasseFlow,
    `HasseUnaryFlow, `HasseOdometer, `HasseOffsetSweep,
    `HasseOrderFilter, `HasseCoreOrders, `HasseCoreOracle,
    `HasseTypeNumbers, `HasseCensusFlow, `HasseCoverFlow,
    `HasseOrderSetup, `HasseOrderLoop, `HasseWordFlow, `HasseOrderTerm,
    `HasseTableFlow]
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut entries := 0
  let mut checked := 0
  let mut theorems := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless names.contains m do continue
    seen := seen.insert m
    for ci in data.constants do
      entries := entries + 1
      let some idx := env.getModuleIdxFor? ci.name | throwError "missing owner for {ci.name}"
      unless env.header.moduleNames[idx]! == m do continue
      checked := checked + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      for a in ← Lean.collectAxioms ci.name do
        unless allowed.contains a do throwError "unexpected axiom {a} in {ci.name}"
        used := used.insert a
  IO.println s!"{seen.size} modules, {entries} stored entries, {checked} declarations, {theorems} theorem entries"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless seen.size == names.length && theorems ≥ 970 do throwError "incomplete audit"

#print axioms HasseVertexCoverFPT.count_at_most_factorial
#print axioms HasseVertexCoverFPT.hasseCover_at_most_n
#print axioms VertexCoverMoments.ceCoeff
#print axioms VertexCoverMoments.pcCoeff
#print axioms GapTupleCoefficients.coeff_countsTuples
#print axioms TypeWordLabeling.card_labelings
#print axioms CoMoMSquareSystem.systemOp_bijective
#print axioms CoMoMActualStep.actual_step_rows
#print axioms CoMoMRecursiveEvaluator.evaluate_exact
#print axioms CoMoMCoefficientGrowth.degreeAdd
#print axioms CoMoMRecursiveGeneric.recursiveBad_nonzero
#print axioms CoMoMRecursiveGeneric.recursiveBad_good
#print axioms CoMoMRecursiveGeneric.cardAlphabet
#print axioms CoMoMRecursiveGeneric.degreeBound_mono
#print axioms CoMoMRecursiveGeneric.recursiveBad_degree
#print axioms CoMoMRecursiveGeneric.evaluate_good_exact
#print axioms CoMoMRecursiveGeneric.recursiveGoodSamples_enough
#print axioms CoMoMRecursiveGeneric.recursiveGoodSample_properties
#print axioms CoMoMRecursiveGeneric.signedCoefficientPolynomial
#print axioms CoMoMRecursiveGeneric.interpolateRecursiveEvaluator
#print axioms CoMoMRecursiveGeneric.interpolateIntegerPerturbedEvaluator
#print axioms HasseVertexCoverFPT.FiniteAlphabetFPT.original
#print axioms HasseVertexCoverFPT.input_length
#print axioms HasseCounting.Stack.compile_exact
#print axioms HasseCounting.Stack.Trace.append
#print axioms HasseCounting.Stack.Trace.steps
#print axioms HasseCounting.Stack.pad_word
#print axioms HasseCounting.Stack.full_adder
#print axioms HasseCounting.Stack.addWord_spec
#print axioms HasseCounting.Stack.bank_x
#print axioms HasseCounting.Stack.bank_y
#print axioms HasseCounting.Stack.bank_z
#print axioms HasseCounting.Stack.add_trace
#print axioms HasseCounting.pack_eq
#print axioms HasseCounting.pack_surj
#print axioms HasseCounting.pack_permitted
#print axioms HasseCounting.pack_pop
#print axioms HasseCounting.count_spots
#print axioms HasseCounting.paint_length
#print axioms HasseCounting.painted
#print axioms HasseCounting.paint_injective
#print axioms HasseCounting.typed_length
#print axioms HasseCounting.typed_letter
#print axioms HasseCounting.repaint
#print axioms HasseCounting.census_apply
#print axioms HasseCounting.tally
#print axioms HasseCounting.board_count
#print axioms HasseCounting.home_mem
#print axioms HasseCounting.home_eq
#print axioms HasseCounting.row_unique
#print axioms HasseCounting.gap_injective
#print axioms HasseCounting.free_slot
#print axioms HasseCounting.gap_surjective
#print axioms HasseCounting.one_row
#print axioms HasseCounting.rows_product
#print axioms HasseCounting.signed_nat
#print axioms HasseCounting.serial_injective
#print axioms HasseCounting.solve_exact
#print axioms HasseCounting.labeled_solve
#print axioms HasseCounting.lower_le
#print axioms HasseCounting.back_le
#print axioms HasseCounting.accepts_iff
#print axioms HasseCounting.fixed_solve
#print axioms HasseCounting.mem_orders
#print axioms HasseCounting.orders_le
#print axioms HasseCounting.core_mem
#print axioms HasseCounting.ordered_solve
#print axioms HasseCounting.vertex_card
#print axioms HasseCounting.asymm_table
#print axioms HasseCounting.edge_iff
#print axioms HasseCounting.listing_full
#print axioms HasseCounting.listing_nodup
#print axioms HasseCounting.listing_order
#print axioms HasseCounting.word_bijective
#print axioms HasseCounting.count_words
#print axioms HasseCounting.scan_hits
#print axioms HasseCounting.paid
#print axioms HasseCounting.scan_cost
#print axioms HasseCounting.edge_list
#print axioms HasseCounting.selected_cover
#print axioms HasseCounting.selected_le
#print axioms HasseCounting.chosen_cover
#print axioms HasseCounting.chosen_le
#print axioms HasseCounting.answer_exact
#print axioms HasseCounting.order_size
#print axioms HasseCounting.core_length
#print axioms HasseCounting.type_bound
#print axioms HasseCounting.census_mass
#print axioms HasseCounting.input_dimensions
#print axioms HasseCounting.layer_exact
#print axioms HasseCounting.batch_exact
#print axioms HasseCounting.Small.mono
#print axioms HasseCounting.Small.add
#print axioms HasseCounting.Small.mul
#print axioms HasseCounting.small_sum
#print axioms HasseCounting.bump_sum
#print axioms HasseCounting.predecessor
#print axioms HasseCounting.coefficients_small
#print axioms HasseCounting.signed_small
#print axioms HasseCounting.within_child
#print axioms HasseCounting.charge_bound
#print axioms HasseCounting.batch_bound
#print axioms HasseCounting.grid_bound
#print axioms HasseCounting.sample_bound
#print axioms HasseCounting.atZero_exact
#print axioms HasseCounting.sampled_value
#print axioms HasseCounting.sampled_stages
#print axioms HasseCounting.algorithm_exact
#print axioms HasseCounting.algorithm_stages
#print axioms HasseCounting.plus
#print axioms HasseCounting.times
#print axioms HasseCounting.power
#print axioms HasseCounting.rate_primitive
#print axioms HasseCounting.counting_stages
#print axioms HasseCounting.sample_entries
#print axioms HasseCounting.inactive_entries
#print axioms HasseCounting.within_degree
#print axioms HasseCounting.normalized_size
#print axioms HasseCounting.ready_sample
#print axioms HasseCounting.Ready.value
#print axioms HasseCounting.Ready.child
#print axioms HasseCounting.Ready.scalar
#print axioms HasseCounting.Ready.cell
#print axioms HasseCounting.Ready.stored
#print axioms HasseCounting.bit_budget
#print axioms HasseCounting.bit_factor_primitive
#print axioms HasseCounting.Fraction.nat
#print axioms HasseCounting.Fraction.mono
#print axioms HasseCounting.Fraction.mul
#print axioms HasseCounting.Fraction.neg
#print axioms HasseCounting.Fraction.inv
#print axioms HasseCounting.Fraction.add
#print axioms HasseCounting.Fraction.prod
#print axioms HasseCounting.Fraction.sum
#print axioms HasseCounting.det_size
#print axioms HasseCounting.cramer_size
#print axioms HasseCounting.row_size
#print axioms HasseCounting.system_size
#print axioms HasseCounting.cell_parts
#print axioms HasseCounting.Ready.cramer
#print axioms HasseCounting.row_scale
#print axioms HasseCounting.solve_bound
#print axioms HasseCounting.solve_factor_primitive
#print axioms HasseCounting.weight_size
#print axioms HasseCounting.interp_partial
#print axioms HasseCounting.sampled_size
#print axioms HasseCounting.interp_bound
#print axioms HasseCounting.factorial_size
#print axioms HasseCounting.fixed_size
#print axioms HasseCounting.partial_size
#print axioms HasseCounting.reconstruction_primitive
#print axioms HasseCounting.reconstruction_size
#print axioms HasseCounting.restore
#print axioms HasseCounting.readout
#print axioms HasseCounting.Ready.division
#print axioms HasseCounting.output_length
#print axioms HasseCounting.algebraic_output
#print axioms HasseCounting.Exec.core_perm
#print axioms HasseCounting.Exec.candidates_eq
#print axioms HasseCounting.Exec.permutations_bound
#print axioms HasseCounting.Exec.box_bound
#print axioms HasseCounting.Exec.measured_same
#print axioms HasseCounting.Exec.absolute_eq
#print axioms HasseCounting.Exec.sameSize
#print axioms HasseCounting.Exec.checkRaw_iff
#print axioms HasseCounting.Exec.checkAug_iff
#print axioms HasseCounting.Exec.test_iff
#print axioms HasseCounting.Exec.freeze_card
#print axioms HasseCounting.Exec.read_freeze
#print axioms HasseCounting.Exec.quotient_same
#print axioms HasseCounting.Exec.reorder_eq
#print axioms HasseCounting.Exec.reorder_any
#print axioms HasseCounting.Exec.lhs_eq
#print axioms HasseCounting.Exec.column_eq
#print axioms HasseCounting.Exec.stepSolve_eq
#print axioms HasseCounting.Exec.rhs_eq
#print axioms HasseCounting.Exec.run_card
#print axioms HasseCounting.Exec.run_eq
#print axioms HasseCounting.Exec.point_eq
#print axioms HasseCounting.Exec.pass_iff
#print axioms HasseCounting.Exec.grid_eq
#print axioms HasseCounting.Exec.recover_eq
#print axioms HasseCounting.Exec.recover_exact
#print axioms HasseCounting.Exec.code_rank
#print axioms HasseCounting.Exec.accepts_kind
#print axioms HasseCounting.Exec.fixed_eq
#print axioms HasseCounting.Exec.total_eq
#print axioms HasseCounting.Exec.output_eq
#print axioms HasseCounting.Exec.header_eq
#print axioms HasseCounting.Exec.matrix_flat
#print axioms HasseCounting.Exec.entry_eq
#print axioms HasseCounting.Exec.decode_eq
#print axioms HasseCounting.Exec.countBits_exact
#print axioms HasseCounting.Stack.source_bank
#print axioms HasseCounting.Stack.index_bank
#print axioms HasseCounting.Stack.scratch_bank
#print axioms HasseCounting.Stack.seek_forward
#print axioms HasseCounting.Stack.seek_return
#print axioms HasseCounting.Stack.seek_trace
#print axioms HasseCounting.Stack.set_source
#print axioms HasseCounting.Stack.set_size
#print axioms HasseCounting.Stack.set_value
#print axioms HasseCounting.Stack.set_output
#print axioms HasseCounting.Stack.split_header
#print axioms HasseCounting.Stack.copy_bits
#print axioms HasseCounting.Stack.leading
#print axioms HasseCounting.Stack.trim_bits
#print axioms HasseCounting.Stack.emit
#print axioms HasseCounting.Stack.wrap
#print axioms HasseCounting.Stack.init_eq
#print axioms HasseCounting.Stack.halt_eq
#print axioms HasseCounting.Stack.protocol_time
#print axioms HasseCounting.Stack.machine_of_body
#print axioms HasseCounting.Stack.indexed_read
#print axioms HasseCounting.Stack.read_comparison
#print axioms HasseCounting.Stack.computes_realizes
#print axioms HasseCounting.Stack.headline_of_computes
#print axioms HasseCounting.Stack.bit_and
#print axioms HasseCounting.Stack.digit_spec
#print axioms HasseCounting.Stack.digit_step
#print axioms HasseCounting.Stack.value_append
#print axioms HasseCounting.Stack.product_spec
#print axioms HasseCounting.Stack.zero_word
#print axioms HasseCounting.Stack.product_exact
#print axioms HasseCounting.Stack.Div.cmp_eq
#print axioms HasseCounting.Stack.Div.complement
#print axioms HasseCounting.Stack.Div.word_lt
#print axioms HasseCounting.Stack.Div.subtract_spec
#print axioms HasseCounting.Stack.Mul.write_factor
#print axioms HasseCounting.Stack.Mul.write_operand
#print axioms HasseCounting.Stack.Mul.write_acc
#print axioms HasseCounting.Stack.Mul.write_saved
#print axioms HasseCounting.Stack.Mul.write_result
#print axioms HasseCounting.Stack.Mul.columns
#print axioms HasseCounting.Stack.Mul.backwards
#print axioms HasseCounting.Stack.Mul.times_trace
#print axioms HasseCounting.Stack.Mul.times_exact
#print axioms HasseCounting.Stack.Div.divide_spec
#print axioms HasseCounting.Stack.Div.divide_exact
#print axioms HasseCounting.Stack.Div.save_quotient
#print axioms HasseCounting.Stack.Div.compare_trace
#print axioms HasseCounting.Stack.Div.subtract_trace
#print axioms HasseCounting.Stack.Div.divide_trace
#print axioms HasseCounting.Stack.Div.divide_result
#print axioms HasseCounting.Stack.Row.succ
#print axioms HasseCounting.Stack.Row.advance_trace
#print axioms HasseCounting.Stack.Row.reset_trace
#print axioms HasseCounting.Stack.Row.address_trace
#print axioms HasseCounting.Stack.Row.clear_trace
#print axioms HasseCounting.Stack.Row.query_trace
#print axioms HasseCounting.Stack.Div.linked
#print axioms HasseCounting.Stack.Div.bits_length
#print axioms HasseCounting.Stack.Div.bits_value
#print axioms HasseCounting.Stack.Div.magnitude_spec
#print axioms HasseCounting.Stack.Div.normalize
#print axioms HasseCounting.Stack.Div.final_division
#print axioms HasseCounting.Stack.Div.division_primitive
#print axioms HasseCounting.Stack.Div.ticks_bound
#print axioms HasseCounting.Stack.Div.final_time
#print axioms HasseCounting.Stack.Rename.embed_map
#print axioms HasseCounting.Stack.Rename.embed_out
#print axioms HasseCounting.Stack.Rename.embed_update
#print axioms HasseCounting.Stack.Rename.embed_self
#print axioms HasseCounting.Stack.execute_mount
#print axioms HasseCounting.Stack.unary_succ
#print axioms HasseCounting.Stack.trace_none
#print axioms HasseCounting.Stack.Rename.id_embed
#print axioms HasseCounting.Stack.trace_mount_aux
#print axioms HasseCounting.Stack.Trace.mount
#print axioms HasseCounting.Stack.Routines.two_src
#print axioms HasseCounting.Stack.Routines.two_dst
#print axioms HasseCounting.Stack.Routines.update_two_src
#print axioms HasseCounting.Stack.Routines.update_two_dst
#print axioms HasseCounting.Stack.Routines.three_x
#print axioms HasseCounting.Stack.Routines.three_y
#print axioms HasseCounting.Stack.Routines.three_z
#print axioms HasseCounting.Stack.Routines.update_three_x
#print axioms HasseCounting.Stack.Routines.update_three_y
#print axioms HasseCounting.Stack.Routines.update_three_z
#print axioms HasseCounting.Stack.Routines.execute_emit_two
#print axioms HasseCounting.Stack.Routines.transduce_trace
#print axioms HasseCounting.Stack.Routines.execute_emit_three
#print axioms HasseCounting.Stack.Routines.zip_trace
#print axioms HasseCounting.Stack.Routines.runMap_pass
#print axioms HasseCounting.Stack.Routines.move_trace
#print axioms HasseCounting.Stack.Routines.runMap_watch
#print axioms HasseCounting.Stack.Routines.watch_trace
#print axioms HasseCounting.Stack.Routines.runMap_discard
#print axioms HasseCounting.Stack.Routines.drain_trace
#print axioms HasseCounting.Stack.Routines.fork_trace
#print axioms HasseCounting.Stack.bits_length
#print axioms HasseCounting.Stack.bit_mod_two
#print axioms HasseCounting.Stack.value_bits
#print axioms HasseCounting.Stack.bits_value
#print axioms HasseCounting.Stack.word_ext
#print axioms HasseCounting.Stack.word_lt'
#print axioms HasseCounting.Stack.enc_length
#print axioms HasseCounting.Stack.value_enc
#print axioms HasseCounting.Stack.enc_of_mod
#print axioms HasseCounting.Stack.enc_value
#print axioms HasseCounting.Stack.value_snoc
#print axioms HasseCounting.Stack.top_bits
#print axioms HasseCounting.Stack.sval_enc
#print axioms HasseCounting.Stack.sign_enc
#print axioms HasseCounting.Stack.Routines.runZip_ripple
#print axioms HasseCounting.Stack.Routines.runMap_neg
#print axioms HasseCounting.Stack.Routines.complement_int
#print axioms HasseCounting.Stack.Routines.emod_shift
#print axioms HasseCounting.Stack.Routines.add_enc
#print axioms HasseCounting.Stack.Routines.sub_enc
#print axioms HasseCounting.Stack.Routines.neg_enc
#print axioms HasseCounting.Stack.product_enc
#print axioms HasseCounting.Stack.Routines.embed_onTwo
#print axioms HasseCounting.Stack.Routines.embed_onThree
#print axioms HasseCounting.Stack.Routines.alu_lhs
#print axioms HasseCounting.Stack.Routines.alu_rhs
#print axioms HasseCounting.Stack.Routines.alu_out
#print axioms HasseCounting.Stack.Routines.alu_factor
#print axioms HasseCounting.Stack.Routines.alu_saved
#print axioms HasseCounting.Stack.Routines.alu_result
#print axioms HasseCounting.Stack.Routines.alu_quo
#print axioms HasseCounting.Stack.Routines.set_lhs
#print axioms HasseCounting.Stack.Routines.set_rhs
#print axioms HasseCounting.Stack.Routines.set_out
#print axioms HasseCounting.Stack.Routines.set_factor
#print axioms HasseCounting.Stack.Routines.set_saved
#print axioms HasseCounting.Stack.Routines.set_result
#print axioms HasseCounting.Stack.Routines.set_quo
#print axioms HasseCounting.Stack.Routines.alu_mem
#print axioms HasseCounting.Stack.Routines.at_zipIn
#print axioms HasseCounting.Stack.Routines.at_savedOut
#print axioms HasseCounting.Stack.Routines.at_lhsSaved
#print axioms HasseCounting.Stack.Routines.at_savedLhs
#print axioms HasseCounting.Stack.Routines.at_lhsFactor
#print axioms HasseCounting.Stack.Routines.at_rhsZero
#print axioms HasseCounting.Stack.Routines.at_savedRhs
#print axioms HasseCounting.Stack.Routines.at_rhsSaved
#print axioms HasseCounting.Stack.Routines.at_drainRhs
#print axioms HasseCounting.Stack.Routines.at_drainOut
#print axioms HasseCounting.Stack.Routines.at_quoSaved
#print axioms HasseCounting.Stack.Routines.at_factorAt
#print axioms HasseCounting.Stack.Routines.mount_at
#print axioms HasseCounting.Stack.Routines.ripple_trace
#print axioms HasseCounting.Stack.Routines.add_trace
#print axioms HasseCounting.Stack.Routines.sub_trace
#print axioms HasseCounting.Stack.Routines.neg_trace
#print axioms HasseCounting.Stack.Routines.sign_trace
#print axioms HasseCounting.Stack.Routines.sign_enc_trace
#print axioms HasseCounting.Stack.Routines.mul_trace
#print axioms HasseCounting.Stack.Routines.value_enc_nat
#print axioms HasseCounting.Stack.Routines.natAbs_lt
#print axioms HasseCounting.Stack.Routines.enc_natAbs
#print axioms HasseCounting.Stack.Routines.quotient_sign
#print axioms HasseCounting.Stack.Routines.stage_lhs
#print axioms HasseCounting.Stack.Routines.stage_rhs
#print axioms HasseCounting.Stack.Routines.linked
#print axioms HasseCounting.Stack.Routines.stage_divide
#print axioms HasseCounting.Stack.Routines.stage_sign
#print axioms HasseCounting.Stack.Routines.divCost_le
#print axioms HasseCounting.Stack.Routines.div_trace
#print axioms HasseCounting.Stack.Records.at_tab
#print axioms HasseCounting.Stack.Records.at_idx
#print axioms HasseCounting.Stack.Records.at_wid
#print axioms HasseCounting.Stack.Records.at_cnt
#print axioms HasseCounting.Stack.Records.at_buf
#print axioms HasseCounting.Stack.Records.at_tmp
#print axioms HasseCounting.Stack.Records.at_io
#print axioms HasseCounting.Stack.Records.set_tab
#print axioms HasseCounting.Stack.Records.set_idx
#print axioms HasseCounting.Stack.Records.set_wid
#print axioms HasseCounting.Stack.Records.set_cnt
#print axioms HasseCounting.Stack.Records.set_buf
#print axioms HasseCounting.Stack.Records.set_tmp
#print axioms HasseCounting.Stack.Records.set_io
#print axioms HasseCounting.Stack.Records.skip_trace
#print axioms HasseCounting.Stack.Records.reset_trace
#print axioms HasseCounting.Stack.Records.reset2_trace
#print axioms HasseCounting.Stack.Records.skips_trace
#print axioms HasseCounting.Stack.Records.copy_trace
#print axioms HasseCounting.Stack.Records.swap_trace
#print axioms HasseCounting.Stack.Records.rewind_trace
#print axioms HasseCounting.Stack.Records.emit_trace
#print axioms HasseCounting.Stack.Records.flat_split
#print axioms HasseCounting.Stack.Records.prefix_length
#print axioms HasseCounting.Stack.Records.read_trace
#print axioms HasseCounting.Stack.Records.write_trace
#print axioms HasseCounting.Stack.Loops.mounted
#print axioms HasseCounting.Stack.Loops.loop_trace
#print axioms HasseCounting.Stack.Loops.loop_trace_const
#print axioms HasseCounting.Stack.Runs.trace
#print axioms HasseCounting.Stack.Runs.frame
#print axioms HasseCounting.Stack.Flow.framed_trace
#print axioms HasseCounting.Stack.RunsLE.loop_of
#print axioms HasseCounting.Stack.cmpFlow_runs
#print axioms HasseCounting.Stack.times_runs
#print axioms HasseCounting.Stack.transferAll_runs
#print axioms HasseCounting.Stack.nth_runs
#print axioms HasseCounting.Stack.Odometer.dec_unrank
#print axioms HasseCounting.Stack.Odometer.visits
#print axioms HasseCounting.Stack.Odometer.decrement_runs
#print axioms HasseCounting.Stack.Odometer.sweep_runs
#print axioms HasseCounting.Stack.Odometer.start_runs
#print axioms HasseCounting.Stack.Odometer.sum_rounds
#print axioms HasseCounting.Stack.Odometer.offsetSweep_runs
#print axioms HasseCounting.Stack.Odometer.violations_nil
#print axioms HasseCounting.Stack.Odometer.pairs_runs
#print axioms HasseCounting.Stack.Odometer.ordered_runs
#print axioms HasseCounting.Stack.Odometer.sum_orders
#print axioms HasseCounting.Stack.Odometer.total_rounds
#print axioms HasseCounting.Stack.Odometer.orderSweep_runs
#print axioms HasseCounting.Stack.Trace.relabel
#print axioms HasseCounting.Stack.routineOf_trace
#print axioms HasseCounting.Stack.Routine.onto_trace
#print axioms HasseCounting.Stack.Odometer.queryRoutine_trace
#print axioms HasseCounting.Stack.Odometer.oracleOk_steady
#print axioms HasseCounting.Stack.Odometer.lessAt_vertex
#print axioms HasseCounting.Stack.Odometer.coreOracle_spec
#print axioms HasseCounting.Stack.Odometer.coreSweep_runs
#print axioms HasseCounting.Stack.seek_runs
#print axioms HasseCounting.Stack.bumpFlow_runs
#print axioms HasseCounting.Stack.Odometer.askTable_runs
#print axioms HasseCounting.Stack.Odometer.eqOracle
#print axioms HasseCounting.Stack.Odometer.askOracle
#print axioms HasseCounting.Stack.Census.lowScan_idxOf
#print axioms HasseCounting.Stack.Census.lowScan_reverse
#print axioms HasseCounting.Stack.Census.lower_eq_scan
#print axioms HasseCounting.Stack.Census.back_eq_scan
#print axioms HasseCounting.Stack.Census.typeNum_kind
#print axioms HasseCounting.Stack.Census.typeNum_lt
#print axioms HasseCounting.Stack.Census.typeNum_scans
#print axioms HasseCounting.Stack.Census.getElem_census
#print axioms HasseCounting.Stack.Census.census_tally
#print axioms HasseCounting.Stack.Census.pass_runs
#print axioms HasseCounting.Stack.Census.typeFlow_runs
#print axioms HasseCounting.Stack.Census.labelStep_runs
#print axioms HasseCounting.Stack.Census.digitType_eq
#print axioms HasseCounting.Stack.Census.sum_partialCensus
#print axioms HasseCounting.Stack.Census.initCensus_runs
#print axioms HasseCounting.Stack.Census.censusFlow_runs
#print axioms HasseCounting.Stack.Cover.isEdge_eq
#print axioms HasseCounting.Stack.Cover.taken_counts
#print axioms HasseCounting.Stack.Cover.ids_core
#print axioms HasseCounting.Stack.Cover.sum_counts_le
#print axioms HasseCounting.Stack.Cover.oracle_guard
#print axioms HasseCounting.Stack.Cover.empty_test
#print axioms HasseCounting.Stack.Cover.interFlow_runs
#print axioms HasseCounting.Stack.Cover.markFlow_runs
#print axioms HasseCounting.Stack.Cover.pairStep_runs
#print axioms HasseCounting.Stack.Cover.rowFlow_runs
#print axioms HasseCounting.Stack.Cover.scanFlow_runs
#print axioms HasseCounting.Stack.Cover.listFlow_runs
#print axioms HasseCounting.Stack.Cover.initFlow_runs
#print axioms HasseCounting.Stack.Cover.coverFlow_runs
#print axioms HasseCounting.Stack.countAll_runs
#print axioms HasseCounting.Stack.Odometer.start_tuple
#print axioms HasseCounting.Stack.Odometer.setupFlow_runs
#print axioms HasseCounting.Stack.Odometer.coverSetup_runs
#print axioms HasseCounting.Stack.Loop.acc_eq
#print axioms HasseCounting.Stack.Loop.acc_sum
#print axioms HasseCounting.Stack.Loop.total_eq
#print axioms HasseCounting.Stack.Loop.acc_total
#print axioms HasseCounting.Stack.Loop.body_runs
#print axioms HasseCounting.Stack.Loop.loop_runs
#print axioms HasseCounting.Stack.Loop.Encoded.ready
#print axioms HasseCounting.Stack.Loop.front_runs
#print axioms HasseCounting.Stack.Loop.orders_runs
#print axioms HasseCounting.Stack.Loop.orders_total
#print axioms HasseCounting.Stack.Code.avoids_mount
#print axioms HasseCounting.Stack.Flow.avoids_call
#print axioms HasseCounting.Stack.Arith.Wiring.embed_alu
#print axioms HasseCounting.Stack.Arith.Wiring.embed_of
#print axioms HasseCounting.Stack.Arith.addFlow_runs
#print axioms HasseCounting.Stack.Arith.subFlow_runs
#print axioms HasseCounting.Stack.Arith.negFlow_runs
#print axioms HasseCounting.Stack.Arith.mulFlow_runs
#print axioms HasseCounting.Stack.Arith.signFlow_runs
#print axioms HasseCounting.Stack.Arith.moveWord_runs
#print axioms HasseCounting.Stack.Arith.copyWord_runs
#print axioms HasseCounting.Stack.Arith.zeroWord_runs
#print axioms HasseCounting.Stack.Arith.oneWord_runs
#print axioms HasseCounting.Stack.Arith.incrFlow_runs
#print axioms HasseCounting.Stack.Arith.mulByFlow_runs
#print axioms HasseCounting.Stack.Arith.natWordFlow_runs
#print axioms HasseCounting.Stack.Arith.factFlow_runs
#print axioms HasseCounting.Stack.Arith.runFact_loop
#print axioms HasseCounting.Stack.Arith.factorialsFlow_runs
#print axioms HasseCounting.Stack.Arith.factorialsCost_le
#print axioms HasseCounting.Stack.Term.factProd_census
#print axioms HasseCounting.Stack.Term.factProd_round
#print axioms HasseCounting.Stack.Term.factorials_round
#print axioms HasseCounting.Stack.Arith.divFlow_runs
#print axioms HasseCounting.Stack.Arith.Table.embed_recs
#print axioms HasseCounting.Stack.Arith.Table.embed_of
#print axioms HasseCounting.Stack.Arith.readFlow_runs
#print axioms HasseCounting.Stack.Arith.writeFlow_runs
