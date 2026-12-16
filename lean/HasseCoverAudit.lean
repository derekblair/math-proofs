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
import HasseRecovery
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
    `ExtensionFibre, `FacetDeficit, `HasseRows,
    `HassePositions, `HasseLabelCount, `HasseGapBoard,
    `HasseInterpolation, `HasseIntervals, `HasseOrders,
    `HasseFiniteTarget, `HasseInput, `HasseGreedy,
    `HasseCount, `HasseBatch, `HasseMagnitude,
    `HasseStages, `HasseSampling, `HasseCost,
    `HasseSamples, `HasseStored, `HasseBitBudget,
    `HasseFractions, `HasseDeterminants, `HasseSystemSize,
    `HasseCramer, `HasseInterpolationSize, `HasseReconstructionSize,
    `HasseSolveBudget, `HasseRecovery, `HasseSuffixCover,
    `IntervalDifference, `JumpMoments, `LastEventWindows,
    `MixedRadixLift, `ModularJumpExchange, `ModularMarkerOrder,
    `ModularPrefix, `ModularRankPolynomial, `NormalCapacity,
    `OnePointFibre, `PrimeFibreUnits, `PrimePowerWindow,
    `RadialBranchArithmetic, `RankWindowArithmetic, `RowForcing,
    `SmallBoxFrobenius, `StablePrecision, `TwinWidthCounting,
    `UnimodularVertex, `VertexCoverGap, `WilsonLift]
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
  unless seen.size == names.length && theorems ≥ 500 do throwError "incomplete audit"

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
#print axioms HasseVertexCoverFPT.FiniteAlphabetFPT.original
#print axioms HasseVertexCoverFPT.input_length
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
#print axioms HasseCounting.weight_size
#print axioms HasseCounting.interp_partial
#print axioms HasseCounting.sampled_size
#print axioms HasseCounting.interp_bound
#print axioms HasseCounting.factorial_size
#print axioms HasseCounting.fixed_size
#print axioms HasseCounting.partial_size
#print axioms HasseCounting.reconstruction_primitive
#print axioms HasseCounting.reconstruction_size
#print axioms HasseCounting.row_scale
#print axioms HasseCounting.solve_bound
#print axioms HasseCounting.solve_factor_primitive
#print axioms HasseCounting.restore
#print axioms HasseCounting.readout
#print axioms HasseCounting.Ready.division
#print axioms HasseCounting.output_length
#print axioms HasseCounting.algebraic_output
