"""Check the standalone PR 187 source set. Only --build invokes Lean.

Run from a checkout with the pinned Lean dependencies already present.
Supply a new directory on a build host for the fresh objects. Its logs/
subdirectory records compilation, the typed headline checks, the axiom audit,
kernel replay, executable checks and the status of each phase. All phases
must pass for success.
"""
import argparse
from collections import Counter
from functools import lru_cache
from graphlib import TopologicalSorter
from hashlib import file_digest, sha256
import json
from runpy import run_path
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import time
import traceback


REPORT = Path(__file__).resolve().parent
TREES = (REPORT, REPORT.parent / "hasse-vertex-integrity-gkz")
LEAN = REPORT.parents[2] / "lean"
AUDIT = LEAN / "HasseCoverAudit.lean"
CHECKS = LEAN / "HasseCoverChecks.lean"
HALT = LEAN / "HasseCoverHalt.lean"
SWEEP = "HasseCounting.Stack.SampleSweep"
# Check that each proof inhabits the stated target with no remaining
# arguments. Keep each root independent of failures in later modules.
HEADLINES = {
    "HasseCommonTime": {},
    "HassePairedEntry": {"countingFPT": "HasseCoverCountingFPT"},
    "HassePairedRun": {"countingTime_four": "BooleanTime 4", "finiteCountingFPT": "FiniteAlphabetFPT"},
    "HassePairedTime": {"pairedCountingTime": "BooleanTime 4"},
    "HasseDispatchTime": {"adaptiveCountingTime": "BooleanTime 4",
                          "adaptiveCountingFPT": "HasseCoverCountingFPT"},
}
# These additional obligations fix both the device and the multiplier.
# They use the raw encoded length, without an additive allowance.
RAW_MACHINES = {"HassePairedTime": "paired", "HasseDispatchTime": "adaptive"}
TARGETS = {"pairedFlow_runs", "pairedFinish_runs", "pairedSample_runs", "pairedSweep_runs",
           "pairedInterpolation_runs", "countingTime",
           "countingTime_labels", "pairedMachine", "pairedBody_eq",
           "pairedBody_runs", "pairedTrace", "pairedCost_eq", "pairedCost_labels",
           "pairedFactor_prim", "pairedTrace_bounds", "pairedMachine_raw",
           "adaptiveMachine", "adaptiveCode", "adaptiveTrace", "adaptiveFactor_prim",
           "adaptiveMachine_empty",
           "fullCore_coefficient", "fullCore_count", "ifFull_runs", "adaptiveBudget_full",
           "fullFactor_prim", "fullBudget_bits", "adaptiveMachine_full", "adaptiveReplay_full",
           "directValue_eq", "directKernel", "directSweep", "directInterpolation",
           "lag_budget_range", "pairedReplayBound", "adaptiveReplayBound",
           "Segment.check_trace", "Segment.both_traces", "Segment.both_cutoffs", "Segment.both_machines",
           "Segment.complete", "Segment.accepts_iff", "Segment.canonical_existsUnique",
           "Segment.literalCall_spec", "Segment.literalCost_clock", "Segment.literal_decomposition",
           "reconstruction_eq",
           "reconstruction_bounds",
           "Segment.record_split",
           "Segment.record_reaches",
           "Segment.observeRecords_spec",
           "Segment.record_clock",
           "Segment.literalCost_split",
           "Segment.record_times",
           "Segment.recordCells_eq",
           "Segment.resume_records",
           "Segment.records_jump",
           "Segment.final_records",
           "Segment.checked_entry", "Segment.resumeNth", "Segment.resume_both", "Segment.resume_available",
           "Segment.next_entry", "Segment.adjacent_returns",
           "Segment.resume_halt", "Segment.resume_return", "Segment.last_return",
           "Segment.automatic_spec", "Segment.literal_times", "Segment.literal_delay",
           "Segment.pairedLiteral_spec", "Segment.adaptiveLiteral_spec", "Segment.seek_cutoff", "Segment.search_cutoff", "Segment.search_complete",
           "Segment.search_exact", "Segment.search_agrees", "paired_barrier", "proper_barrier",
           "proper_live", "Segment.outside_live", "stillRunning_iff",
           "oneEdge_lower", "degree_lower", "paired_degree", "adaptive_degree",
           "proper_traces", "proper_machines", "paired_floor", "Segment.calls_eq",
           "pairedReplay", "adaptiveReplay_empty", "adaptiveReplay_bits", "adaptiveReplay_outputs"}
TARGETS.update(key for group in HEADLINES.values() for key in group)
COST_PROOFS = {
               "HasseCounting.Stack.FinalDrain.start",
               "HasseCounting.Stack.FinalDrain.prepend",
               "HasseCounting.Stack.FinalDrain.congr",
               *(f"HasseCounting.Stack.Minor.Tails.span{i:02}" for i in range(64)),
               "HasseCounting.Stack.Minor.Tails.positive_bits",
               "HasseCounting.Stack.edge_remainder_exact",
               "HasseCounting.Stack.edge_tail_exact",
               "HasseCounting.Stack.edge_bit_test",
               "HasseCounting.Stack.SampleSweep.Segment.edge_grids_exact",
               "HasseCounting.Stack.SampleSweep.Segment.edge_budgets_exact",
               "HasseCounting.Stack.SampleSweep.Segment.edge_literal_exact",
               "HasseCounting.Stack.Minor.Tails.Span.join",
               "HasseCounting.Stack.Minor.Tails.Span.complete",
               "HasseCounting.Stack.Minor.Tails.certify",
               "HasseCounting.Stack.Minor.Tails.seed_eq",
               "HasseCounting.Stack.Minor.Tails.segment_eq",
               "HasseCounting.Stack.Minor.Tails.interval_eq",
               "HasseCounting.Stack.Minor.Tails.slices_eq",
               "HasseCounting.Stack.SampleSweep.Segment.edge_clocks",
               "HasseCounting.Stack.Minor.Fixed.visits_per_point",
               "HasseCounting.Stack.SampleSweep.Segment.edge_grid_windows",
               "HasseCounting.Stack.SampleSweep.Segment.edge_budgets_of_windows",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residues_of_bounds",
               "HasseCounting.Stack.SampleSweep.Segment.edge_windows_iff",
               "HasseCounting.Stack.SampleSweep.Segment.edge_first_window",
               "HasseCounting.Stack.SampleSweep.Segment.edge_grid_residues",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residues_49",
               "HasseCounting.Stack.SampleSweep.Segment.edge_tail_by_order",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residues_48",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residues_46",
               "HasseCounting.Stack.Minor.Tails.Balance.count_split",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residual_iff",
               "HasseCounting.Stack.Minor.Tails.Balance.count_interval",
               "HasseCounting.Stack.edge_tail_balanced",
               "HasseCounting.Stack.SampleSweep.Segment.edge_leading_4",
               "HasseCounting.Stack.SampleSweep.Segment.edge_positive_residue",
               "HasseCounting.Stack.SampleSweep.Segment.edge_residues_45",
               "HasseCounting.Stack.SampleSweep.Segment.edge_interpolation_value",
               "HasseCounting.Stack.SampleSweep.Segment.edge_literal_of_budgets",
               "HasseCounting.Stack.SampleSweep.Segment.edge_literal_predictions",
               "HasseCounting.Stack.Minor.Packing.poly_vanish",
               "HasseCounting.Stack.Minor.Packing.geometric_eq",
               "HasseCounting.Stack.Minor.Packing.geometric_poly",
               "HasseCounting.Stack.Minor.Tails.poly_eq",
               "HasseCounting.Stack.Minor.Affine.ones_upper",
               "HasseCounting.Stack.Minor.Residue.cancel_sum",
               "HasseCounting.Stack.Minor.Residue.batch_split",
               "HasseCounting.Stack.Minor.Tails.packed_eq",
               "HasseCounting.Stack.Minor.Tails.packed_total",
               "HasseCounting.Stack.edge_bit_test_iff",
               "HasseCounting.Stack.Minor.Dyadic.eval_height",
               "HasseCounting.Stack.Minor.Dyadic.eval_congr",
               "HasseCounting.Stack.Minor.Dyadic.read_code",
               "HasseCounting.Stack.Minor.Dyadic.code_pair",
               "HasseCounting.Stack.Minor.Dyadic.pair_depth",
               "HasseCounting.Stack.Minor.Tails.price_at",
               "HasseCounting.Stack.Minor.Tails.total_blocks",
               "HasseCounting.Stack.Minor.Tails.tail_size",
               "HasseCounting.Stack.Minor.Tails.pair_total",
               "HasseCounting.Stack.Minor.Tails.split_remainder",
               "HasseCounting.Stack.edge_remainder_blocks",
               "HasseCounting.Stack.edge_remainder_iff",
               "HasseCounting.Stack.Minor.Tails.single_price",
               "HasseCounting.Stack.Minor.Tails.blocks_eq",
               "HasseCounting.Stack.Minor.Tails.count_upper",
               "HasseCounting.Stack.edge_tail_tight",
               "HasseCounting.Stack.Minor.Tails.codes_valid",
               "HasseCounting.Stack.Minor.Tails.tail_totals",
               "HasseCounting.Stack.Minor.Tails.width_total",
               "HasseCounting.Stack.Minor.Dyadic.depth_neg",
               "HasseCounting.Stack.Minor.Dyadic.depth_double",
               "HasseCounting.Stack.Minor.Dyadic.fast_eq",
               "HasseCounting.Stack.Minor.ParallelBits.count_eq",
               "HasseCounting.Stack.Minor.ParallelBits.loop_eq",
               "HasseCounting.Stack.Minor.ParallelBits.run_eq",
               "HasseCounting.Stack.Minor.ParallelBits.combine_fields",
               "HasseCounting.Stack.Minor.one_bit",
               "HasseCounting.Stack.Minor.split_bits",
               "HasseCounting.Stack.Minor.predecessor_bits",
               "HasseCounting.Stack.Minor.Affine.progression_sum",
               "HasseCounting.Stack.Minor.Affine.fast_eq",
               "HasseCounting.Stack.Minor.Affine.bitSum_eq",
               "HasseCounting.Stack.Minor.Affine.negative_sum",
               "HasseCounting.Stack.Minor.Affine.split_cost",
               "HasseCounting.Stack.Minor.Residue.total_sum",
               "HasseCounting.Stack.Minor.Residue.total_add",
               "HasseCounting.Stack.Minor.Residue.affine_count",
               "HasseCounting.Stack.Minor.Residue.affine_charge",
               "HasseCounting.Stack.edge_tail_split",
               "HasseCounting.Stack.edge_remaining_count",
               "HasseCounting.Stack.Minor.smallDet_eq",
               "HasseCounting.Stack.Minor.ones_join",
               "HasseCounting.Stack.Minor.roundValues_range_of_size",
               "HasseCounting.Stack.Minor.visitsSum_widen_of_range",
               "HasseCounting.Stack.Minor.fastInspection_eq",
               "HasseCounting.Stack.edge_short_point",
               "HasseCounting.Stack.edge_word_range",
               "HasseCounting.Stack.edge_drain_split",
               "HasseCounting.Stack.edge_drain_bounds",
               "HasseCounting.Stack.Minor.Fixed.tests_eq",
               "HasseCounting.Stack.Minor.Fixed.mask_sum",
               "HasseCounting.Stack.Minor.Fixed.col_mask",
               "HasseCounting.Stack.Minor.Fixed.row_digit",
               "HasseCounting.Stack.Minor.Fixed.row_mask",
               "HasseCounting.Stack.Minor.Fixed.free_mask",
               "HasseCounting.Stack.Minor.Fixed.sweep_price",
               "HasseCounting.Stack.Minor.Fixed.grouped_price",
               "HasseCounting.Stack.Minor.Fixed.minors_3",
               "HasseCounting.Stack.Minor.Fixed.minors_4",
               "HasseCounting.Stack.Minor.Fixed.minors_5",
               "HasseCounting.Stack.Minor.Fixed.minors_6",
               "HasseCounting.Stack.Minor.Residue.recover_codes",
               "HasseCounting.Stack.Minor.Residue.edge_total",
               "HasseCounting.Stack.Minor.Residue.prefix_total",
               "HasseCounting.Stack.Minor.Residue.short_total",
               "HasseCounting.Stack.Minor.Residue.visit_count",
               "HasseCounting.Stack.Minor.Residue.first_zeros",
               "HasseCounting.Stack.Minor.Residue.edge_signs",
               "HasseCounting.Stack.Minor.Residue.first_charge",
               "HasseCounting.Stack.Minor.Residue.last_charge_4",
               "HasseCounting.Stack.Minor.Residue.last_charge_5",
               "HasseCounting.Stack.Minor.Residue.last_charge_6",
               "HasseCounting.Stack.edge_tail_bounds",
               "HasseCounting.Stack.edge_tail_residues",
               "HasseCounting.Stack.edge_inspections_3",
               "HasseCounting.Stack.edge_inspections_4",
               "HasseCounting.Stack.edge_inspections_5",
               "HasseCounting.Stack.edge_inspections_6",
               "HasseCounting.Stack.edge_failures",
               "HasseCounting.Stack.edge_filter",
               "HasseCounting.Stack.Reader.edge_nodes",
               "HasseCounting.Stack.Reader.mem_retained_two",
               "HasseCounting.Stack.Reader.edge_node_count",
               "HasseCounting.Stack.Reader.edge_node_sum",
               "HasseCounting.Stack.Minor.roundValues_transfer",
               "HasseCounting.Stack.Minor.edge_checked_round",
               "HasseCounting.Stack.Minor.edge_selections",
               "HasseCounting.Stack.edge_small_zeros",
               "HasseCounting.Stack.Minor.edge_two_cols",
               "HasseCounting.Stack.edge_reject_one",
               "HasseCounting.Stack.Reader.edge_one_not_mem",
               "HasseCounting.Stack.Minor.visitsSum_transfer",
               "HasseCounting.Stack.Minor.largeDet_eq",
               "HasseCounting.Stack.Differences.rows_from",
               "HasseCounting.Stack.Minor.SignRow.propagate",
               "HasseCounting.Stack.Minor.checkLargeCurve_sound",
               "HasseCounting.Stack.Minor.edge_large_rows",
               "HasseCounting.Stack.Minor.edge_small_round",
               "HasseCounting.Stack.Minor.edge_large_round",
               "HasseCounting.Stack.Pivot.machine_det",
               "HasseCounting.Stack.Pivot.det_sign",
               "HasseCounting.Stack.Pivot.determinant_eq",
               "HasseCounting.Stack.Pivot.edge_difference_nonpos",
               "HasseCounting.Stack.Pivot.cached_det",
               "HasseCounting.Stack.Pivot.pivot_rows",
               "HasseCounting.Stack.Pivot.signed_det",
               "HasseCounting.Stack.edge_pass",
               "HasseCounting.Stack.edge_sweep_signs",
               "HasseCounting.Stack.EdgePass.zeros",
               "HasseCounting.Stack.EdgeSigns.negatives",
               "HasseCounting.Stack.Minor.SignRow.tail",
               "HasseCounting.Stack.Minor.visitsSum_tail",
               "HasseCounting.Stack.Minor.zero_minors",
               "HasseCounting.Stack.Cover.zero_cover",
               "HasseCounting.Stack.PointEval.Two.numerator_nonneg",
               "HasseCounting.Stack.Minor.visits_zero_cols",
               "HasseCounting.Stack.Minor.zero_cols_pass",
               "HasseCounting.Stack.Minor.zero_grid_visits",
               "HasseCounting.Stack.Reader.zero_nodes",
               "HasseCounting.Stack.Reader.zero_node_count",
               "HasseCounting.Stack.Reader.zero_node_sum",
               "HasseCounting.Stack.SampleSweep.Segment.edge_times",
               "HasseCounting.Stack.SampleSweep.Segment.edge_indices",
               "HasseCounting.Stack.SampleSweep.Segment.edge_core",
               "HasseCounting.Stack.SampleSweep.Segment.empty_clock",
               "HasseCounting.Stack.SampleSweep.Segment.empty_points",
               "HasseCounting.Stack.SampleSweep.Segment.empty_point",
               "HasseCounting.Stack.SampleSweep.emptySolve_exact",
               "HasseCounting.Stack.SampleSweep.buildTwo_exact",
               "HasseCounting.Stack.SampleSweep.empty_divide_exact",
               "HasseCounting.Stack.PointEval.Two.invoke_exact",
               "HasseCounting.Stack.SampleSweep.Segment.adaptive_budget",
               "HasseCounting.Stack.SampleSweep.Segment.adaptive_time",
               "HasseCounting.Stack.SampleSweep.Segment.bypass_prices",
               "HasseCounting.Stack.SampleSweep.Segment.paired_budget",
               "HasseCounting.Stack.SampleSweep.Segment.outside_eq",
               "HasseCounting.Stack.SampleSweep.Segment.paired_time",
               "HasseCounting.Stack.SampleSweep.Segment.paired_exact",
               "HasseCounting.Stack.SampleSweep.Segment.interpolation_clock",
               "HasseCounting.Stack.SampleSweep.Segment.controller_exact",
               "HasseCounting.Stack.SampleSweep.Segment.priced_orders",
               "HasseCounting.Stack.SampleSweep.Segment.prepare_exact",
               "HasseCounting.Stack.SampleSweep.Segment.weighted_exact",
               "HasseCounting.Stack.SampleSweep.Segment.weightTicks_eq",
               "HasseCounting.Stack.Points.interpWidthFlow_exact",
               "HasseCounting.Stack.Loop.ordersTicks_add",
               "HasseCounting.Stack.Loop.orders_exact",
               "HasseCounting.Stack.Loop.trial_exact",
               "HasseCounting.Stack.Loop.loop_exact",
               "HasseCounting.Stack.Loop.stage_control_exact",
               "HasseCounting.Stack.Loop.orders_close",
               "HasseCounting.Stack.Loop.front_metered",
               "HasseCounting.Stack.Loop.body_metered",
               "HasseCounting.Stack.Odometer.coverSetup_metered",
               "HasseCounting.Stack.Odometer.setupTicks_le",
               "HasseCounting.Stack.Odometer.setupFlow_exact",
               "HasseCounting.Stack.Census.censusFlow_metered",
               "HasseCounting.Stack.Cover.coverFlow_metered",
               "HasseCounting.Stack.times_const",
               "HasseCounting.Stack.Metered.loop_of",
               "HasseCounting.Stack.Metered.congr",
               "HasseCounting.Stack.Metered.seq",
               "HasseCounting.Stack.Metered.bounded",
               "HasseCounting.Stack.Metered.fixed",
               "HasseCounting.Stack.Odometer.ExactOracle.swap",
               "HasseCounting.Stack.Odometer.askOracle_exact",
               "HasseCounting.Stack.Odometer.askTicks_le",
               "HasseCounting.Stack.Odometer.eqOracle_exact",
               "HasseCounting.Stack.Odometer.coreOracle_exact",
               "HasseCounting.Stack.Odometer.nthTicks_le",
               "HasseCounting.Stack.Odometer.askTable_exact",
               "HasseCounting.Stack.Odometer.queryTicks_le",
               "HasseCounting.Stack.Odometer.queryRoutine_exact",
               "HasseCounting.Stack.Layout.buildTicks_le",
               "HasseCounting.Stack.Layout.buildPair_visits",
               "HasseCounting.Stack.Layout.buildPair_exact",
               "HasseCounting.Stack.Layout.visitTicks_le",
               "HasseCounting.Stack.Layout.build_exact",
               "HasseCounting.Stack.Layout.powEntry_exact",
               "HasseCounting.Stack.Layout.divLoopTicks_le",
               "HasseCounting.Stack.Layout.divLoop_exact",
               "HasseCounting.Stack.Layout.decodeTicks_le",
               "HasseCounting.Stack.Layout.decodeType_exact",
               "HasseCounting.Stack.Layout.decodeSlotTicks_le",
               "HasseCounting.Stack.Layout.decodeSlot_exact",
               "HasseCounting.Stack.Layout.checksTicks_le",
               "HasseCounting.Stack.Layout.outChecks_exact",
               "HasseCounting.Stack.Layout.coreTicks_le",
               "HasseCounting.Stack.Layout.coreCheck_exact",
               "HasseCounting.Stack.Layout.emitTicks_le",
               "HasseCounting.Stack.Layout.emit_exact",
               "HasseCounting.Stack.Layout.acceptTicks_le",
               "HasseCounting.Stack.Layout.acceptEntry_exact",
               "HasseCounting.Stack.Layout.counts_exact",
               "HasseCounting.Stack.Layout.acceptTable_exact",
               "HasseCounting.Stack.Layout.powerTable_exact",
               "HasseCounting.Stack.Layout.tablesTicks_le",
               "HasseCounting.Stack.Layout.tables_exact",
               "HasseCounting.Stack.nth_exact",
               "HasseCounting.Stack.Odometer.countBit_exact",
               "HasseCounting.Stack.Odometer.pairs_exact",
               "HasseCounting.Stack.Odometer.ordered_exact",
               "HasseCounting.Stack.Odometer.pairsTicks_le",
               "HasseCounting.Stack.Odometer.orderedTicks_le",
               "HasseCounting.Stack.Odometer.orderedTicks_mono",
               "HasseCounting.Stack.Odometer.orderSweep_exact",
               "HasseCounting.Stack.Odometer.orderSweepTicks_le",
               "HasseCounting.Stack.Odometer.pairsTicks_charges",
               "HasseCounting.Stack.Det.accepted_sum",
               "HasseCounting.Stack.Det.ordered_charges",
               "HasseCounting.Stack.Det.product_charges",
               "HasseCounting.Stack.Det.term_charges",
               "HasseCounting.Stack.Det.words_singles",
               "HasseCounting.Stack.Det.words_doubles",
               "HasseCounting.Stack.Det.words_decrement",
               "HasseCounting.Stack.Det.permutation_pairs",
               "HasseCounting.Stack.Det.accepted_price",
               "HasseCounting.Stack.Det.det_formula",
               "HasseCounting.Stack.Det.neverOracle_exact",
               "HasseCounting.Stack.Det.belowOracle_exact",
               "HasseCounting.Stack.Det.factorTicks_le",
               "HasseCounting.Stack.Det.productTicks_le",
               "HasseCounting.Stack.Det.signTicks_le",
               "HasseCounting.Stack.Det.termTicks_le",
               "HasseCounting.Stack.Det.detTicks_le",
               "HasseCounting.Stack.Det.productFlow_exact",
               "HasseCounting.Stack.Det.signFlow_exact",
               "HasseCounting.Stack.Det.termFlow_exact",
               "HasseCounting.Stack.Det.detFlow_exact",
               "HasseCounting.Stack.Odometer.sweep_exact",
               "HasseCounting.Stack.Odometer.sweepTicks_le",
               "HasseCounting.Stack.Minor.scanTicks_le",
               "HasseCounting.Stack.Minor.columnTicks_le",
               "HasseCounting.Stack.Minor.buildTicks_le",
               "HasseCounting.Stack.Minor.columnStep_exact",
               "HasseCounting.Stack.Minor.build_exact",
               "HasseCounting.Stack.Minor.check_formula",
               "HasseCounting.Stack.Minor.rawTicks_le",
               "HasseCounting.Stack.Minor.rawTest_exact",
               "HasseCounting.Stack.Minor.augTicks_le",
               "HasseCounting.Stack.Minor.augTest_exact",
               "HasseCounting.Stack.Minor.augsTicks_le",
               "HasseCounting.Stack.Minor.augTests_exact",
               "HasseCounting.Stack.Minor.splitTicks_le",
               "HasseCounting.Stack.Minor.colStep_exact",
               "HasseCounting.Stack.Minor.rowStep_exact",
               "HasseCounting.Stack.Minor.split_exact",
               "HasseCounting.Stack.Minor.testsTicks_le",
               "HasseCounting.Stack.Minor.roundTicks_le",
               "HasseCounting.Stack.Minor.round_exact",
               "HasseCounting.Stack.Minor.ones_scale",
               "HasseCounting.Stack.Minor.ones_pack",
               "HasseCounting.Stack.Minor.sum_range_list",
               "HasseCounting.Stack.Minor.Packing.expanded_eq",
               "HasseCounting.Stack.Minor.Packing.expanded_ones",
               "HasseCounting.Stack.Minor.Packing.advance_eq",
               "HasseCounting.Stack.Minor.Packing.countBlocks_eq",
               "HasseCounting.Stack.Minor.Packing.inspections_eq",
               "HasseCounting.Stack.Differences.change_one",
               "HasseCounting.Stack.Differences.linear",
               "HasseCounting.Stack.Differences.affine_mul",
               "HasseCounting.Stack.Differences.positive_from",
               "HasseCounting.Stack.Det.psum_difference",
               "HasseCounting.Stack.Minor.valuation_scale",
               "HasseCounting.Stack.Minor.valuation_factor",
               "HasseCounting.Stack.Minor.inspection_pair",
               "HasseCounting.Stack.Minor.inspection_batch",
               "HasseCounting.Stack.Minor.inspection_packed",
               "HasseCounting.Stack.Minor.inspection_compact",
               "HasseCounting.Stack.Minor.visitsSum_compact",
               "HasseCounting.Stack.Minor.minorsTicks_split",
               "HasseCounting.Stack.Minor.minorsTicks_le",
               "HasseCounting.Stack.Minor.minors_exact",
               "HasseCounting.Stack.Odometer.bounded_exact",
               "HasseCounting.Stack.Odometer.offsetSweep_exact",
               "HasseCounting.Stack.Odometer.borrows_eq",
               "HasseCounting.Stack.Odometer.decrementTicks_le",
               "HasseCounting.Stack.Odometer.decrement_exact",
               "HasseCounting.Stack.Odometer.sweep_control_exact",
               "HasseCounting.Stack.Odometer.degreeTicks_le",
               "HasseCounting.Stack.Odometer.degreeTest_exact",
               "HasseCounting.Stack.Code.avoids_of_onStacks", "HasseCounting.Stack.Flow.avoids_of_onStacks",
               "HasseVertexCoverFPT.labels_odd_le", "HasseVertexCoverFPT.BooleanTime.mono",
               "HasseVertexCoverFPT.labels_eight_raw", "HasseVertexCoverFPT.labels_eight_input",
               "HasseCounting.Stack.Trace.same_end", "HasseCounting.Stack.Runs.same_end",
               "HasseCounting.Stack.Trace.halt_length", "HasseCounting.Stack.Tracks.loop_of",
               "HasseCounting.Stack.Loop.track_orders", "HasseCounting.Stack.Loop.track_loop",
               "HasseCounting.Stack.Compared.loop_of", "HasseCounting.Stack.Odometer.sweep_control",
               "HasseCounting.Stack.Loop.visits_eq", "HasseCounting.Stack.Loop.visits_pos",
               "HasseCounting.Stack.Loop.fixedExt_nonempty",
               "HasseCounting.Stack.Loop.fixedExt_pos",
               "HasseCounting.Stack.Loop.visits_le_count",
               "HasseCounting.Stack.Points.fixedNat_pos",
               "HasseCounting.Stack.Points.interpNat_pos",
               "HasseCounting.Stack.Loop.compare_trial", "HasseCounting.Stack.Loop.compare_loop",
               "HasseCounting.Stack.Loop.compare_orders",
               "HasseCounting.Stack.Flow.wrap_word", "HasseCounting.Stack.Trace.outputs",
               "HasseCounting.Stack.Ctrl.ordFactor_primitive",
               "HasseCounting.Stack.Minor.flag_exact", "HasseCounting.Stack.Minor.check_exact",
               "HasseCounting.Stack.Minor.checkTicks_le",
               "HasseCounting.Stack.Layout.pointSizeTicks_le",
               "HasseCounting.Stack.Layout.points_succ",
               "HasseCounting.Stack.Layout.width_succ",
               "HasseCounting.Stack.Layout.sizesTicks_succ",
               "HasseCounting.Stack.Layout.sizesTicks_le",
               "HasseCounting.Stack.Layout.typesF_exact",
               "HasseCounting.Stack.Layout.slotsF_exact",
               "HasseCounting.Stack.Layout.pointsF_exact",
               "HasseCounting.Stack.Layout.widthF_exact",
               "HasseCounting.Stack.Layout.sizes_exact",
               "HasseCounting.Stack.Minor.checkTicks_inspection",
               "HasseCounting.Stack.Minor.enc_widen",
               "HasseCounting.Stack.Minor.inspection_widen",
               "HasseCounting.Stack.Minor.visitsSum_bad",
               "HasseCounting.Stack.Minor.roundValues_range",
               "HasseCounting.Stack.Minor.visitsSum_widen",
               "HasseCounting.Stack.Layout.gridInspections_succ",
               "HasseCounting.Stack.Grid.gridRoundTicks_le",
               "HasseCounting.Stack.Grid.filterTicks_congr",
               "HasseCounting.Stack.Grid.filterTicks_le",
               "HasseCounting.Stack.Grid.mark_exact",
               "HasseCounting.Stack.Grid.gridRound_exact",
               "HasseCounting.Stack.Grid.filter_exact",
               "HasseCounting.Stack.Runs.onStacks",
               "HasseCounting.Stack.Grid.times_loop_exact", "HasseCounting.Stack.Layout.dbl_exact",
               "HasseCounting.Stack.Lagrange.lagrangeFlow_exact", "HasseCounting.Stack.Lagrange.lagrangeTicks_le",
               "HasseCounting.Stack.Points.EvalStage.recovery",
               "HasseCounting.Stack.Points.pointsOf_split",
               "HasseCounting.Stack.Reader.tableNodes_eq",
               "HasseCounting.Stack.Reader.reader_exact", "HasseCounting.Stack.Reader.readerTicks_le",
               "HasseCounting.Stack.Reader.kept_sum_bounds",
               "HasseCounting.Stack.Layout.pow2Ticks_le", "HasseCounting.Stack.Layout.powerTicks_le",
               "HasseCounting.Stack.Lagrange.denominator_step", "HasseCounting.Stack.Lagrange.denominator_sign",
               "HasseCounting.Stack.Lagrange.positiveTicks_exact", "HasseCounting.Stack.Lagrange.lagrangeTicks_closed",
               "HasseCounting.Stack.Lagrange.lagrangeTicks_lower", "HasseCounting.Stack.Points.pointsOf_clock",
               "HasseCounting.Stack.Trace.of_steps", "HasseCounting.Stack.Replay.machine_iff",
               "HasseCounting.Stack.Lagrange.lagrangeCost_mixed",
               "HasseCounting.Stack.Points.gridOfCost_labels",
               "HasseCounting.Stack.Site.atTest_eq", "HasseCounting.ConvolutionReplay.words_cast",
               "HasseCounting.ConvolutionReplay.sparseValue_eq", "HasseCounting.ConvolutionReplay.sparseValue_num",
               "HasseCounting.ConvolutionReplay.coeff_exact", "HasseCounting.ConvolutionReplay.sample_point",
               "HasseCounting.ConvolutionReplay.recover_on", "HasseCounting.ConvolutionReplay.recover_subset",
               "HasseCounting.ConvolutionReplay.recover_eq", "HasseCounting.ConvolutionReplay.bits_eq",
               "HasseCounting.Stack.Replay.halt_unique", "HasseCounting.Stack.Replay.cutoff",
               "HasseCounting.Stack.Replay.store_write", "HasseCounting.Stack.Replay.issue_eq",
               "HasseCounting.Stack.Replay.halt_boundary", "HasseCounting.Stack.Replay.flowTrial_cutoff",
               "HasseCounting.Stack.Flow.map_entry", "HasseCounting.Stack.Flow.map_code",
               "HasseCounting.Stack.Site.lift_trace", "HasseCounting.Stack.Replay.view_halt_iff",
               "HasseCounting.Stack.Replay.view_eq", "HasseCounting.Stack.Replay.view_append",
               "HasseCounting.Stack.Replay.checkpoint_live", "HasseCounting.Stack.Replay.checkpoint_trace",
               "HasseCounting.Stack.Replay.resume_eq", "HasseCounting.Stack.Replay.checkpoint_return",
               "HasseCounting.Stack.Replay.run_trace", "HasseCounting.Stack.Replay.follow",
               "HasseCounting.Stack.Replay.replay_iff", "HasseCounting.Stack.Replay.replay_outputs"}
# Lean 4.35's kernel replay skips partial and unsafe declarations.
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|partial|sorryAx|implemented_by)\b")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def source(path):
    """Ignore nested Lean comments and string literals in these report files."""
    return cleaned(path, path.read_text(encoding="utf-8"))


@lru_cache(maxsize=1024)
def cleaned(path, text):
    """Cache only by exact contents and path, never by a file timestamp."""
    tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    block = re.compile(r'/-|-/')
    parts, depth, pos = [], 0, 0
    while match := (block if depth else tokens).search(text, pos):
        if not depth:
            parts.append(text[pos:match.start()])
        if match[0] == "/-":
            depth += 1
        elif match[0] == "-/":
            depth -= 1
            if depth < 0:
                raise ValueError(f"unmatched comment end in {path}")
        pos = match.end()
    if depth:
        raise ValueError(f"unclosed comment in {path}")
    parts.append(text[pos:])
    code = " ".join(parts)
    if match := FORBIDDEN.search(code):
        raise ValueError(f"unexpected {match[0]} in {path}")
    return code


def imports(code):
    return [name for name in re.findall(r"^import\s+(\S+)", code, re.M)
            if name.split(".")[0] != "Mathlib"]


def dependency_closure(graph, roots):
    """Include the roots themselves. An unknown import is a planning error."""
    todo, seen = list(roots), set()
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(graph[name])
    return seen


DECL = re.compile(r"(?:@\[[^]]*\]\s*)?(private )?(?:(?:noncomputable|protected) )?"
                  r"(theorem|lemma|def|abbrev|structure|inductive|class)\s+([\w.']+[!?]?)")


@lru_cache(maxsize=1024)
def named_declarations(code):
    """Read the named namespaces and declarations used by these two trees."""
    stack, entries = [], []
    for line in code.splitlines():
        line = line.strip()
        if match := re.match(r"namespace\s+([\w.]+)", line):
            stack.append(match[1])
        elif stack and line == "end " + stack[-1]:
            stack.pop()
        elif match := DECL.match(line):
            if not re.match(r"(?:[\s:({\[]|$)", line[match.end():]):
                raise ValueError(f"unsupported declaration name {line}")
            entries.append((".".join([*stack, match[3]]), match[2] in ("theorem", "lemma"),
                            bool(match[1])))
        elif re.search(r"\b(theorem|lemma)\b", line):
            raise ValueError(f"unrecognized proof declaration {line}")
    if stack:
        raise ValueError(f"unclosed namespaces {stack}")
    return tuple(entries)


def declarations(code, *, private=False):
    for name, proof, hidden in named_declarations(code):
        if hidden == private:
            yield name, proof


def sweep_theorems(code):
    """Public named proofs in the sample namespace."""
    for name, theorem in declarations(code):
        if theorem and name.startswith(SWEEP + "."):
            yield name


def check_inventory(inventory, requests):
    """Require every public proof and at least one named report from every owner."""
    owners, proofs = {}, set()
    for module, entries in inventory.items():
        for name, theorem in entries:
            if name in owners:
                raise ValueError(f"ambiguous owner for {name}")
            owners[name] = module
            if theorem:
                proofs.add(name)
    wanted = set(requests)
    if len(requests) != len(wanted):
        raise ValueError("duplicate axiom request")
    if unknown := wanted - owners.keys():
        raise ValueError(f"unresolved audit requests {sorted(unknown)}")
    if missing := proofs - wanted:
        raise ValueError(f"missing axiom requests for {sorted(missing)}")
    if absent := inventory.keys() - {owners[n] for n in wanted}:
        raise ValueError(f"no named axiom request for {sorted(absent)}")
    return proofs


def compile_order(graph):
    """Check the headlines first, then all work independent of the long bit counts."""
    priority = dependency_closure(graph, HEADLINES)
    order = list(TopologicalSorter(graph).static_order())
    expensive = set()
    for name in order:
        if name.startswith("HasseEdgeProof") or not expensive.isdisjoint(graph[name]):
            expensive.add(name)
    return sorted(order, key=lambda name: (name not in priority, name in expensive))


def audit_sections(audit):
    """Reuse the combined driver's declaration audit with a smaller owner list."""
    start = audit.index("\nopen Lean\n") + 1
    end = audit.index("\n#print axioms ", start)
    marker = "let names : List Name := ["
    header, tail = audit[start:end].split(marker)
    names, body = tail.split("]", 1)
    return header + marker, names, "]" + body


def audit_guard(body, expected=None):
    """The direct Lean driver must require at least the public proof inventory."""
    guards = re.findall(r"theorems ≥ (\d+)", body)
    if len(guards) != 1 or (expected is not None and guards != [str(expected)]):
        raise ValueError("unexpected full audit guard")
    return "theorems ≥ " + guards[0]


def scope_files(owners):
    paths = [p for tree in TREES for p in tree.glob("*.lean") if p.stem in owners]
    if len(paths) != len(owners) or {p.stem for p in paths} != set(owners):
        raise ValueError("missing or ambiguous audit sources")
    return paths


def scoped_audit(owners, minimum=None):
    """Use a theorem floor from this import closure, even for partial builds."""
    if minimum is None:
        minimum = sum(proof for p in scope_files(owners) for _, proof in declarations(source(p)))
    head, _, body = audit_sections(AUDIT.read_text())
    body = body.replace(audit_guard(body), f"theorems ≥ {minimum}")
    return head + ",\n    ".join("`"+name for name in sorted(owners)) + body


def plan():
    paths = {}
    for tree in TREES:
        # Within the independent certificate groups try the smallest first.
        # The topological sort below still enforces every import.
        files = sorted(tree.glob("*.lean"))
        files.sort(key=lambda f: f.stat().st_size if f.stem.startswith("HasseEdgeProof") else 0)
        for file in files:
            if file.stem in paths:
                raise ValueError(f"duplicate module {file.stem}")
            paths[file.stem] = file
    graph, inventory, local = {}, {}, set()
    for name, path in paths.items():
        code = source(path)
        graph[name] = imports(code)
        inventory[name] = list(declarations(code))
        local.update(n for n in local_requests(path).values() if not n.startswith("_private."))
    audit = source(AUDIT)
    checks = [source(driver) for driver in (CHECKS, HALT)]
    seen = dependency_closure(graph, imports(audit))
    owners = re.findall(r"`(\w+)", audit_sections(audit)[1])
    if len(owners) != len(set(owners)) or set(owners) != seen or seen != paths.keys():
        raise ValueError(f"audit mismatch, owners {set(owners) ^ seen}, files {paths.keys() ^ seen}")
    for code in checks:
        if missing := set(imports(code)) - seen:
            raise ValueError(f"unaudited check imports {missing}")
    if missing := HEADLINES.keys() - seen:
        raise ValueError(f"unaudited headline roots {missing}")
    requests = re.findall(r"^#print axioms (\S+)", audit, re.M)
    proofs = check_inventory(inventory, requests)
    audit_guard(audit_sections(audit)[2], len(proofs))
    if missing := (local | COST_PROOFS | {f"{SWEEP}.{key}" for key in TARGETS}) - set(requests):
        raise ValueError(f"missing axiom requests for {sorted(missing)}")
    named = source_owners(paths.values())
    private = [proof for name, (_, proof) in named.items() if name.startswith("_private.")]
    print(f"{len(named)} source names including {sum(private)} private proofs and "
          f"{len(private)-sum(private)} private definitions.")
    order = compile_order(graph)
    print(f"Static checks passed for {len(order)} report modules and three drivers. "
          f"{len(requests)} distinct axiom requests including {len(proofs)} public proofs "
          f"({sum(n.startswith(SWEEP+'.') for n in proofs)} sample proofs).",
          flush=True)
    return [paths[name] for name in order], graph, requests


def check_diagnostics(output):
    """Lean may insert the diagnostic name between the severity and colon."""
    if match := re.search(r"\b(?:warning|error)(?:\([^\r\n)]*\))?:|sorryAx|PANIC", output):
        raise ValueError(f"failed log containing {match[0]}")


def axiom_rows(output):
    """Keep Lean's two possible answers separate for the scoped receipt."""
    return re.findall(
        r"'([\w.']+[!?]?)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^]]*)\])",
        output)


def local_requests(path):
    """Map each local request to one source declaration, including private proofs."""
    code = source(path)
    requests = re.findall(r"^\s*#print axioms (\S+)", code, re.M)
    if not requests:
        return {}
    names = source_owners([path])
    prefix = f"_private.{path.stem}.0."
    resolved = {}
    for req in requests:
        matches = [name for name in names if name.removeprefix(prefix) == req
                   or name.removeprefix(prefix).endswith("." + req)]
        if len(matches) != 1:
            raise ValueError(f"{path.stem}: unresolved or ambiguous local request {req}")
        if matches[0] in resolved.values():
            raise ValueError(f"{path.stem}: duplicate requests for {matches[0]}")
        resolved[req] = matches[0]
    return resolved


def check_module_log(path, output):
    """Return canonical names, allowing the request and Lean's qualified spellings."""
    requests = local_requests(path)
    rows = axiom_rows(output)
    full, canonical = [], []
    for req, name in requests.items():
        matches = [(n, deps) for n, deps in rows if n == req or n.endswith("." + req)]
        if len(matches) != 1:
            raise ValueError(f"{path.stem}: expected one report for {req}, got {matches}")
        printed, deps = matches[0]
        if printed not in (req, name, name.removeprefix(f"_private.{path.stem}.0.")):
            raise ValueError(f"{path.stem}: wrong local owner for {name}")
        full.append(printed)
        canonical.append((name, deps))
    if len(full) != len(set(full)):
        raise ValueError(f"{path.stem}: multiple requests matched the same report")
    check_named_axioms(output, full)
    return canonical


def check_scoped_logs(work, modules):
    """Match local #print names inside each module's own compilation log."""
    if len(modules) != 40 or len(set(modules)) != len(modules):
        raise ValueError("expected 40 distinct scoped modules")
    total = independent = 0
    for module in modules:
        output = (work / f"{module}.log").read_text(encoding="utf-8")
        rows = check_module_log(REPORT / f"{module}.lean", output)
        if not rows:
            raise ValueError(f"{module}: missing requests")
        total += len(rows)
        independent += sum(not deps for _, deps in rows)
    print(f"Scoped check matched {total} reports across {len(modules)} modules "
          f"({total-independent} with dependencies, {independent} without).", flush=True)


def check_named_axioms(output, requests):
    """Require one report per proof, including proofs without dependencies."""
    check_diagnostics(output)
    reports = Counter()
    used = set()
    for name, deps in axiom_rows(output):
        reports[name] += 1
        used.update(a.strip() for a in deps.split(",") if a.strip())
    if diff := reports - Counter(requests):
        raise ValueError(f"unexpected or repeated axiom reports: {diff}")
    if missing := set(requests) - reports.keys():
        raise ValueError(f"missing axiom reports: {sorted(missing)}")
    if used - STANDARD:
        raise ValueError(f"unexpected axioms: {sorted(used - STANDARD)}")
    return used


def headline_driver(roots, scope):
    """Typecheck the available targets and audit every declaration in their import closure."""
    lines = [f"import {root}" for root in roots]
    requests = []
    for root in roots:
        for name, target in HEADLINES[root].items():
            proof = f"{SWEEP}.{name}"
            lines.extend(["", f"example : HasseVertexCoverFPT.{target} := {proof}",
                          f"#print axioms {proof}"])
            requests.append(proof)
        if root == "HasseCommonTime":
            # Spell out the fixed machine and factor independently of the proof.
            for proof, target in [
                ("commonTime", [
                    "  (∀ i, Nonempty (M.tm.Γ i ≃ Bool)) ∧ Nat.Primrec (fun k => adaptiveFactor k * 2) ∧",
                    "  ∀ (I : Input) (k : ℕ), hasCoverAtMost I k →",
                    "    Nonempty (Turing.TM2OutputsInTime M.tm ((encodeInput I).map M.inputAlphabet.symm)",
                    "      (some ((HasseCounting.Exec.countBits (encodeInput I)).map M.outputAlphabet.symm))",
                    "      (adaptiveFactor k * 2 * ((encodeInput I).length+1)^4))"]),
                ("commonCountingFPT", ["  HasseCoverCountingFPT"]),
            ]:
                name = f"{SWEEP}.{proof}"
                lines.extend(["", f"open HasseVertexCoverFPT {SWEEP} in",
                              "example : ∀ M : Turing.TM2ComputableAux Bool Bool,",
                              "  (M = pairedMachine ∨ M = adaptiveMachine) →",
                              *target, f"  := {name}", f"#print axioms {name}"])
                requests.append(name)
        if root in RAW_MACHINES:
            prefix = SWEEP + "." + RAW_MACHINES[root]
            factor, machine = prefix + "Factor", prefix + "Machine"
            lines.extend(["", f"example : Nat.Primrec {factor} := {factor}_prim",
                          f"#print axioms {factor}_prim", "", "open HasseVertexCoverFPT in",
                          "example : ∀ (I : Input) {k : ℕ}, hasCoverAtMost I k →",
                          f"    Nonempty (Turing.TM2OutputsInTime {machine}.tm (encodeInput I)",
                          "      (some (encodeCount (HasseVertexCoverFPT.count I)))",
                          f"      ({factor} k * 4 * (encodeInput I).length^4)) := {machine}_raw",
                          f"#print axioms {machine}_raw"])
            requests.extend([factor + "_prim", machine + "_raw"])
    lines.extend(["", scoped_audit(scope)])
    return "\n".join(lines) + "\n", requests


def check_summary(output, requests, owners):
    """Check the combined driver's output alone, excluding per-module print commands."""
    totals = re.findall(r"^(\d+) modules, (\d+) stored entries, (\d+) declarations, "
                        r"(\d+) theorem entries$", output, re.M)
    if len(totals) != 1:
        raise ValueError("missing or repeated combined module totals")
    modules, entries, declarations, theorems = map(int, totals[0])
    if modules != len(owners) or not entries >= declarations >= theorems > 0 or declarations < len(requests):
        raise ValueError(f"inconsistent combined module totals: {totals[0]}")
    scope = re.findall(r"^Replay scope (\d+) eligible, (\d+) recursive companions$", output, re.M)
    if len(scope) != 1:
        raise ValueError("missing or repeated kernel eligibility totals")
    eligible, skipped = map(int, scope[0])
    if eligible + skipped != declarations or eligible < theorems:
        raise ValueError("inconsistent declaration eligibility")
    companions = {}
    for line in output.splitlines():
        if not line.startswith("Replay companion"):
            continue
        match = re.fullmatch(r"Replay companion (\w+) (\S+\._unsafe_rec)", line)
        if not match or match[1] not in owners or match[2] in companions:
            raise ValueError(f"malformed or repeated recursive companion {line}")
        companions[match[2]] = match[1]
    if len(companions) != skipped:
        raise ValueError("missing, malformed or repeated recursive companion")
    used = check_named_axioms(output, requests)
    union = re.findall(r"^Axiom union \[([^]]*)\]$", output, re.M)
    if len(union) != 1:
        raise ValueError("missing or repeated declaration audit")
    all_used = {a.strip() for a in union[0].split(",") if a.strip()}
    if not used <= all_used <= STANDARD:
        raise ValueError(f"inconsistent axiom sets: named {used}, combined {all_used}")
    print(f"Matched {len(requests)} axiom reports and checked the combined axiom union.", flush=True)
    return {(owner, name) for name, owner in companions.items()}


def source_owners(files):
    """Public and module-qualified private names, before elaboration."""
    expected = {}
    for path in files:
        for name, proof, private in named_declarations(source(path)):
            if private:
                name = f"_private.{path.stem}.0.{name}"
            if name in expected:
                raise ValueError(f"duplicate source declaration {name}")
            expected[name] = (path.stem, proof)
    return expected


def check_ownership(output, files, companions, previous=None):
    """Reconcile every owned constant with the totals and the named source subset.

    Generated constants can move between owners as imports grow. Compare
    cross-stage dependencies only for names that occur in the sources.
    """
    expected = source_owners(files)
    owners = {p.stem for p in files}
    rows, used, modules = {}, set(), set()
    proofs = 0
    for line in output.splitlines():
        if not line.startswith("Owned "):
            continue
        match = re.fullmatch(r"Owned (\w+) (true|false) \[([^]]*)\] (.+)", line)
        if not match:
            raise ValueError(f"malformed declaration record {line}")
        owner, kind, raw, name = match.groups()
        deps = frozenset(a.strip() for a in raw.split(",")) if raw else frozenset()
        if name in rows or owner not in owners or not deps <= STANDARD:
            raise ValueError(f"invalid declaration record {line}")
        proof = kind == "true"
        proofs += proof
        rows[name] = (owner, proof, deps)
        modules.add(owner)
        used.update(deps)
    totals = re.search(r" (\d+) declarations, (\d+) theorem entries$", output, re.M)
    union = re.search(r"^Axiom union \[([^]]*)\]$", output, re.M)
    if (not totals or not union or modules != owners
            or (len(rows), proofs) != tuple(map(int, totals.groups()))
            or used != {a.strip() for a in union[1].split(",") if a.strip()}):
        raise ValueError("inconsistent owned declaration totals or axiom union")
    for name, owner_kind in expected.items():
        if name not in rows or rows[name][:2] != owner_kind:
            raise ValueError(f"missing or misattributed source declaration {name}")
    for name, deps in axiom_rows(output):
        if name not in expected or rows[name][2] != {a.strip() for a in deps.split(",") if a.strip()}:
            raise ValueError(f"named dependencies disagree with owner for {name}")
    for owner, name in companions:
        # The driver checks the original definition's safety. Its log
        # also lets us verify both names have the same non-theorem owner.
        for key in (name, name.removesuffix("._unsafe_rec")):
            if key not in rows or rows[key][:2] != (owner, False):
                raise ValueError(f"missing or misattributed recursive declaration {key}")
    if previous is not None:
        if any(rows.get(name) != entry for name, entry in previous.items()):
            raise ValueError("changed source declaration dependencies")
        previous.update((name, rows[name]) for name in expected)


def check_audit(output, requests, owners, *, files=None, previous=None):
    companions = check_summary(output, requests, owners)
    check_ownership(output, scope_files(owners) if files is None else files, companions, previous)
    return companions


def check_markers(output):
    """Require the driver's literal success messages, even for the earlier frames."""
    messages = re.findall(r'^  IO[.]println "([^"]+)"$', CHECKS.read_text(encoding="utf-8"), re.M)
    anchors = {
        "Matched 24 determinant clock sums at orders one through six.",
        "Checked all 168 triangular pivot pairs and rejected altered weights and signs.",
        "Checked 56 small and 792 large column selections on six rows and the 3623-step level control.",
        "Matched the exact Lagrange clocks for one to three pairs, including zero over a negative denominator.",
        "Rejected nine altered segment witnesses.",
        "Checked the supplied 158 items, altered submissions and the split final drain.",
        "Matched all seven cutoff pairs and the first call with zero and spare fuel.",
        "Matched both search budgets and rejected the accumulator alias at width eleven.",
        "Matched twelve intermediate returns to the next call in both controllers.",
        "Matched seven final returns in both controllers with short, exact and spare fuel.",
        "Resumed through a caller halt and matched the third divisibility call at step 1024.",
        "Matched the standalone flow clock with zero, short, exact and spare fuel.",
        "Passed the proper-core prefix comparison at the eleven-transition offset.",
        "Passed the original 49-point grid and reached the unary square of 66283.",
        "Matched sixteen offset clocks, six signed quotients and three positive frame clocks.",
        "Matched eight recursive cutoffs to direct runs with suspended records.",
        "Matched six point clocks to the two sweeps through interpolation.",
    }
    if len(messages) != len(set(messages)) or not anchors.issubset(messages):
        raise ValueError("missing or ambiguous executable check messages")
    lines = Counter(output.splitlines())
    for message in messages:
        if lines[message] != 1:
            raise ValueError(f"missing or repeated replay check: {message}")


def check_schedules(output, predictions):
    segments = [line for line in output.splitlines() if line.startswith(("Segments ", "Clock ", "Automatic "))]
    if segments != predictions:
        raise ValueError(f"unexpected controller segments: {segments!r}, expected {predictions!r}")


def check_formulas(output, label, predictions, *, count=10):
    """Compare every decimal digit, keeping calculated clocks separate from simulations."""
    actual = [line for line in output.splitlines() if line.startswith(label+" ")]
    expected = list(predictions)
    if len(expected) != count or actual != expected:
        raise ValueError(f"missing or inconsistent {label.lower()} clocks")


def check_affine(output, *, full):
    """A prefix result alone cannot certify the optional continuation."""
    model = run_path(str(REPORT / "check_affine.py"))
    check_formulas(output, "Affine", model["predictions"](), count=6)
    terminal = [line for line in output.splitlines() if line.startswith("AffineHalt ")]
    expected = [f"AffineHalt n 0 count 1 steps {model['prices'](0)[0]}."] if full else []
    if terminal != expected:
        raise ValueError("missing or inconsistent accelerated paired halt receipt")


def check_guided(output, *, full):
    from check_guided import predictions
    check_formulas(output, "Guided", predictions(), count=4)
    expected = []
    if full:
        from check_word_runs import observations
        _, run = observations(True)[-1]
        expected.append(f"GuidedHalt n 0 count 1 steps {run.steps} runs {run.count}.")
    check_formulas(output, "GuidedHalt", expected, count=int(full))


def check_first_rows(output, *, full):
    from check_first_rows import predictions
    check_formulas(output, "PairedFirst", predictions(full), count=4999 if full else 251)


def check_address_tags(output, *, full):
    from check_address_tags import predictions
    rows = list(predictions(full))
    check_formulas(output, "ColumnSurvey", rows[:4], count=4)
    check_formulas(output, "PairedSurvey", rows[4:], count=int(full))


def check_transfer_order(output, *, full):
    from check_tag_pattern import predictions
    rows = list(predictions(full))
    check_formulas(output, "ColumnOrder", rows[:4], count=4)
    check_formulas(output, "PairedOrder", rows[4:], count=5000 if full else 0)


def check_boundaries(output, *, full):
    from check_paired_scans import boundaries
    check_formulas(output, "PairedBoundary", boundaries(full), count=10098 if full else 600)


def check_issued_ranges(output, *, full):
    from check_issued_ranges import predictions
    check_formulas(output, "PairedCoverage", predictions(full), count=2 if full else 1)


def check_gap_replay(output, *, full):
    from check_gap_replay import predictions
    actual = [line for line in output.splitlines() if line.startswith(("PairedGap ", "PairedResidual "))]
    if len(actual) != (40513 if full else 201) or actual != list(predictions(full)):
        raise ValueError("missing or inconsistent individual gap replay")


def check_width_ledger(output, *, full):
    from check_width_ledger import predictions
    actual = [line for line in output.splitlines() if line.startswith(("PairedSquare ", "PairedPrefix "))]
    if len(actual) != (3 if full else 2) or actual != list(predictions(full)):
        raise ValueError("missing or inconsistent coverage of the square prefix")


def check_tandem(output, *, full):
    from check_width_stream import predictions
    check_formulas(output, "PairedTandem", predictions(full), count=2 if full else 1)


def check_width_packets(output):
    from check_width_packets import prediction
    check_formulas(output, "WidthPackets", [prediction()], count=1)


def check_width_indexes(output):
    from check_width_packets import index_predictions, view_prediction
    check_formulas(output, "WidthSubmission", index_predictions(), count=6)
    check_formulas(output, "WidthViews", [view_prediction()], count=1)


def check_strict_width(output):
    from check_width_packets import strict_predictions
    from check_width_polynomials import cases, verify
    for n, plan in cases():
        verify(n, plan)
    check_formulas(output, "StrictWidth", list(strict_predictions()), count=6)


def solo_predictions():
    """The halt phase has no dependency on the individual probe logs."""
    from check_empty_clock import prices
    from check_paired_full import predictions as actions
    from check_word_runs import predictions as runs
    return [f"SoloHalt n 0 count 1 steps {prices(0)[0]}.",
            list(actions(True))[-1].replace("PairedActions", "SoloActions", 1),
            list(runs(True))[-1].replace("PairedRuns", "SoloRuns", 1)]


def check_solo(output):
    names = [f"{SWEEP}.Segment.Witness.{name}" for name in ("solo_pair", "solo_halt", "empty_solo")]
    check_named_axioms(output, names)
    if [line for line in output.splitlines() if line.startswith("Solo")] != solo_predictions():
        raise ValueError("missing or inconsistent standalone paired halt")


def check_band_states(output, *, full):
    from check_band_states import predictions
    from check_paired_scans import leads
    check_formulas(output, "BandStates", predictions(), count=4)
    check_formulas(output, "PairedLead", leads(full), count=10098 if full else 600)


def check_paired_actions(output, *, full):
    """Every action bucket must match, even when length and answer agree."""
    from check_paired_full import predictions
    check_formulas(output, "PairedActions", predictions(full), count=3 if full else 2)


def check_word_runs(output, *, full):
    """Compare the number of maximal runs and the two boundary words at each stop."""
    from check_word_runs import predictions
    check_formulas(output, "PairedRuns", predictions(full), count=3 if full else 2)


def check_focus(output, *, full):
    """Match chronological words at their exact header or arithmetic positions."""
    import check_affine_focus
    import check_paired_focus
    check_formulas(output, "AffineFocus", check_affine_focus.predictions(), count=4)
    check_formulas(output, "PairedFocus", check_paired_focus.predictions(full),
                   count=52 if full else 3)
    check_formulas(output, "PairedSelect", check_paired_focus.select_rows(full),
                   count=50 if full else 49)


def check_events(output, *, full):
    """Compare every run and every position, including the cross-line boundaries."""
    from check_paired_events import trace, event_rows
    check_formulas(output, "PairedLiteral", trace(full)[1], count=1074 if full else 1073)
    check_formulas(output, "PairedEvents", event_rows(full), count=1203 if full else 88)


def check_div_gaps(output):
    """All 49 sample divisions precede both stopping times."""
    from check_div_receipts import predictions
    check_formulas(output, "PairedDivGap", predictions(), count=49)


def check_probe_cuts(output):
    """Each probe is visited once, including when execution continues to halt."""
    from check_probe_slices import predictions
    check_formulas(output, "PairedProbeCut", predictions(), count=49*33+147*57)


def check_final_probes(output, *, full):
    from check_final_probes import batches, predictions, tails
    check_formulas(output, "PairedFinalCut", predictions(full), count=228 if full else 0)
    check_formulas(output, "PairedFinalTail", tails(full), count=4 if full else 0)
    check_formulas(output, "PairedFinalBatch", batches(full), count=5 if full else 0)


def check_probe_batches(output, *, full):
    from check_probe_slices import batches
    check_formulas(output, "PairedProbeBatch", batches(full), count=12 if full else 6)


def check_probe_resume(output, *, full):
    from check_probe_slices import restarts
    check_formulas(output, "PairedProbeResume", restarts(full), count=286 if full else 143)


def check_probe_advance(output, *, full):
    from check_probe_resume import advances
    check_formulas(output, "PairedProbeAdvance", advances(full), count=6 if full else 3)


def check_unit_packets(output, *, full):
    """Require all five packet bodies and both absolute cut points in order."""
    from check_unit_packets import predictions
    check_formulas(output, "PairedUnit", predictions(full), count=49)


def check_middle_cycles(output, *, full):
    """Require each fixed-length cycle including the signed slope of every band."""
    from check_middle_cycles import predictions
    check_formulas(output, "PairedMiddle", predictions(full), count=4999 if full else 251)


def check_gap_frequencies(output, *, full):
    """Compare absolute cuts and every positive frequency at both stops."""
    from check_gap_frequencies import predictions
    check_formulas(output, "PairedFrequency", predictions(full), count=6836+(73035 if full else 0))


def check_gap_runs(output, *, full):
    """Require both endpoint words and all internal change counts, in order."""
    from check_gap_runs import predictions
    check_formulas(output, "PairedGapRuns", predictions(full), count=6836+(73035 if full else 0))


def check_unit_slices(output, *, full):
    """Compare the ordered bands of all 21 gaps per sample at each stop."""
    from check_unit_slices import predictions
    check_formulas(output, "PairedUnitSlice", predictions(full), count=2058 if full else 1029)


def check_gap_samples(output, *, full):
    """Compare packet lookups in the sample gaps after excluding first probes."""
    from check_unit_slices import packet_samples
    check_formulas(output, "PairedGapSample", packet_samples(full), count=1960 if full else 980)


def check_interiors(output, *, full):
    """Require every gap in order, including all internal changes of word."""
    from check_scan_interiors import predictions
    check_formulas(output, "PairedInterior", predictions(full), count=10098 if full else 600)


def check_scans(output, *, full):
    """Each pass must have one ordered window per scan direction and stage."""
    from check_paired_scans import predictions
    check_formulas(output, "PairedScan", predictions(full), count=10098 if full else 600)


def check_approaches(output, *, full):
    from check_paired_scans import approaches
    check_formulas(output, "PairedApproach", approaches(full), count=10098 if full else 600)


def check_guards(output):
    from check_word_path import check
    a, b, c = check()
    check_formulas(output, "StepGuard", [f"StepGuard accepted {a} rejected {b} mutations {c}."], count=1)


def check_fronts(output):
    from check_step_front import exhaustive
    cases, paths = exhaustive()
    check_formulas(output, "StepFront", [f"StepFront {cases} paths {paths}."], count=1)


def check_penultimate_rows(output, *, full):
    """Require consecutive first, penultimate and last receipts within each pass."""
    from check_penultimate_rows import predictions
    check_formulas(output, "PairedPenult", predictions(full), count=4999 if full else 251)
    labels = ("PairedFirst ", "PairedPenult ", "PairedLast ")
    observed = [line.split(" ", 2)[:2] for line in output.splitlines() if line.startswith(labels)]
    expected = [[label.strip(), row.split(" ", 2)[1]] for row in predictions(full) for label in labels]
    if observed != expected:
        raise ValueError("missing or misordered arithmetic row boundaries")


def check_last_rows(output, *, full):
    """Compare every literal column and both constant spans in each scan pair."""
    from check_last_rows import predictions
    check_formulas(output, "PairedLast", predictions(full), count=4999 if full else 251)


def check_short_solves(output, prefix, charge):
    """Only the shortened run uses the three literal pushes in place of the builders."""
    rows = re.findall(r"^Short point solves by subtraction (\d+)\.$", output, re.M)
    fixed = 2154 + 11 + 2*5 + 40 + 5 + charge("sweepCharge", 5, 40, 4, 14)
    if len(rows) != 1 or not 0 < int(rows[0]) == prefix - fixed:
        raise ValueError("missing or inconsistent short point subtotal")
    inner = re.findall(r"^Short recursive calls by subtraction (\d+)\.$", output, re.M)
    setup = 4*charge("rootCharge", 2, 3, 40) + 14
    clock = run_path(str(REPORT / "check_unit_clock.py"))
    expected = 4*clock["unit_root"](2, 40, clock["ISOLATED"])
    if len(inner) != 1 or int(inner[0]) != prefix - fixed - setup or int(inner[0]) != expected:
        raise ValueError("missing or inconsistent short recursive subtotal")


def check_replays(output):
    """Require actual clocks for the complete runs before recording build success."""
    rows = re.findall(r"^Full (.+?) returned (\d+) in (\d+) of (\d+) transitions\.$", output, re.M)
    actual = [(case, int(count), int(clock), int(fuel)) for case, count, clock, fuel in rows]
    expected = run_path(str(REPORT / "check_flow.py"))["predictions"]()
    if actual != expected:
        raise ValueError(f"replay log differs from Python model: {actual!r}, expected {expected!r}")
    check_markers(output)
    segments = run_path(str(REPORT / "check_segments.py"))
    levels = [segments["automatic_row"](name, steps) for name, _, steps, _ in expected]
    predictions = list(segments["predictions"]())
    check_schedules(output, levels + predictions)
    pairs = len(predictions) // 3
    print(f"Matched {pairs} schedule pairs, offsets and floors, "
          f"and {len(levels)+pairs} automatic budgets.", flush=True)

    conv = re.findall(r"^Convolution (.+?) grid (\d+) width bits (\d+) last (\d+) "
                      r"coefficient (\d+) count (\d+)\.$", output, re.M)
    rows = [(name, *map(int, fields)) for name, *fields in conv]
    target = run_path(str(REPORT / "check_interpolation.py"))["predictions"]()
    if rows != target:
        raise ValueError(f"convolution log differs from Python model: {rows!r}, expected {target!r}")
    short = re.findall(r"^Short proper returned (\d+) in (\d+) of (\d+) transitions\.$", output, re.M)
    if len(short) != 1:
        raise ValueError("missing or repeated shortened proper-core run")
    result, used, limit = map(int, short[0])
    if result != 3 or not 0 < used <= limit == 500_000_000:
        raise ValueError(f"unexpected shortened proper-core run: {short!r}")
    split = re.findall(r"^Short records ready at (\d+), Lagrange (\d+), suffix (\d+)\.$", output, re.M)
    if len(split) != 1:
        raise ValueError("missing or repeated short Lagrange clock")
    prefix, ticks, suffix = map(int, split[0])
    projection = run_path(str(REPORT / "check_projection.py"))
    check_formulas(output, "Projection", projection["predictions"](), count=6)
    packed = run_path(str(REPORT / "check_packed.py"))
    check_formulas(output, "Packed", packed["predictions"](), count=6)
    route = run_path(str(REPORT / "check_width_route.py"))
    check_formulas(output, "WidthRoute", route["predictions"](), count=6)
    witness = run_path(str(REPORT / "check_step_witness.py"))
    check_formulas(output, "Witness", witness["predictions"](), count=6)
    check_formulas(output, "ActionWindows", witness["window_rows"](), count=6)
    check_formulas(output, "CopyActions", witness["copy_rows"](), count=6)
    full = os.environ.get("HASSE_AFFINE_FULL") == "1"
    check_fronts(output)
    check_guards(output)
    check_affine(output, full=full)
    check_guided(output, full=full)
    check_address_tags(output, full=full)
    check_transfer_order(output, full=full)
    check_band_states(output, full=full)
    check_first_rows(output, full=full)
    check_paired_actions(output, full=full)
    check_focus(output, full=full)
    check_events(output, full=full)
    check_scans(output, full=full)
    check_div_gaps(output)
    check_probe_cuts(output)
    check_final_probes(output, full=full)
    check_probe_batches(output, full=full)
    check_probe_resume(output, full=full)
    check_probe_advance(output, full=full)
    check_unit_packets(output, full=full)
    check_middle_cycles(output, full=full)
    check_gap_frequencies(output, full=full)
    check_gap_runs(output, full=full)
    check_unit_slices(output, full=full)
    check_gap_samples(output, full=full)
    check_interiors(output, full=full)
    check_boundaries(output, full=full)
    check_issued_ranges(output, full=full)
    check_gap_replay(output, full=full)
    check_width_ledger(output, full=full)
    check_tandem(output, full=full)
    check_width_packets(output)
    check_width_indexes(output)
    check_strict_width(output)
    check_approaches(output, full=full)
    check_word_runs(output, full=full)
    check_penultimate_rows(output, full=full)
    check_last_rows(output, full=full)
    steps = run_path(str(REPORT / "check_steps.py"))
    check_formulas(output, "Steps", steps["predictions"](), count=6)
    entry = run_path(str(REPORT / "check_entry.py"))
    check_formulas(output, "Entry", entry["predictions"](), count=6)
    drain = run_path(str(REPORT / "check_drain.py"))
    check_formulas(output, "Drain", drain["predictions"]())
    check_formulas(output, "FullDrain", drain["full_predictions"](), count=2)
    lag = run_path(str(REPORT / "check_lagrange.py"))
    lag["check_source"]()
    lag["polynomial_check"]()
    check_formulas(output, "Reconstruction", lag["predictions"]())
    production = run_path(str(REPORT / "check_production.py"))
    production["check_source"]()
    production["check_growth"]()
    check_formulas(output, "Production", production["predictions"]())
    grid = run_path(str(REPORT / "check_grid.py"))
    grid["check_source"]()
    check_formulas(output, "Grid", grid["predictions"]())
    growth = run_path(str(REPORT / "check_grid_growth.py"))
    check_formulas(output, "Sizes", growth["predictions"]())
    empty = run_path(str(REPORT / "check_empty_clock.py"))
    empty["check_numerals"]()
    empty["check_polynomial"]()
    check_formulas(output, "Antichain", empty["predictions"]())
    unit = run_path(str(REPORT / "check_unit_clock.py"))
    check_formulas(output, "EdgeUnit", unit["predictions"](), count=4)
    visits = run_path(str(REPORT / "check_edge_inspections.py"))
    check_formulas(output, "EdgeVisits", visits["predictions"](visits["check"]()), count=256)
    tails = run_path(str(REPORT / "check_edge_tails.py"))
    check_formulas(output, "EdgeTails", tails["predictions"](tails["check"]()), count=256)
    check_formulas(output, "EdgePacked", tails["packed_predictions"](), count=5)
    advance = run_path(str(REPORT / "check_edge_advance.py"))
    advance["check"]()
    check_formulas(output, "EdgeAdvance", advance["predictions"](), count=3)
    check_short_solves(output, prefix, production["cost"])
    if (ticks != lag["positive"](4, 40, 11) or suffix != 2656
            or prefix + ticks + suffix != used):
        raise ValueError(f"unexpected short Lagrange clock: {split!r}, total {used}")
    print(f"Matched {len(rows)} convolution rows, ten pairs of full-width formulas "
          "along with four unit prices, three first advances, 256 grid batches, 256 nonlinear batches, "
          "ten grid clocks, ten size comparisons, twelve drain rows and the short proper-core split clock.", flush=True)


def compile_reports(order, graph, compile_one, *, checkpoint_after, checkpoint):
    """Keep one failure map across the checkpoint, including blocked imports."""
    compiled = []
    failed, blocked = set(), set()

    def compile_group(files):
        for file in files:
            name = file.stem
            if any(dep in failed or dep in blocked for dep in graph[name]):
                blocked.add(name)
                continue
            try:
                compile_one(file)
            except subprocess.CalledProcessError as error:
                if error.returncode != 1:
                    raise
                failed.add(name)
            else:
                compiled.append(file)

    boundary = len(checkpoint_after)
    if {file.stem for file in order[:boundary]} != checkpoint_after:
        raise ValueError("expected all headline dependencies first")
    compile_group(order[:boundary])
    checkpoint(compiled)
    compile_group(order[boundary:])
    return compiled, failed, blocked


def collect_usage(proc, start):
    """On Linux, reap this child once, retaining both exit status and peak RSS."""
    if sys.platform != "linux" or proc.returncode is not None:
        return None
    # Read the pipe to EOF before waiting. No poll or other waiter runs
    # between Popen and wait4. Set returncode for Popen.__exit__ and
    # for the caller's existing signal and compiler-error handling.
    _, status, usage = os.wait4(proc.pid, 0)
    proc.returncode = os.waitstatus_to_exitcode(status)
    return (f"Resources exit={proc.returncode} elapsed_s={time.monotonic()-start:.3f} "
            f"user_s={usage.ru_utime:.3f} system_s={usage.ru_stime:.3f} "
            f"maxrss_kib={usage.ru_maxrss}\n")


def run_logged(args, env, log, capture=False):
    """Stream even the drivers' output, keeping just their text for the parsers."""
    lines = []
    with log.open("a", encoding="utf-8") as out:
        def emit(text):
            print(text, end="", file=out, flush=True)
            print(text, end="", flush=True)

        emit("$ " + shlex.join(map(os.fspath, args)) + "\n")
        start = time.monotonic()
        with subprocess.Popen(args, env=env, cwd=LEAN, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
            for line in proc.stdout:
                emit(line)
                if capture:
                    lines.append(line)
            metrics = collect_usage(proc, start)
            if metrics:
                emit(metrics)
        if proc.returncode:
            raise subprocess.CalledProcessError(proc.returncode, args)
    return "".join(lines)


def check_kernel(output, names):
    """Require the requested modules exactly once, in any worker order."""
    check_diagnostics(output)
    seen = Counter(line.removeprefix("replaying ") for line in output.splitlines()
                   if line.startswith("replaying "))
    expected = Counter(names)
    if seen != expected:
        raise ValueError(f"missing {expected - seen}, unexpected or repeated {seen - expected}")


def object_digest(work, name):
    """These reports use the single-part, pre-module Lean file format."""
    obj = work / f"{name}.olean"
    if not obj.is_file() or obj.is_symlink() or not obj.stat().st_size:
        raise ValueError(f"missing, linked or empty object: {obj}")
    # LeanChecker reads the most private part if a server file exists.
    for suffix in ("server", "private"):
        part = work / f"{name}.olean.{suffix}"
        if part.exists() or part.is_symlink():
            raise ValueError(f"unexpected object part: {part}")
    with obj.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def replay_kernel(order, env, log, verify):
    """Limit the peak memory of a large Mathlib replay. Visit every batch."""
    single = {**env, "LEAN_NUM_THREADS": "1"}
    failed = []
    batch = 16
    for start in range(0, len(order), batch):
        names = [file.stem for file in order[start:start + batch]]
        try:
            verify(names)
            output = run_logged(["leanchecker", "-v", *names], single, log, capture=True)
            verify(names)
            check_kernel(output, names)
        except subprocess.CalledProcessError as error:
            failed.append((f"exit {error.returncode}", names))
        except ValueError as error:
            failed.append((str(error), names))
        else:
            # The checker prints each module name before waiting for its
            # result. Only record a batch after both exit and output checks.
            with log.open("a", encoding="utf-8") as out:
                print("Matched kernel replay:", *names, file=out)
    if failed:
        raise RuntimeError(f"Failed replay batches (reason, modules): {failed}")


def git_head(root):
    """A source export or a prebuilt library may have no checkout metadata."""
    if (root / ".git").exists():
        return subprocess.check_output(["git", "rev-parse", "--verify", "HEAD"],
                                       cwd=root, text=True).strip()
    return None


def source_state():
    """Hash the same scope before planning and again after the last phase."""
    paths = [path for tree in TREES for path in tree.glob("*.lean")]
    paths.extend([AUDIT, CHECKS, HALT, LEAN / "lean-toolchain", LEAN / "lakefile.lean",
                  LEAN / "lake-manifest.json"])
    paths.extend(REPORT / name for name in (
        "check.sh", "check-machine.py", "check_flow.py", "check_segments.py", "check_drain.py", "check_entry.py", "check_steps.py",
        "check_packed.py", "check_projection.py", "check_width_route.py", "check_step_witness.py", "check_affine.py",
        "check_affine_focus.py", "check_paired_focus.py", "check_paired_events.py",
        "check_column_index.py", "check_paired_index.py", "check_scan_replay.py", "check_paired_scans.py",
        "check_guided.py", "check_first_rows.py", "check_penultimate_rows.py", "check_band_states.py",
        "check_address_tags.py", "check_tag_pattern.py", "check_issued_ranges.py", "check_gap_replay.py",
        "check_width_ledger.py", "check_width_stream.py", "check_width_stream.js", "check_width_packets.py",
        "check_guide_files.py", "check_double_lanes.py", "check_zero_prefix.py", "check_zero_prefix.c",
        "check_zero_pairs.py", "check_zero_pairs.c", "check_clock_lean.py", "check_clock_queue.py",
        "check_zero_restore.c", "check_zero_finish.py", "check_zero_union.py", "check_point_move.py", "check_point_copy.py",
        "check_product_probe.py",
        "check_cube_rows.py", "check_cube_rows.c", "check_width_polynomials.py",
        "check_double_steps.py", "check_double_steps.c",
        "check_live_dispatch.py", "check_probe_slices.py", "check_probe_replay.py", "check_probe_resume.py", "check_probe_checkpoint.py", "check_probe_history.py", "check_probe_inputs.py", "check_probe_lean.py", "check_order_tables.py",
        "check_final_probes.py", "check_final_receipts.py", "check_final_order.py",
        "check_div_gap.c", "check_div_gaps.py", "check_div_receipts.py", "check_scan_interiors.py", "check_unit_packets.py",
        "check_gap_partition.py", "check_middle_cycles.py", "check_middle_gaps.py",
        "check_column_fringes.py", "check_outside_gaps.py", "check_gap_frequencies.py",
        "check_outside_order.py", "check_column_runs.py", "check_gap_runs.py",
        "check_tile_slices.py", "check_unit_slices.py", "check_middle_slices.py",
        "check_fringe_order.py", "check_order_words.py", "check_gap_order.py", "check_sample_order.py",
        "check_step_front.py", "check_last_rows.py", "check_word_runs.py", "check_word_path.py",
        "check_paired_columns.py", "check_paired_front.py", "check_paired_executable.py", "check_paired_full.py",
        "check_paired_samples.py", "check_paired_tape.py",
        "check_interpolation.py", "check_lagrange.py", "check-time-bounds.py",
        "check_production.py", "check_width.py", "check_root.py",
        "check_grid.py", "check_grid_setup.py", "check_grid_det.py", "check_grid_minors.py",
        "check_grid_growth.py", "check_bank_profile.py", "check_unit_clock.py", "check_unit_replay.py",
        "check_successor_clock.py", "check_successor_replay.py", "check_outside_clock.py",
        "check_recursive_clock.py", "check_grid_absolute.py", "check_dot_clock.py",
        "check_grid_pairs.py", "check_row_clock.py", "check_writer_clock.py", "check_sign_clock.py",
        "clock-predictions.json", "check_empty_clock.py", "check_grid_signs.py", "check_edge_parts.py",
        "check_edge_masks.py", "check_edge_inspections.py", "check_edge_tails.py", "check_edge_certificates.py",
        "check_edge_pivots.py", "check_edge_bounds.py", "check_edge_scalar.py", "check_edge_scalar.c",
        "check_edge_residues.py", "check_edge_residues.c", "check_edge_curvature.py", "check_edge_orbits.c",
        "check_edge_low128.py", "check_edge_low128.c",
        "check_edge_low256.py", "check_edge_low256.c", "check_edge_join.py", "check_edge_packed.py",
        "check_edge_sweep.c", "check_edge_sweep.py", "check_edge_last.py", "check_edge_advance.py", "check_edge_thresholds.py",
        "check_edge_windows.py", "check_edge_allocations.py",
        "check_edge_balance.py", "check_edge_balance.c", "check_edge_suffix.py", "le-vertex-cover-fpt.py"))
    root = LEAN.parent
    return {"HEAD": git_head(root),
            "sources": {str(p.relative_to(root)): sha256(p.read_bytes()).hexdigest()
                        for p in paths}}


def package_state(manifest, search):
    """Inspect Git checkouts backing Lake's library paths, including symlinks."""
    libs = [(LEAN / p).resolve() for p in search.split(os.pathsep) if p]
    packages = {}
    for pkg in manifest["packages"]:
        if pkg["type"] != "git":
            continue
        name = pkg["name"]
        if name == "mathlib":
            # Match the library that supplies the report's `import Mathlib`.
            lib = next((p for p in libs if (p / "Mathlib.olean").is_file()), None)
        else:
            expected = (LEAN / manifest["packagesDir"] / name / ".lake/build/lib/lean").resolve()
            lib = expected if expected in libs else None
        head = dirty = None
        if lib and lib.parts[-4:] == (".lake", "build", "lib", "lean"):
            root = lib.parents[3]
            head = git_head(root)
            if head:
                dirty = bool(subprocess.check_output(
                    ["git", "--no-optional-locks", "status", "--porcelain", "--untracked-files=no"],
                    cwd=root, text=True).strip())
        packages[name] = {"pin": pkg["rev"], "HEAD": head, "tracked_changes": dirty,
                          "library": str(lib) if lib else None}
    return packages


def changed_inputs(before, after):
    changed = ["HEAD"] if before["HEAD"] != after["HEAD"] else []
    for field in ("sources", "packages"):
        a, b = before[field], after[field]
        changed.extend(sorted(k for k in a.keys() | b.keys() if a.get(k) != b.get(k)))
    return changed


def build(order, graph, requests, work, *, initial=None):
    """Preserve the new outputs for inspection. Never reuse a report object."""
    work.mkdir()
    logs = work / "logs"
    logs.mkdir()

    def status(message):
        with (logs / "summary.log").open("a", encoding="utf-8") as summary:
            print(message, file=summary)
        print(message, flush=True)

    before = initial if initial is not None else source_state()
    env = os.environ.copy()
    scope = ("through halt" if env.get("HASSE_AFFINE_FULL") == "1"
             else "through two terms only")
    status(f"Requested paired execution {scope} (grouped, with individual windows).")
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (LEAN / "lean-toolchain").read_text().strip()
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    rev = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    status(f"Pins: {env['ELAN_TOOLCHAIN']}, Mathlib {rev}")
    deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                   cwd=LEAN, env=env, text=True).strip()
    env["LEAN_PATH"] = str(work) + os.pathsep + deps
    before["packages"] = package_state(manifest, deps)
    (logs / "inputs-before.json").write_text(json.dumps(before, indent=2, sort_keys=True) + "\n",
                                            encoding="utf-8")
    status(f"Inputs: {len(before['sources'])} files, HEAD {before['HEAD'] or 'unavailable'}")
    for name, info in before["packages"].items():
        if info["HEAD"] is None:
            status(f"{name}: pin unconfirmed (no checkout for resolved library)")
        elif info["HEAD"] != info["pin"]:
            status(f"{name}: FAILED, checkout {info['HEAD']} differs from pin {info['pin']}")
            raise SystemExit(f"Dependency revision mismatch: {name}")
        else:
            status(f"{name}: HEAD {info['HEAD']}, tracked changes: {info['tracked_changes']}")
    try:
        run_phases(order, graph, requests, work, env, logs, status)
    finally:
        after = source_state()
        after["packages"] = package_state(manifest, deps)
        (logs / "inputs-after.json").write_text(json.dumps(after, indent=2, sort_keys=True) + "\n",
                                               encoding="utf-8")
        if changed := changed_inputs(before, after):
            status(f"Inputs FAILED, changed during verification: {changed}")
            raise SystemExit("Discard the results and rerun on unchanged inputs.")
    status("Fresh compilation, audit, executable checks and kernel replay passed.")


def run_phases(order, graph, requests, work, env, logs, status):
    flags = ["lean", "-M49152", "-j2", "--trust=0", "-DwarningAsError=true"]
    scopes = {root: dependency_closure(graph, [root]) for root in HEADLINES}
    executable = dependency_closure(graph, imports(source(CHECKS)))
    halt = dependency_closure(graph, imports(source(HALT)))

    compile_log = logs / "compile.log"
    if (LEAN.parent / ".git").exists():
        run_logged(["git", "rev-parse", "HEAD"], env, compile_log)
        run_logged(["git", "status", "--short", "--", *TREES, AUDIT, CHECKS, HALT], env, compile_log)
    run_logged(["lean", "--version"], env, compile_log)

    objects = {}
    manifest = logs / "objects.sha256"

    def compile_one(file):
        obj = work / (file.stem + ".olean")
        if obj.exists() or obj.is_symlink():
            raise ValueError(f"refusing preexisting object: {obj}")
        run_logged([*flags, f"--root={file.parent}", "-o", obj, file], env, compile_log)
        objects[file.stem] = object_digest(work, file.stem)
        # Keep successful entries even if a later compiler process aborts.
        with manifest.open("a", encoding="utf-8") as out:
            print(f"{objects[file.stem]}  {obj.name}", file=out)

    def verify(names):
        for name in sorted(dependency_closure(graph, names)):
            if object_digest(work, name) != objects[name]:
                raise ValueError(f"changed object: {name}")
        expected = "".join(f"{digest}  {name}.olean\n" for name, digest in objects.items())
        if manifest.read_text(encoding="utf-8") != expected:
            raise ValueError("changed object manifest")

    failed = []

    def run_phase(name, action, *, partial=None, log_name=None, imports_used=None):
        log = logs / f"{log_name or name}.log"
        status(f"{name} START")
        try:
            if imports_used is not None:
                verify(imports_used)
            action(log)
            if imports_used is not None:
                verify(imports_used)
        except Exception as error:
            failed.append(name)
            with log.open("a", encoding="utf-8") as out:
                traceback.print_exc(file=out)
            status(f"{name} FAILED ({error})")
        else:
            status(f"{name} PARTIAL ({partial})" if partial else f"{name} PASSED")

    exclusions = None

    def headline(log, roots, scope):
        nonlocal exclusions
        driver = logs / "HasseCoverHeadline.lean"
        code, names = headline_driver(roots, scope)
        driver.write_text(code, encoding="utf-8")
        output = run_logged([*flags, f"--root={logs}", driver], env, log, capture=True)
        if driver.read_text(encoding="utf-8") != code:
            raise ValueError("headline source changed during verification")
        exclusions = check_audit(output, names, scope)

    early = set()

    def checkpoint(compiled):
        # A failed compiler can leave an object on disk. Count only successful
        # processes in each closure, even when the last root was blocked.
        ready = {file.stem for file in compiled}
        roots = []
        for root, scope in scopes.items():
            if missing := scope - ready:
                status(f"headline {root} SKIPPED (missing {sorted(missing)})")
            else:
                status(f"headline {root} eligible ({len(scope)} modules)")
                roots.append(root)
        if roots:
            early.update(dependency_closure(graph, roots))
            first = [file for file in compiled if file.stem in early]
            partial = f"checked {roots}" if len(roots) < len(scopes) else None
            status(f"Headline closure: {len(early)} modules for {roots}")
            run_phase("headline", lambda log: headline(log, roots, early), partial=partial,
                      imports_used=early)
            # Retain a kernel receipt before any unrelated compiler failure.
            # Even a failed audit should leave this independent evidence.
            run_phase("headline replay", lambda log: replay_kernel(first, env, log, verify),
                      partial=partial, log_name="kernel")

    priority = set().union(*scopes.values())
    status(f"compile START ({len(order)} modules)")
    status(f"headline checkpoint after {len(priority)} modules")
    try:
        compiled, errors, blocked = compile_reports(
            order, graph, compile_one, checkpoint_after=priority, checkpoint=checkpoint)
    except (Exception, SystemExit) as error:
        status(f"compile FAILED ({error})")
        raise
    ready = {file.stem for file in compiled}

    def audit(log):
        full = check_audit(run_logged([*flags, AUDIT], env, log, capture=True), requests, ready)
        # A later import must not hide or reassign a headline exclusion.
        scoped = {row for row in full if row[0] in early}
        if exclusions is not None and scoped != exclusions:
            raise ValueError(f"headline replay exclusions changed: {sorted(scoped ^ exclusions)}")

    def solo(log):
        check_solo(run_logged([*flags, HALT], env, log, capture=True))
        status("Matched standalone grouped halt, all word frequencies and maximal runs.")

    def execute(log):
        check_replays(run_logged([*flags, CHECKS], env, log, capture=True))
        scope = ("through halt" if env.get("HASSE_AFFINE_FULL") == "1"
                 else "through two terms only")
        status(f"Matched paired execution {scope} (grouped, with individual windows).")

    def kernel(log):
        # Complete the same log without rerunning any checkpoint batches.
        replay_kernel([file for file in compiled if file.stem not in early], env, log, verify)
        if "headline replay" in failed:
            raise RuntimeError("headline replay failed at the checkpoint")

    if errors:
        failed.append("compile")
        status(f"compile FAILED (failed {sorted(errors)}, blocked {sorted(blocked)})")
        status("audit SKIPPED (incomplete compilation)")
        status(f"Eligible for partial replay: {len(compiled)} of {len(order)} modules")
    else:
        status("compile PASSED")
        run_phase("audit", audit, imports_used=ready)
    # Replay first so a slow simulation cannot delay its evidence.
    if compiled:
        partial = f"{len(compiled)} compiled modules replayed" if errors else None
        run_phase("kernel", kernel, partial=partial)
    # Keep a separate through-halt receipt even if a probe dependency
    # failed to compile or the much longer individual checks stall.
    if env.get("HASSE_AFFINE_FULL") == "1":
        if missing := halt - ready:
            status(f"solo SKIPPED (missing {sorted(missing)})")
        else:
            status(f"solo eligible ({len(halt)} modules)")
            run_phase("solo", solo, imports_used=halt)
    if missing := executable - ready:
        status(f"execution SKIPPED (missing {sorted(missing)})")
    else:
        status(f"execution eligible ({len(executable)} modules)")
        run_phase("execution", execute, imports_used=executable)
    if compiled:
        try:
            verify(ready)
        except (OSError, ValueError) as error:
            failed.append("objects")
            status(f"objects FAILED ({error})")
        else:
            status(f"Matched {len(ready)} fresh objects against {manifest.name}.")
    if failed:
        raise SystemExit(f"Failed phases: {', '.join(failed)}. See {logs}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", action="store_true", help="print dependency order")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--scoped-logs", nargs="+", metavar="PATH_OR_MODULE",
                        help="validate the default check.sh logs (directory followed by module names)")
    action.add_argument("--build", type=Path, metavar="NEW_DIR", help="build and replay on a Lean host")
    args = parser.parse_args()
    if args.scoped_logs:
        check_scoped_logs(Path(args.scoped_logs[0]), args.scoped_logs[1:])
        raise SystemExit(0)
    initial = source_state() if args.build else None
    modules, dependencies, requested = plan()
    if args.order:
        print(*(file.stem for file in modules), flush=True)
    if args.build:
        build(modules, dependencies, requested, args.build.resolve(), initial=initial)
    else:
        print("Static checks only. No Lean verification performed.")
