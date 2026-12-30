import MathProofs.HasseJump.PairProjectionWidth
import MathProofs.HasseJump.PairProjectionReduction
import MathProofs.HasseJump.PairProjectionPack
import MathProofs.HasseJump.PairProjectionObstructions
import MathProofs.HasseJump.PairProjectionPatterns
import MathProofs.HasseJump.PairProjectionIntrinsic
import JumpStarIntrinsic
import MathProofs.HasseJump.PairProjectionHidden
import Lean.Util.CollectAxioms
import JumpStarEncode
import JumpStarPosition
import JumpStarTape
import JumpStarFlat
import JumpStarCalls
import JumpStarDistinct
import MathProofs.HasseJump.CountingLeafCost
import JumpStarTruthTable
import JumpStarResidueCost
import JumpStarFormula
import JumpStarUniform

/-! # Project imports for the joint check

Check every project declaration used by this joint proof, including
private and generated declarations. The local imports are checked here
even when a different target blocks the full HasseJumpAudit.
-/

open Lean

#print axioms JumpStar.shift
#print axioms JumpStar.input
#print axioms JumpStar.call
#print axioms JumpStar.tag
#print axioms JumpStar.response
#check JumpStar.Formula.parameters
#check JumpStar.Formula.polynomial
#check JumpStar.Formula.correct
#check JumpStar.Matrix.sharp_binary
#print axioms JumpStar.Matrix.sharp_binary
#check HasseJump.WeightedCNF.JumpReduction.binary_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_cost
#check JumpStar.Matrix.sharp_transcript
#print axioms JumpStar.Matrix.sharp_transcript
#check JumpStar.Matrix.primeJobs_val
#check JumpStar.Matrix.pts_primeJobs
#check JumpStar.Matrix.unpack_returned
#check JumpStar.Matrix.readPrimes_eq
#print axioms JumpStar.Matrix.primeJobs_val
#print axioms JumpStar.Matrix.pts_primeJobs
#print axioms JumpStar.Matrix.unpack_returned
#print axioms JumpStar.Matrix.readPrimes_eq
#check JumpStar.Matrix.residueReduction
#check JumpStar.Matrix.sharp_residues
#check JumpStar.Matrix.sharp_of_residues
#print axioms JumpStar.Matrix.residueReduction
#print axioms JumpStar.Matrix.sharp_residues
#print axioms JumpStar.Matrix.sharp_of_residues
#print axioms JumpStar.Formula.parameters
#print axioms JumpStar.Formula.polynomial
#print axioms JumpStar.Formula.correct
#check JumpStar.Matrix.sharp_of_five
#check JumpStar.Matrix.w1_of_five
#print axioms JumpStar.Matrix.sharp_of_five
#print axioms JumpStar.Matrix.w1_of_five

#check JumpStar.Matrix.sharp_binary_run
#print axioms JumpStar.Matrix.sharp_binary_run
#check HasseJump.WeightedCNF.JumpReduction.tagged_time
#check HasseJump.AnchorOrder.Batch.binaryAnswer
#check HasseJump.AnchorOrder.Batch.unpack_answer
#check HasseJump.AnchorOrder.Batch.binaryAnswer_size
#check HasseJump.AnchorOrder.Batch.bits_le
#check HasseJump.AnchorOrder.Batch.mail_size
#check HasseJump.AnchorOrder.Batch.countFour_of_binary
#check HasseJump.WeightedCNF.JumpReduction.binary_run
#check HasseJump.WeightedCNF.JumpReduction.binary_transcript
#check HasseJump.WeightedCNF.JumpReduction.fpt_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.tagged_time
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer
#print axioms HasseJump.AnchorOrder.Batch.unpack_answer
#print axioms HasseJump.AnchorOrder.Batch.binaryAnswer_size
#print axioms HasseJump.AnchorOrder.Batch.bits_le
#print axioms HasseJump.AnchorOrder.Batch.mail_size
#print axioms HasseJump.AnchorOrder.Batch.countFour_of_binary
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_run
#print axioms HasseJump.WeightedCNF.JumpReduction.binary_transcript
#print axioms HasseJump.WeightedCNF.JumpReduction.fpt_of_binary

#check JumpStar.Matrix.sharp_word
#print axioms JumpStar.Matrix.sharp_word

#check HasseJump.CountingEncode.cell
#check HasseJump.CountingEncode.panel
#check HasseJump.CountingEncode.collect
#check HasseJump.CountingEncode.write
#check HasseJump.CountingEncode.budget
#check HasseJump.CountingEncode.write_eq
#check HasseJump.CountingEncode.unpack_write
#check HasseJump.CountingEncode.panel_size
#check HasseJump.CountingEncode.pts_collect
#check HasseJump.CountingEncode.word
#check HasseJump.CountingEncode.HasWidth
#check HasseJump.CountingEncode.writer_bound
#check HasseJump.CountingEncode.word_size
#check HasseJump.CountingEncode.word_iff
#check HasseJump.AnchorOrder.Batch.counter_width
#check HasseJump.AnchorOrder.Batch.counter_iff
#check HasseJump.WeightedCNF.model_bits
#check HasseJump.WeightedCNF.source_width
#check HasseJump.WeightedCNF.source_iff
#check HasseJump.WeightedCNF.JumpReduction.WordCost
#check HasseJump.WeightedCNF.JumpReduction.word_cost
#check HasseJump.WeightedCNF.JumpReduction.WordRun
#check HasseJump.WeightedCNF.JumpReduction.word_run
#check HasseJump.CountingEncode.cell_time
#check HasseJump.CountingEncode.panel_time
#check HasseJump.CountingEncode.write_time
#print axioms HasseJump.CountingEncode.cell
#print axioms HasseJump.CountingEncode.panel
#print axioms HasseJump.CountingEncode.collect
#print axioms HasseJump.CountingEncode.write
#print axioms HasseJump.CountingEncode.budget
#print axioms HasseJump.CountingEncode.write_eq
#print axioms HasseJump.CountingEncode.unpack_write
#print axioms HasseJump.CountingEncode.panel_size
#print axioms HasseJump.CountingEncode.pts_collect
#print axioms HasseJump.CountingEncode.word
#print axioms HasseJump.CountingEncode.HasWidth
#print axioms HasseJump.CountingEncode.writer_bound
#print axioms HasseJump.CountingEncode.word_size
#print axioms HasseJump.CountingEncode.word_iff
#print axioms HasseJump.AnchorOrder.Batch.counter_width
#print axioms HasseJump.AnchorOrder.Batch.counter_iff
#print axioms HasseJump.WeightedCNF.model_bits
#print axioms HasseJump.WeightedCNF.source_width
#print axioms HasseJump.WeightedCNF.source_iff
#print axioms HasseJump.WeightedCNF.JumpReduction.WordCost
#print axioms HasseJump.WeightedCNF.JumpReduction.word_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.WordRun
#print axioms HasseJump.WeightedCNF.JumpReduction.word_run
#print axioms HasseJump.CountingEncode.cell_time
#print axioms HasseJump.CountingEncode.panel_time
#print axioms HasseJump.CountingEncode.write_time

#check HasseJump.WeightedCNF.JumpReduction.bitRows
#check HasseJump.WeightedCNF.JumpReduction.bit_deletions
#check HasseJump.WeightedCNF.JumpReduction.bit_size
#check HasseJump.WeightedCNF.JumpReduction.bit_reply_size
#check HasseJump.WeightedCNF.JumpReduction.bit_correct
#check HasseJump.WeightedCNF.JumpReduction.PositionCost
#check HasseJump.WeightedCNF.JumpReduction.position_cost
#check HasseJump.CountingPosition.Row
#check HasseJump.CountingPosition.width
#check HasseJump.CountingPosition.expand
#check HasseJump.CountingPosition.reply
#check HasseJump.CountingPosition.expand_time
#check HasseJump.CountingPosition.reply_eq
#check HasseJump.CountingPosition.replies_eq
#check HasseJump.CountingPosition.width_le
#check HasseJump.CountingPosition.calls_le
#check HasseJump.CountingPosition.replies_le
#check HasseJump.CountingPosition.questions_le
#check HasseJump.WeightedCNF.JumpReduction.position_replies
#check HasseJump.WeightedCNF.JumpReduction.PositionRun
#check HasseJump.WeightedCNF.JumpReduction.position_run
#check HasseJump.CountingPosition.problem
#check HasseJump.CountingPosition.lookupSize
#check HasseJump.CountingPosition.lookup_time
#check HasseJump.CountingPosition.digit_code
#check HasseJump.CountingPosition.charge
#check HasseJump.CountingPosition.of_counter
#check HasseJump.CountingPosition.row_eq
#check HasseJump.CountingPosition.digit_time
#check HasseJump.CountingPosition.scan_time
#check HasseJump.CountingPosition.counter_iff
#check HasseJump.CountingPosition.four_iff
#check HasseJump.CountingPosition.source_iff
#check JumpStar.Matrix.sharp_position

#print axioms HasseJump.WeightedCNF.JumpReduction.bitRows
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_deletions
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_size
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_reply_size
#print axioms HasseJump.WeightedCNF.JumpReduction.bit_correct
#print axioms HasseJump.WeightedCNF.JumpReduction.PositionCost
#print axioms HasseJump.WeightedCNF.JumpReduction.position_cost
#print axioms HasseJump.CountingPosition.Row
#print axioms HasseJump.CountingPosition.width
#print axioms HasseJump.CountingPosition.expand
#print axioms HasseJump.CountingPosition.reply
#print axioms HasseJump.CountingPosition.expand_time
#print axioms HasseJump.CountingPosition.reply_eq
#print axioms HasseJump.CountingPosition.replies_eq
#print axioms HasseJump.CountingPosition.width_le
#print axioms HasseJump.CountingPosition.calls_le
#print axioms HasseJump.CountingPosition.replies_le
#print axioms HasseJump.CountingPosition.questions_le
#print axioms HasseJump.WeightedCNF.JumpReduction.position_replies
#print axioms HasseJump.WeightedCNF.JumpReduction.PositionRun
#print axioms HasseJump.WeightedCNF.JumpReduction.position_run
#print axioms HasseJump.CountingPosition.problem
#print axioms HasseJump.CountingPosition.lookupSize
#print axioms HasseJump.CountingPosition.lookup_time
#print axioms HasseJump.CountingPosition.digit_code
#print axioms HasseJump.CountingPosition.charge
#print axioms HasseJump.CountingPosition.of_counter
#print axioms HasseJump.CountingPosition.row_eq
#print axioms HasseJump.CountingPosition.digit_time
#print axioms HasseJump.CountingPosition.scan_time
#print axioms HasseJump.CountingPosition.counter_iff
#print axioms HasseJump.CountingPosition.four_iff
#print axioms HasseJump.CountingPosition.source_iff
#print axioms JumpStar.Matrix.sharp_position

#check HasseJump.AnchorOrder.Batch.reduceDigits
#print axioms HasseJump.AnchorOrder.Batch.reduceDigits
#check HasseJump.AnchorOrder.Batch.pts_reduceDigits
#print axioms HasseJump.AnchorOrder.Batch.pts_reduceDigits
#check HasseJump.AnchorOrder.Batch.finish_digits
#print axioms HasseJump.AnchorOrder.Batch.finish_digits
#check HasseJump.WeightedCNF.JumpReduction.withMail
#print axioms HasseJump.WeightedCNF.JumpReduction.withMail
#check HasseJump.WeightedCNF.JumpReduction.TotalMail
#print axioms HasseJump.WeightedCNF.JumpReduction.TotalMail
#check HasseJump.WeightedCNF.JumpReduction.total_of_bitPT
#print axioms HasseJump.WeightedCNF.JumpReduction.total_of_bitPT
#check HasseJump.WeightedCNF.JumpReduction.lift_mail
#print axioms HasseJump.WeightedCNF.JumpReduction.lift_mail
#check HasseJump.WeightedCNF.JumpReduction.pull_mail
#print axioms HasseJump.WeightedCNF.JumpReduction.pull_mail
#check HasseJump.WeightedCNF.JumpReduction.total_precompose
#print axioms HasseJump.WeightedCNF.JumpReduction.total_precompose
#check HasseJump.WeightedCNF.JumpReduction.TotalWord
#print axioms HasseJump.WeightedCNF.JumpReduction.TotalWord
#check HasseJump.WeightedCNF.JumpReduction.total_word
#print axioms HasseJump.WeightedCNF.JumpReduction.total_word
#check HasseJump.CountingPosition.Tape
#print axioms HasseJump.CountingPosition.Tape
#check HasseJump.CountingPosition.AddressRow
#print axioms HasseJump.CountingPosition.AddressRow
#check HasseJump.CountingPosition.addressRow
#print axioms HasseJump.CountingPosition.addressRow
#check HasseJump.CountingPosition.addresses
#print axioms HasseJump.CountingPosition.addresses
#check HasseJump.CountingPosition.sample
#print axioms HasseJump.CountingPosition.sample
#check HasseJump.CountingPosition.fillRow
#print axioms HasseJump.CountingPosition.fillRow
#check HasseJump.CountingPosition.fill
#print axioms HasseJump.CountingPosition.fill
#check HasseJump.CountingPosition.results
#print axioms HasseJump.CountingPosition.results
#check HasseJump.CountingPosition.tape
#print axioms HasseJump.CountingPosition.tape
#check HasseJump.CountingPosition.pts_addresses
#print axioms HasseJump.CountingPosition.pts_addresses
#check HasseJump.CountingPosition.fill_tape
#print axioms HasseJump.CountingPosition.fill_tape
#check HasseJump.CountingPosition.fill_size
#print axioms HasseJump.CountingPosition.fill_size
#check HasseJump.CountingPosition.sample_time
#print axioms HasseJump.CountingPosition.sample_time
#check HasseJump.CountingPosition.fillRow_time
#print axioms HasseJump.CountingPosition.fillRow_time
#check HasseJump.CountingPosition.fill_time
#print axioms HasseJump.CountingPosition.fill_time
#check HasseJump.WeightedCNF.JumpReduction.TapeCost
#print axioms HasseJump.WeightedCNF.JumpReduction.TapeCost
#check HasseJump.WeightedCNF.JumpReduction.tape_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_cost
#check HasseJump.CountingPosition.strip
#print axioms HasseJump.CountingPosition.strip
#check HasseJump.CountingPosition.strip_time
#print axioms HasseJump.CountingPosition.strip_time
#check HasseJump.CountingPosition.strip_eq
#print axioms HasseJump.CountingPosition.strip_eq
#check HasseJump.WeightedCNF.JumpReduction.tape_size
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_size
#check HasseJump.WeightedCNF.JumpReduction.tape_replies
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_replies
#check HasseJump.WeightedCNF.JumpReduction.TapeRun
#print axioms HasseJump.WeightedCNF.JumpReduction.TapeRun
#check HasseJump.WeightedCNF.JumpReduction.tape_run
#print axioms HasseJump.WeightedCNF.JumpReduction.tape_run
#check JumpStar.Matrix.oracle_bitPT
#print axioms JumpStar.Matrix.oracle_bitPT
#check JumpStar.Matrix.oracle_total
#print axioms JumpStar.Matrix.oracle_total
#check JumpStar.Matrix.sharp_mail
#print axioms JumpStar.Matrix.sharp_mail
#check JumpStar.Matrix.sharp_tape
#print axioms JumpStar.Matrix.sharp_tape

#check JumpStar.Matrix.sharp_flat
#print axioms JumpStar.Matrix.sharp_flat

#check HasseJump.CountingPosition.Flat.offset
#print axioms HasseJump.CountingPosition.Flat.offset
#check HasseJump.CountingPosition.Flat.layout
#print axioms HasseJump.CountingPosition.Flat.layout
#check HasseJump.CountingPosition.Flat.restore
#print axioms HasseJump.CountingPosition.Flat.restore
#check HasseJump.CountingPosition.Flat.layout_cons
#print axioms HasseJump.CountingPosition.Flat.layout_cons
#check HasseJump.CountingPosition.Flat.layout_flatten
#print axioms HasseJump.CountingPosition.Flat.layout_flatten
#check HasseJump.CountingPosition.Flat.restore_flatten
#print axioms HasseJump.CountingPosition.Flat.restore_flatten
#check HasseJump.CountingPosition.Flat.questions
#print axioms HasseJump.CountingPosition.Flat.questions
#check HasseJump.CountingPosition.Flat.lengths
#print axioms HasseJump.CountingPosition.Flat.lengths
#check HasseJump.CountingPosition.Flat.target
#print axioms HasseJump.CountingPosition.Flat.target
#check HasseJump.CountingPosition.Flat.question_length
#print axioms HasseJump.CountingPosition.Flat.question_length
#check HasseJump.CountingPosition.Flat.genuine
#print axioms HasseJump.CountingPosition.Flat.genuine
#check HasseJump.CountingPosition.Flat.questions_time
#print axioms HasseJump.CountingPosition.Flat.questions_time
#check HasseJump.CountingPosition.Flat.questions_size
#print axioms HasseJump.CountingPosition.Flat.questions_size
#check HasseJump.CountingPosition.Flat.target_size
#print axioms HasseJump.CountingPosition.Flat.target_size
#check HasseJump.CountingPosition.Flat.layout_time
#print axioms HasseJump.CountingPosition.Flat.layout_time
#check HasseJump.CountingPosition.Flat.restore_time
#print axioms HasseJump.CountingPosition.Flat.restore_time
#check HasseJump.WeightedCNF.withList
#print axioms HasseJump.WeightedCNF.withList
#check HasseJump.WeightedCNF.WordTable
#print axioms HasseJump.WeightedCNF.WordTable
#check HasseJump.WeightedCNF.WordTable.product
#print axioms HasseJump.WeightedCNF.WordTable.product
#check HasseJump.WeightedCNF.WordTable.fixed
#print axioms HasseJump.WeightedCNF.WordTable.fixed
#check HasseJump.WeightedCNF.WordTable.letters
#print axioms HasseJump.WeightedCNF.WordTable.letters
#check HasseJump.WeightedCNF.WordTable.sum_cost
#print axioms HasseJump.WeightedCNF.WordTable.sum_cost
#check HasseJump.WeightedCNF.WordTable.map_cost
#print axioms HasseJump.WeightedCNF.WordTable.map_cost
#check HasseJump.WeightedCNF.WordTable.bool_size
#print axioms HasseJump.WeightedCNF.WordTable.bool_size
#check HasseJump.WeightedCNF.WordTable.run
#print axioms HasseJump.WeightedCNF.WordTable.run
#check HasseJump.WeightedCNF.WordTable.recover
#print axioms HasseJump.WeightedCNF.WordTable.recover
#check HasseJump.WeightedCNF.JumpReduction.positions
#print axioms HasseJump.WeightedCNF.JumpReduction.positions
#check HasseJump.WeightedCNF.JumpReduction.positions_length
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_length
#check HasseJump.WeightedCNF.JumpReduction.positions_size
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_size
#check HasseJump.WeightedCNF.JumpReduction.positions_param
#print axioms HasseJump.WeightedCNF.JumpReduction.positions_param
#check HasseJump.WeightedCNF.JumpReduction.flat_table
#print axioms HasseJump.WeightedCNF.JumpReduction.flat_table
#check HasseJump.WeightedCNF.WordTable.evaluate
#print axioms HasseJump.WeightedCNF.WordTable.evaluate
#check HasseJump.WeightedCNF.WordTable.evaluate_correct
#print axioms HasseJump.WeightedCNF.WordTable.evaluate_correct
#check HasseJump.WeightedCNF.WordTable.evaluate_time
#print axioms HasseJump.WeightedCNF.WordTable.evaluate_time
#check HasseJump.WeightedCNF.WordTable.sublists
#print axioms HasseJump.WeightedCNF.WordTable.sublists
#check HasseJump.WeightedCNF.WordTable.substitute_rows
#print axioms HasseJump.WeightedCNF.WordTable.substitute_rows
#check HasseJump.WeightedCNF.WordTable.row_overhead
#print axioms HasseJump.WeightedCNF.WordTable.row_overhead
#check HasseJump.WeightedCNF.WordTable.substitute_iff
#print axioms HasseJump.WeightedCNF.WordTable.substitute_iff
#check HasseJump.WeightedCNF.WordTable.substitute
#print axioms HasseJump.WeightedCNF.WordTable.substitute
#check HasseJump.WeightedCNF.WordTable.substitute_of_size
#print axioms HasseJump.WeightedCNF.WordTable.substitute_of_size

#check JumpStar.Matrix.sharp_calls
#print axioms JumpStar.Matrix.sharp_calls
#check JumpStar.Matrix.sharp_depth
#print axioms JumpStar.Matrix.sharp_depth
#check HasseJump.WeightedCNF.CallTable
#print axioms HasseJump.WeightedCNF.CallTable
#check HasseJump.WeightedCNF.WordTable.calls
#print axioms HasseJump.WeightedCNF.WordTable.calls
#check HasseJump.WeightedCNF.CallTable.written_iff
#print axioms HasseJump.WeightedCNF.CallTable.written_iff
#check HasseJump.WeightedCNF.CallTable.sum_cost
#print axioms HasseJump.WeightedCNF.CallTable.sum_cost
#check HasseJump.WeightedCNF.CallTable.map_cost
#print axioms HasseJump.WeightedCNF.CallTable.map_cost
#check HasseJump.WeightedCNF.CallTable.run
#print axioms HasseJump.WeightedCNF.CallTable.run
#check HasseJump.WeightedCNF.CallTable.shape
#print axioms HasseJump.WeightedCNF.CallTable.shape
#check HasseJump.WeightedCNF.CallTable.merge
#print axioms HasseJump.WeightedCNF.CallTable.merge
#check HasseJump.WeightedCNF.CallTable.merge_correct
#print axioms HasseJump.WeightedCNF.CallTable.merge_correct
#check HasseJump.WeightedCNF.CallTable.merge_time
#print axioms HasseJump.WeightedCNF.CallTable.merge_time
#check HasseJump.WeightedCNF.CallTable.shape_time
#print axioms HasseJump.WeightedCNF.CallTable.shape_time
#check HasseJump.WeightedCNF.CallTable.shape_size_eq
#print axioms HasseJump.WeightedCNF.CallTable.shape_size_eq
#check HasseJump.WeightedCNF.CallTable.shape_size
#print axioms HasseJump.WeightedCNF.CallTable.shape_size
#check HasseJump.WeightedCNF.CallTable.expand
#print axioms HasseJump.WeightedCNF.CallTable.expand
#check HasseJump.WeightedCNF.CallTable.expand_length
#print axioms HasseJump.WeightedCNF.CallTable.expand_length
#check HasseJump.WeightedCNF.CallTable.expand_count
#print axioms HasseJump.WeightedCNF.CallTable.expand_count
#check HasseJump.WeightedCNF.CallTable.expand_time
#print axioms HasseJump.WeightedCNF.CallTable.expand_time
#check HasseJump.WeightedCNF.CallTable.substitute
#print axioms HasseJump.WeightedCNF.CallTable.substitute
#check HasseJump.WeightedCNF.DepthCode
#print axioms HasseJump.WeightedCNF.DepthCode
#check HasseJump.WeightedCNF.DepthCode.bool
#print axioms HasseJump.WeightedCNF.DepthCode.bool
#check HasseJump.WeightedCNF.DepthCode.fin
#print axioms HasseJump.WeightedCNF.DepthCode.fin
#check HasseJump.WeightedCNF.DepthCode.recode
#print axioms HasseJump.WeightedCNF.DepthCode.recode
#check HasseJump.WeightedCNF.DepthCode.pair
#print axioms HasseJump.WeightedCNF.DepthCode.pair
#check HasseJump.WeightedCNF.DepthCode.member
#print axioms HasseJump.WeightedCNF.DepthCode.member
#check HasseJump.WeightedCNF.DepthCode.list
#print axioms HasseJump.WeightedCNF.DepthCode.list
#check HasseJump.WeightedCNF.DepthTable
#print axioms HasseJump.WeightedCNF.DepthTable
#check HasseJump.WeightedCNF.WordTable.depths
#print axioms HasseJump.WeightedCNF.WordTable.depths
#check HasseJump.WeightedCNF.DepthTable.substitute
#print axioms HasseJump.WeightedCNF.DepthTable.substitute
#check HasseJump.WeightedCNF.DepthTable.written
#print axioms HasseJump.WeightedCNF.DepthTable.written
#check HasseJump.WeightedCNF.WordTable.substitute_of_depth
#print axioms HasseJump.WeightedCNF.WordTable.substitute_of_depth
#check HasseJump.WeightedCNF.Leaf.initial
#print axioms HasseJump.WeightedCNF.Leaf.initial
#check HasseJump.WeightedCNF.Leaf.binary
#print axioms HasseJump.WeightedCNF.Leaf.binary
#check HasseJump.WeightedCNF.Leaf.source
#print axioms HasseJump.WeightedCNF.Leaf.source
#check HasseJump.WeightedCNF.Leaf.first
#print axioms HasseJump.WeightedCNF.Leaf.first
#check HasseJump.WeightedCNF.Leaf.second
#print axioms HasseJump.WeightedCNF.Leaf.second
#check HasseJump.WeightedCNF.Leaf.start
#print axioms HasseJump.WeightedCNF.Leaf.start
#check HasseJump.WeightedCNF.Leaf.replace
#print axioms HasseJump.WeightedCNF.Leaf.replace
#check HasseJump.WeightedCNF.Leaf.solved
#print axioms HasseJump.WeightedCNF.Leaf.solved
#check HasseJump.WeightedCNF.Leaf.code
#print axioms HasseJump.WeightedCNF.Leaf.code
#check HasseJump.WeightedCNF.Leaf.long
#print axioms HasseJump.WeightedCNF.Leaf.long
#check HasseJump.WeightedCNF.Leaf.unwritten
#print axioms HasseJump.WeightedCNF.Leaf.unwritten
#check HasseJump.WeightedCNF.Leaf.separation
#print axioms HasseJump.WeightedCNF.Leaf.separation

#check JumpStar.Matrix.sharp_normalized
#print axioms JumpStar.Matrix.sharp_normalized
#check HasseJump.CountingPosition.Flat.limit
#print axioms HasseJump.CountingPosition.Flat.limit
#check HasseJump.CountingPosition.Flat.clip
#print axioms HasseJump.CountingPosition.Flat.clip
#check HasseJump.CountingPosition.Flat.clip_answer
#print axioms HasseJump.CountingPosition.Flat.clip_answer
#check HasseJump.CountingPosition.Flat.four_code
#print axioms HasseJump.CountingPosition.Flat.four_code
#check HasseJump.CountingPosition.Flat.clip_code
#print axioms HasseJump.CountingPosition.Flat.clip_code
#check HasseJump.CountingPosition.Flat.clip_time
#print axioms HasseJump.CountingPosition.Flat.clip_time
#check HasseJump.WeightedCNF.CallTable.normalize
#print axioms HasseJump.WeightedCNF.CallTable.normalize
#check HasseJump.WeightedCNF.CallTable.positions_iff
#print axioms HasseJump.WeightedCNF.CallTable.positions_iff

#check HasseJump.CountingPosition.Paired.even_size
#print axioms HasseJump.CountingPosition.Paired.even_size
#check HasseJump.CountingPosition.Paired.count_bound
#print axioms HasseJump.CountingPosition.Paired.count_bound
#check HasseJump.CountingPosition.Paired.span
#print axioms HasseJump.CountingPosition.Paired.span
#check HasseJump.CountingPosition.Paired.span_le
#print axioms HasseJump.CountingPosition.Paired.span_le
#check HasseJump.CountingPosition.Paired.span_square
#print axioms HasseJump.CountingPosition.Paired.span_square
#check HasseJump.CountingPosition.Paired.pts_span
#print axioms HasseJump.CountingPosition.Paired.pts_span
#check HasseJump.CountingPosition.Paired.Question
#print axioms HasseJump.CountingPosition.Paired.Question
#check HasseJump.CountingPosition.Paired.relevant
#print axioms HasseJump.CountingPosition.Paired.relevant
#check HasseJump.CountingPosition.Paired.pts_relevant
#print axioms HasseJump.CountingPosition.Paired.pts_relevant
#check HasseJump.CountingPosition.Paired.irrelevant
#print axioms HasseJump.CountingPosition.Paired.irrelevant
#check HasseJump.CountingPosition.Paired.relevant_limit
#print axioms HasseJump.CountingPosition.Paired.relevant_limit
#check HasseJump.CountingPosition.Paired.Key
#print axioms HasseJump.CountingPosition.Paired.Key
#check HasseJump.CountingPosition.Paired.key
#print axioms HasseJump.CountingPosition.Paired.key
#check HasseJump.CountingPosition.Paired.sameRows
#print axioms HasseJump.CountingPosition.Paired.sameRows
#check HasseJump.CountingPosition.Paired.sameRows_iff
#print axioms HasseJump.CountingPosition.Paired.sameRows_iff
#check HasseJump.CountingPosition.Paired.same
#print axioms HasseJump.CountingPosition.Paired.same
#check HasseJump.CountingPosition.Paired.same_iff
#print axioms HasseJump.CountingPosition.Paired.same_iff
#check HasseJump.CountingPosition.Paired.answer_eq
#print axioms HasseJump.CountingPosition.Paired.answer_eq
#check HasseJump.CountingPosition.Paired.bank
#print axioms HasseJump.CountingPosition.Paired.bank
#check HasseJump.CountingPosition.Paired.bank_keys
#print axioms HasseJump.CountingPosition.Paired.bank_keys
#check HasseJump.CountingPosition.Paired.bank_nodup
#print axioms HasseJump.CountingPosition.Paired.bank_nodup
#check HasseJump.CountingPosition.Paired.bank_mem
#print axioms HasseJump.CountingPosition.Paired.bank_mem
#check HasseJump.CountingPosition.Paired.pts_key
#print axioms HasseJump.CountingPosition.Paired.pts_key
#check HasseJump.CountingPosition.Paired.pts_same
#print axioms HasseJump.CountingPosition.Paired.pts_same
#check HasseJump.CountingPosition.Paired.pts_bank
#print axioms HasseJump.CountingPosition.Paired.pts_bank
#check HasseJump.CountingPosition.Paired.location
#print axioms HasseJump.CountingPosition.Paired.location
#check HasseJump.CountingPosition.Paired.plan
#print axioms HasseJump.CountingPosition.Paired.plan
#check HasseJump.CountingPosition.Paired.scatter
#print axioms HasseJump.CountingPosition.Paired.scatter
#check HasseJump.CountingPosition.Paired.bank_hit
#print axioms HasseJump.CountingPosition.Paired.bank_hit
#check HasseJump.CountingPosition.Paired.location_le
#print axioms HasseJump.CountingPosition.Paired.location_le
#check HasseJump.CountingPosition.Paired.scatter_correct
#print axioms HasseJump.CountingPosition.Paired.scatter_correct
#check HasseJump.CountingPosition.Paired.plan_size
#print axioms HasseJump.CountingPosition.Paired.plan_size
#check HasseJump.CountingPosition.Paired.pts_plan
#print axioms HasseJump.CountingPosition.Paired.pts_plan
#check HasseJump.CountingPosition.Paired.bank_sublist
#print axioms HasseJump.CountingPosition.Paired.bank_sublist
#check HasseJump.CountingPosition.Paired.bank_size
#print axioms HasseJump.CountingPosition.Paired.bank_size
#check HasseJump.CountingPosition.Paired.bank_clip
#print axioms HasseJump.CountingPosition.Paired.bank_clip
#check HasseJump.CountingPosition.Paired.scatter_time
#print axioms HasseJump.CountingPosition.Paired.scatter_time
#check HasseJump.CountingPosition.Paired.attains
#print axioms HasseJump.CountingPosition.Paired.attains
#check HasseJump.CountingPosition.Paired.least_width
#print axioms HasseJump.CountingPosition.Paired.least_width
#check HasseJump.CountingPosition.Paired.Valid
#print axioms HasseJump.CountingPosition.Paired.Valid
#check HasseJump.CountingPosition.Paired.restricted
#print axioms HasseJump.CountingPosition.Paired.restricted
#check HasseJump.CountingPosition.Paired.valid_code
#print axioms HasseJump.CountingPosition.Paired.valid_code
#check HasseJump.CountingPosition.Paired.negative
#print axioms HasseJump.CountingPosition.Paired.negative
#check HasseJump.CountingPosition.Paired.guardAt
#print axioms HasseJump.CountingPosition.Paired.guardAt
#check HasseJump.CountingPosition.Paired.guardAt_correct
#print axioms HasseJump.CountingPosition.Paired.guardAt_correct
#check HasseJump.CountingPosition.Paired.guardAt_time
#print axioms HasseJump.CountingPosition.Paired.guardAt_time
#check HasseJump.CountingPosition.Paired.guarded_time
#print axioms HasseJump.CountingPosition.Paired.guarded_time
#check HasseJump.CountingPosition.Paired.toRestricted
#print axioms HasseJump.CountingPosition.Paired.toRestricted
#check HasseJump.CountingPosition.Paired.forgetBound
#print axioms HasseJump.CountingPosition.Paired.forgetBound
#check HasseJump.CountingPosition.Paired.restricted_iff
#print axioms HasseJump.CountingPosition.Paired.restricted_iff
#check HasseJump.WeightedCNF.WordTable.distinct_positions
#print axioms HasseJump.WeightedCNF.WordTable.distinct_positions
#check HasseJump.WeightedCNF.CallTable.distinct_positions
#print axioms HasseJump.WeightedCNF.CallTable.distinct_positions
#check HasseJump.WeightedCNF.CallTable.distinct_iff
#print axioms HasseJump.WeightedCNF.CallTable.distinct_iff
#check HasseJump.CountingPosition.Paired.OrderData
#print axioms HasseJump.CountingPosition.Paired.OrderData
#check HasseJump.CountingPosition.Paired.matrices
#print axioms HasseJump.CountingPosition.Paired.matrices
#check HasseJump.CountingPosition.Paired.slots
#print axioms HasseJump.CountingPosition.Paired.slots
#check HasseJump.CountingPosition.Paired.batch
#print axioms HasseJump.CountingPosition.Paired.batch
#check HasseJump.CountingPosition.Paired.batch_keys
#print axioms HasseJump.CountingPosition.Paired.batch_keys
#check HasseJump.CountingPosition.Paired.batch_sum
#print axioms HasseJump.CountingPosition.Paired.batch_sum
#check HasseJump.CountingPosition.Paired.batch_length
#print axioms HasseJump.CountingPosition.Paired.batch_length
#check HasseJump.CountingPosition.Paired.batch_size
#print axioms HasseJump.CountingPosition.Paired.batch_size
#check HasseJump.CountingPosition.Paired.certified
#print axioms HasseJump.CountingPosition.Paired.certified
#check HasseJump.CountingPosition.Paired.erase_certified
#print axioms HasseJump.CountingPosition.Paired.erase_certified
#check HasseJump.CountingPosition.Paired.certified_code
#print axioms HasseJump.CountingPosition.Paired.certified_code
#check HasseJump.CountingPosition.Paired.certified_answers
#print axioms HasseJump.CountingPosition.Paired.certified_answers
#check HasseJump.WeightedCNF.CallTable.restricted_positions
#print axioms HasseJump.WeightedCNF.CallTable.restricted_positions
#check JumpStar.Matrix.sharp_distinct
#print axioms JumpStar.Matrix.sharp_distinct
#check JumpStar.Matrix.sharp_distinct_return
#print axioms JumpStar.Matrix.sharp_distinct_return
#check JumpStar.Matrix.sharp_restricted
#print axioms JumpStar.Matrix.sharp_restricted

section DistinctPositionAudit
open HasseJump HasseJump.AnchorOrder HasseJump.CountingPosition HasseTreedepth Param

example (n w : ℕ) :
    (∀ y : Four, fours.size y = 2*n → (countFour y).size ≤ w) ↔ Paired.span n ≤ w :=
  Paired.least_width n w

example (M : CostModel) :
    FPT M Paired.restricted ↔ FPTComputable M fours countFour := Paired.restricted_iff

#eval show IO Unit from do
  unless (List.range 6).map Paired.span == [1,1,2,3,5,7] &&
      Paired.scatter ([true,false],[0,1,2,3,1]) == [false,true,false,false,true] do
    throw (IO.userError "factorial bit width, zero sentinel, repetition or missing reply")

end DistinctPositionAudit

section CallTableAudit
open HasseTreedepth Param HasseJump.WeightedCNF

example {M : CostModel} {P : Problem} {T U : ParamProblem}
    {qs : P.base.I → List T.I} (r : CallTable M P T qs) (R : TTReduction M T U) :
    CallTable M P U (fun x => ((qs x).map R.queries).flatten) := r.substitute R

open HasseJump.CountingPosition.Flat in
example (q : HasseJump.AnchorOrder.Four × ℕ) :
    target.answer (clip q) = target.answer q ∧ csize (clip q) ≤ 16*(target.size q+1)^2 :=
  ⟨clip_answer q,clip_code q⟩

example (k : ℕ) : DepthCode (Fin k × List (List Bool)) :=
  (DepthCode.fin k).pair DepthCode.bool.list.list

example : CallTable treeModel Leaf.source Leaf.binary Leaf.second ∧
    FPT treeModel Leaf.binary ∧ ¬ WordTable treeModel Leaf.source Leaf.binary Leaf.second :=
  Leaf.separation treeModel

#eval show IO Unit from do
  unless Leaf.second 0 == [1] && Leaf.second 8 == [256] &&
      csize (Leaf.second 20) == 1048579 &&
      HasseJump.Clique.Verifier.PacketDepth.depth (enc (Leaf.second 20)) == 1 do
    throw (IO.userError "singleton size, value or depth")

end CallTableAudit

section FlatListAudit
open HasseJump.CountingPosition.Flat HasseTreedepth Param

example (ns : List ℕ) : (layout ns).flatten = List.range ns.sum := layout_flatten ns

example (xs : List (List Bool)) :
    restore (xs.map List.length) xs.flatten = xs := restore_flatten xs

example (xs : List (List Bool)) : csize xs = csize xs.flatten + 2*xs.length :=
  HasseJump.WeightedCNF.WordTable.row_overhead xs

#eval show IO Unit from do
  unless layout [2,0,3] == [[0,1],[],[2,3,4]] &&
      restore [2,0,3] [true,false,true] == [[true,false],[],[true,false,false]] &&
      restore [0,1] [false,true] == [[],[false]] do
    throw (IO.userError "flat offsets, empty rows or default bits")

end FlatListAudit

section UntaggedTapeAudit
open HasseJump HasseJump.AnchorOrder HasseTreedepth Param

example (qs : List Batch.Tagged) (y : CountingPosition.Tape) :
    csize (CountingPosition.fill qs y) ≤ 4 * csize qs :=
  CountingPosition.fill_size qs y

example (qs : List Batch.Tagged) :
    CountingPosition.fill qs (CountingPosition.tape qs) =
      (qs.map CountingPosition.expand).map CountingPosition.reply :=
  CountingPosition.fill_tape qs

#eval show IO Unit from do
  let y : CountingPosition.Tape := [[],[false,true],[true]]
  unless CountingPosition.sample y (1,1) == 1 && CountingPosition.sample y (0,0) == 0 &&
      CountingPosition.sample y (3,0) == 0 && CountingPosition.sample y (2,1) == 0 do
    throw (IO.userError "bit addresses or default false")

end UntaggedTapeAudit

section PositionAudit
open HasseJump HasseJump.AnchorOrder HasseTreedepth Param

example (M : CostModel) :
    FPT M (CountingPosition.problem fours countFour) ↔ FPTComputable M fours countFour :=
  CountingPosition.four_iff

example (qs : List Batch.Tagged) :
    csize ((qs.map CountingPosition.expand).map CountingPosition.reply) ≤ 4 * csize qs :=
  CountingPosition.replies_le qs

#eval show IO Unit from do
  unless ((List.range 7).map fun i => digit 2 18 i) == [0,1,0,0,1,0,0] &&
      CountingPosition.lookupSize ([1,0,1],2^100) == 104 do
    throw (IO.userError "zero padding or binary index size")

end PositionAudit

section WordOutputAudit
open HasseTreedepth Param HasseJump.AnchorOrder

example (M : CostModel) (h : FPTComputable M fours countFour) :
    FPTComputable M fours Batch.binaryAnswer := (Batch.counter_iff (M := M)).mpr h

example (a w : ℕ) (h : a.size ≤ w) :
    Batch.unpack (HasseJump.CountingEncode.write (a,w)) = a :=
  HasseJump.CountingEncode.unpack_write a w h

#eval show IO Unit from do
  unless HasseJump.CountingEncode.write (0,9) == [] &&
      HasseJump.CountingEncode.write (18,10) == [0,1,0,0,1] &&
      HasseJump.CountingEncode.write (18,4) == [0,1,0,0] do
    throw (IO.userError "significance filter on exact and truncated digits")

end WordOutputAudit

section BinaryMailAudit
open HasseJump.AnchorOrder HasseTreedepth Param

example (q : Batch.Tagged) : csize ([q,q].map Batch.bits) ≤ 2 * csize [q,q] :=
  Batch.mail_size [q,q]

example (M : CostModel) (h : FPTComputable M fours Batch.binaryAnswer) :
    FPTComputable M fours countFour := Batch.countFour_of_binary h

end BinaryMailAudit


#check JumpStar.Matrix.sharp_of_uniform
#print axioms JumpStar.Matrix.sharp_of_uniform
#check HasseJump.next_map
#print axioms HasseJump.next_map

section CompressionAudit
open HasseJump HasseTreedepth Param

example (P : Poset) (low : P.code.height ≤ 2) :
    PairProjection.test P.code = true ↔ KnownPairs P.code :=
  PairProjection.test_iff low

example (y : AnchorOrder.Four) :
    AnchorOrder.countFour y = PairProjection.countStars (PairProjection.compress y) ∧
      PairProjection.stars.param (PairProjection.compress y) ≤ AnchorOrder.fours.param y :=
  ⟨PairProjection.count_compress y,PairProjection.param_compress y⟩

example (M : CostModel) (h : FPTComputable M AnchorOrder.fours AnchorOrder.countFour) :
    FPTComputable M PairProjection.stars PairProjection.countStars :=
  PairProjection.equivalent.mp h

#eval show IO Unit from do
  let chain : PosetCode := ⟨6,fun i j =>
    decide (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ (j.val = i.val+1 ∨ j.val = i.val+3))⟩
  let cycle : PosetCode := ⟨4,fun i j => decide (i.val % 2 = 0 ∧ j.val % 2 = 1)⟩
  let odd : PosetCode := ⟨1,fun _ _ => false⟩
  let empty : PosetCode := ⟨0,fun _ _ => false⟩
  unless PairProjection.test chain && !(PairProjection.bit chain 0 2) &&
      (PairProjection.code chain).N == 3 &&
      HasseJump.entry (HasseTreedepth.Param.rowsOf (PairProjection.code chain).lt) 0 2 &&
      !PairProjection.test cycle && !PairProjection.test odd && PairProjection.test empty &&
      PairProjection.owners [2,0,3,5,4] == [0,1,2] do
    throw (IO.userError "pair projection, strict closure or deletion owners")

end CompressionAudit

#check HasseJump.PairProjection.generators
#print axioms HasseJump.PairProjection.generators
#check HasseJump.PairProjection.lift_count
#print axioms HasseJump.PairProjection.lift_count
#check HasseJump.PairProjection.consecutive
#print axioms HasseJump.PairProjection.consecutive
#check HasseJump.PairProjection.bit
#print axioms HasseJump.PairProjection.bit
#check HasseJump.PairProjection.code
#print axioms HasseJump.PairProjection.code
#check HasseJump.PairProjection.pts_code
#print axioms HasseJump.PairProjection.pts_code
#check HasseJump.PairProjection.Half
#print axioms HasseJump.PairProjection.Half
#check HasseJump.PairProjection.arc
#print axioms HasseJump.PairProjection.arc
#check HasseJump.PairProjection.reach
#print axioms HasseJump.PairProjection.reach
#check HasseJump.PairProjection.cover_arc
#print axioms HasseJump.PairProjection.cover_arc
#check HasseJump.PairProjection.EvenSize
#print axioms HasseJump.PairProjection.EvenSize
#check HasseJump.PairProjection.label
#print axioms HasseJump.PairProjection.label
#check HasseJump.PairProjection.arc_iff
#print axioms HasseJump.PairProjection.arc_iff
#check HasseJump.PairProjection.Private
#print axioms HasseJump.PairProjection.Private
#check HasseJump.PairProjection.ranked
#print axioms HasseJump.PairProjection.ranked
#check HasseJump.PairProjection.shallow
#print axioms HasseJump.PairProjection.shallow
#check HasseJump.PairProjection.relabel
#print axioms HasseJump.PairProjection.relabel
#check HasseJump.PairProjection.recognize
#print axioms HasseJump.PairProjection.recognize
#check HasseJump.PairProjection.project
#print axioms HasseJump.PairProjection.project
#check HasseJump.PairProjection.checkRow
#print axioms HasseJump.PairProjection.checkRow
#check HasseJump.PairProjection.test
#print axioms HasseJump.PairProjection.test
#check HasseJump.PairProjection.pts_test
#print axioms HasseJump.PairProjection.pts_test
#check HasseJump.PairProjection.test_iff
#print axioms HasseJump.PairProjection.test_iff
#check HasseJump.PairProjection.delta
#print axioms HasseJump.PairProjection.delta
#check HasseJump.PairProjection.potential
#print axioms HasseJump.PairProjection.potential
#check HasseJump.PairProjection.no_five
#print axioms HasseJump.PairProjection.no_five
#check HasseJump.PairProjection.Fan
#print axioms HasseJump.PairProjection.Fan
#check HasseJump.PairProjection.Move
#print axioms HasseJump.PairProjection.Move
#check HasseJump.PairProjection.destination
#print axioms HasseJump.PairProjection.destination
#check HasseJump.PairProjection.uniform_stars
#print axioms HasseJump.PairProjection.uniform_stars
#check HasseJump.PairProjection.project_stars
#print axioms HasseJump.PairProjection.project_stars
#check HasseJump.PairProjection.owners
#print axioms HasseJump.PairProjection.owners
#check HasseJump.PairProjection.owners_length
#print axioms HasseJump.PairProjection.owners_length
#check HasseJump.PairProjection.pts_owners
#print axioms HasseJump.PairProjection.pts_owners
#check HasseJump.PairProjection.owners_valid
#print axioms HasseJump.PairProjection.owners_valid
#check HasseJump.PairProjection.copy_edges
#print axioms HasseJump.PairProjection.copy_edges
#check HasseJump.PairProjection.deletion
#print axioms HasseJump.PairProjection.deletion
#check HasseJump.PairProjection.Uniform
#print axioms HasseJump.PairProjection.Uniform
#check HasseJump.PairProjection.stars
#print axioms HasseJump.PairProjection.stars
#check HasseJump.PairProjection.countStars
#print axioms HasseJump.PairProjection.countStars
#check HasseJump.PairProjection.compress
#print axioms HasseJump.PairProjection.compress
#check HasseJump.PairProjection.count_compress
#print axioms HasseJump.PairProjection.count_compress
#check HasseJump.PairProjection.size_compress
#print axioms HasseJump.PairProjection.size_compress
#check HasseJump.PairProjection.param_compress
#print axioms HasseJump.PairProjection.param_compress
#check HasseJump.PairProjection.pts_compress
#print axioms HasseJump.PairProjection.pts_compress
#check HasseJump.PairProjection.expand
#print axioms HasseJump.PairProjection.expand
#check HasseJump.PairProjection.pts_expand
#print axioms HasseJump.PairProjection.pts_expand
#check HasseJump.PairProjection.big
#print axioms HasseJump.PairProjection.big
#check HasseJump.PairProjection.small
#print axioms HasseJump.PairProjection.small
#check HasseJump.PairProjection.down
#print axioms HasseJump.PairProjection.down
#check HasseJump.PairProjection.up
#print axioms HasseJump.PairProjection.up
#check HasseJump.PairProjection.equivalent
#print axioms HasseJump.PairProjection.equivalent

#check HasseJump.PairProjection.width
#print axioms HasseJump.PairProjection.width

#check HasseJump.PairProjection.Envelope
#print axioms HasseJump.PairProjection.Envelope
#check HasseJump.PairProjection.send
#print axioms HasseJump.PairProjection.send
#check HasseJump.PairProjection.receive
#print axioms HasseJump.PairProjection.receive
#check HasseJump.PairProjection.round_trip
#print axioms HasseJump.PairProjection.round_trip
#check HasseJump.PairProjection.mail
#print axioms HasseJump.PairProjection.mail
#check HasseJump.PairProjection.pts_send
#print axioms HasseJump.PairProjection.pts_send
#check HasseJump.PairProjection.owner_set
#print axioms HasseJump.PairProjection.owner_set
#check HasseJump.PairProjection.owner_count
#print axioms HasseJump.PairProjection.owner_count
#check HasseJump.PairProjection.request_half
#print axioms HasseJump.PairProjection.request_half
#check HasseJump.WeightedCNF.JumpReduction.envelopes
#print axioms HasseJump.WeightedCNF.JumpReduction.envelopes
#check HasseJump.WeightedCNF.JumpReduction.Doubled
#print axioms HasseJump.WeightedCNF.JumpReduction.Doubled
#check HasseJump.WeightedCNF.JumpReduction.StarCost
#print axioms HasseJump.WeightedCNF.JumpReduction.StarCost
#check HasseJump.WeightedCNF.JumpReduction.star_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.star_cost
#check HasseJump.WeightedCNF.JumpReduction.star_parameters
#print axioms HasseJump.WeightedCNF.JumpReduction.star_parameters
#check JumpStar.Matrix.jobs_half
#print axioms JumpStar.Matrix.jobs_half
#check JumpStar.Matrix.sharp_stars
#print axioms JumpStar.Matrix.sharp_stars
#check JumpStar.Formula.star_parameters
#print axioms JumpStar.Formula.star_parameters
#check HasseJump.WeightedCNF.mem_clauses
#print axioms HasseJump.WeightedCNF.mem_clauses
#check HasseJump.WeightedCNF.membership
#print axioms HasseJump.WeightedCNF.membership
#check HasseJump.WeightedCNF.hardness
#print axioms HasseJump.WeightedCNF.hardness
#check HasseJump.AnchorOrder.query_spec
#print axioms HasseJump.AnchorOrder.query_spec
#check JumpStar.Matrix.flipInput
#print axioms JumpStar.Matrix.flipInput

#check HasseJump.PairProjection.Words
#print axioms HasseJump.PairProjection.Words
#check HasseJump.PairProjection.questions
#print axioms HasseJump.PairProjection.questions
#check HasseJump.PairProjection.replies
#print axioms HasseJump.PairProjection.replies
#check HasseJump.PairProjection.restore
#print axioms HasseJump.PairProjection.restore
#check HasseJump.PairProjection.replies_eq
#print axioms HasseJump.PairProjection.replies_eq
#check HasseJump.PairProjection.replies_size
#print axioms HasseJump.PairProjection.replies_size
#check HasseJump.PairProjection.restore_eq
#print axioms HasseJump.PairProjection.restore_eq
#check HasseJump.PairProjection.pts_questions
#print axioms HasseJump.PairProjection.pts_questions
#check HasseJump.PairProjection.pts_restore
#print axioms HasseJump.PairProjection.pts_restore
#check HasseJump.WeightedCNF.JumpReduction.ordinary
#print axioms HasseJump.WeightedCNF.JumpReduction.ordinary
#check HasseJump.WeightedCNF.JumpReduction.PlainCost
#print axioms HasseJump.WeightedCNF.JumpReduction.PlainCost
#check HasseJump.WeightedCNF.JumpReduction.plain_cost
#print axioms HasseJump.WeightedCNF.JumpReduction.plain_cost
#check HasseJump.WeightedCNF.JumpReduction.ordinary_parameters
#print axioms HasseJump.WeightedCNF.JumpReduction.ordinary_parameters

#check JumpStar.Matrix.sharp_plain
#print axioms JumpStar.Matrix.sharp_plain
#check JumpStar.Formula.ordinary_parameters
#print axioms JumpStar.Formula.ordinary_parameters

open HasseJump.PairProjection JumpStar.Formula in
example {w : ℕ} (x : HasseJump.WeightedCNF.Input w) :
    let r := x.val.1 + 1 + (2*x.val.1+1)^w
    (questions ((ask x).map send)).length = r ∧
      ∀ q ∈ questions ((ask x).map send), stars.param q = r^2+1 :=
  ordinary_parameters x

open HasseJump.PairProjection HasseJump in
#eval show IO Unit from do
  unless owners (doubleList []) == [] && owners (doubleList [0,4,4,7]) == [0,4,7] &&
      owners [1,2,5] == [0,1,2] do
    throw (IO.userError "paired, repeated or single-copy deletions")

open HasseTreedepth Param HasseJump.WeightedCNF HasseJump.PairProjection in
example (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.Doubled ∧ r.StarCost ∧
      ∀ x, (r.envelopes x).length ≤ r.bound (P.base.param x) ∧
        ∀ e ∈ r.envelopes x, stars.param e.2 ≤ (r.bound (P.base.param x))^2+1 ∧
          stars.size e.2 = HasseJump.AnchorOrder.fours.size e.1.2 / 2 :=
  JumpStar.Matrix.sharp_stars M P hP

open HasseJump.PairProjection JumpStar.Formula in
example {w : ℕ} (x : HasseJump.WeightedCNF.Input w) :
    let r := x.val.1 + 1 + (2*x.val.1+1)^w
    ((ask x).map send).length = r ∧ ∀ e ∈ (ask x).map send, stars.param e.2 = r^2+1 :=
  star_parameters x

#check HasseJump.PairProjection.Intrinsic.pack
#print axioms HasseJump.PairProjection.Intrinsic.pack
#check HasseJump.PairProjection.Intrinsic.pack_hits
#print axioms HasseJump.PairProjection.Intrinsic.pack_hits
#check HasseJump.PairProjection.Intrinsic.pack_bound
#print axioms HasseJump.PairProjection.Intrinsic.pack_bound
#check HasseJump.PairProjection.Intrinsic.pts_pack
#print axioms HasseJump.PairProjection.Intrinsic.pts_pack
#check HasseJump.PairProjection.Intrinsic.Fits
#print axioms HasseJump.PairProjection.Intrinsic.Fits
#check HasseJump.PairProjection.Intrinsic.fits_iff
#print axioms HasseJump.PairProjection.Intrinsic.fits_iff
#check HasseJump.PairProjection.Intrinsic.distance
#print axioms HasseJump.PairProjection.Intrinsic.distance
#check HasseJump.PairProjection.Intrinsic.attained
#print axioms HasseJump.PairProjection.Intrinsic.attained
#check HasseJump.PairProjection.Intrinsic.distance_le
#print axioms HasseJump.PairProjection.Intrinsic.distance_le
#check HasseJump.PairProjection.Intrinsic.patterns
#print axioms HasseJump.PairProjection.Intrinsic.patterns
#check HasseJump.PairProjection.Intrinsic.pattern_size
#print axioms HasseJump.PairProjection.Intrinsic.pattern_size
#check HasseJump.PairProjection.Intrinsic.hits_iff
#print axioms HasseJump.PairProjection.Intrinsic.hits_iff
#check HasseJump.PairProjection.Intrinsic.pts_patterns
#print axioms HasseJump.PairProjection.Intrinsic.pts_patterns
#check HasseJump.PairProjection.Intrinsic.selection
#print axioms HasseJump.PairProjection.Intrinsic.selection
#check HasseJump.PairProjection.Intrinsic.valid
#print axioms HasseJump.PairProjection.Intrinsic.valid
#check HasseJump.PairProjection.Intrinsic.fits_selection
#print axioms HasseJump.PairProjection.Intrinsic.fits_selection
#check HasseJump.PairProjection.Intrinsic.selection_bounds
#print axioms HasseJump.PairProjection.Intrinsic.selection_bounds
#check HasseJump.PairProjection.Intrinsic.pts_selection
#print axioms HasseJump.PairProjection.Intrinsic.pts_selection
#check HasseJump.PairProjection.Intrinsic.supply
#print axioms HasseJump.PairProjection.Intrinsic.supply
#check HasseJump.PairProjection.Intrinsic.strip
#print axioms HasseJump.PairProjection.Intrinsic.strip
#check HasseJump.PairProjection.Intrinsic.pts_supply
#print axioms HasseJump.PairProjection.Intrinsic.pts_supply
#check HasseJump.PairProjection.Intrinsic.pts_strip
#print axioms HasseJump.PairProjection.Intrinsic.pts_strip
#check HasseJump.PairProjection.Intrinsic.strip_le
#print axioms HasseJump.PairProjection.Intrinsic.strip_le
#check HasseJump.PairProjection.Intrinsic.orders
#print axioms HasseJump.PairProjection.Intrinsic.orders
#check HasseJump.PairProjection.Intrinsic.problem
#print axioms HasseJump.PairProjection.Intrinsic.problem
#check HasseJump.PairProjection.Intrinsic.provide
#print axioms HasseJump.PairProjection.Intrinsic.provide
#check HasseJump.PairProjection.Intrinsic.forget
#print axioms HasseJump.PairProjection.Intrinsic.forget
#check HasseJump.PairProjection.Intrinsic.counter_iff
#print axioms HasseJump.PairProjection.Intrinsic.counter_iff
#check HasseJump.PairProjection.Intrinsic.four_iff
#print axioms HasseJump.PairProjection.Intrinsic.four_iff
#check JumpStar.Matrix.bareReplies
#print axioms JumpStar.Matrix.bareReplies
#check JumpStar.Matrix.bare_eq
#print axioms JumpStar.Matrix.bare_eq
#check JumpStar.Matrix.sharp_bare
#print axioms JumpStar.Matrix.sharp_bare
#check JumpStar.Matrix.hiddenReplies
#print axioms JumpStar.Matrix.hiddenReplies
#check JumpStar.Matrix.hidden_eq
#print axioms JumpStar.Matrix.hidden_eq
#check JumpStar.Matrix.sharp_hidden
#print axioms JumpStar.Matrix.sharp_hidden
#check JumpStar.Matrix.sharp_of_intrinsic
#print axioms JumpStar.Matrix.sharp_of_intrinsic
#check HasseJump.PairProjection.Hidden.Input
#print axioms HasseJump.PairProjection.Hidden.Input
#check HasseJump.PairProjection.Hidden.instCodeInput
#print axioms HasseJump.PairProjection.Hidden.instCodeInput
#check HasseJump.PairProjection.Hidden.Admits
#print axioms HasseJump.PairProjection.Hidden.Admits
#check HasseJump.PairProjection.Hidden.distance
#print axioms HasseJump.PairProjection.Hidden.distance
#check HasseJump.PairProjection.Hidden.attained
#print axioms HasseJump.PairProjection.Hidden.attained
#check HasseJump.PairProjection.Hidden.halve
#print axioms HasseJump.PairProjection.Hidden.halve
#check HasseJump.PairProjection.Hidden.double
#print axioms HasseJump.PairProjection.Hidden.double
#check HasseJump.PairProjection.Hidden.halve_le
#print axioms HasseJump.PairProjection.Hidden.halve_le
#check HasseJump.PairProjection.Hidden.double_le
#print axioms HasseJump.PairProjection.Hidden.double_le
#check HasseJump.PairProjection.Hidden.double_bounds
#print axioms HasseJump.PairProjection.Hidden.double_bounds
#check HasseJump.PairProjection.Hidden.pts_halve
#print axioms HasseJump.PairProjection.Hidden.pts_halve
#check HasseJump.PairProjection.Hidden.pts_double
#print axioms HasseJump.PairProjection.Hidden.pts_double
#check HasseJump.PairProjection.Hidden.orders
#print axioms HasseJump.PairProjection.Hidden.orders
#check HasseJump.PairProjection.Hidden.count
#print axioms HasseJump.PairProjection.Hidden.count
#check HasseJump.PairProjection.Hidden.problem
#print axioms HasseJump.PairProjection.Hidden.problem
#check HasseJump.PairProjection.Hidden.toOrdinary
#print axioms HasseJump.PairProjection.Hidden.toOrdinary
#check HasseJump.PairProjection.Hidden.fromOrdinary
#print axioms HasseJump.PairProjection.Hidden.fromOrdinary
#check HasseJump.PairProjection.Hidden.counter_iff
#print axioms HasseJump.PairProjection.Hidden.counter_iff
#check HasseJump.PairProjection.Hidden.four_iff
#print axioms HasseJump.PairProjection.Hidden.four_iff
#check JumpStar.Matrix.sharp_of_hidden
#print axioms JumpStar.Matrix.sharp_of_hidden

section IntrinsicAudit
open HasseTreedepth Param HasseJump.PairProjection

example (p : Poset) : Intrinsic.distance p ≤ Hidden.distance (Hidden.double p).val ∧
    Hidden.distance (Hidden.double p).val ≤ 2 * Intrinsic.distance p :=
  Hidden.double_bounds p

example (p : Poset) :
    Intrinsic.distance p ≤ (Intrinsic.selection p).length ∧
    (Intrinsic.selection p).length ≤ 4 * Intrinsic.distance p :=
  Intrinsic.selection_bounds p

#eval show IO Unit from do
  unless Intrinsic.pack [[0,1,2,2],[2,3,4,4],[3,4,5,6]] == [3,4,5,6,0,1,2,2] do
    throw (IO.userError "packing must skip the overlapping middle row")
  let path : Poset := {
    code := ⟨4,fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2)⟩
    isPoset := by
      change IsStrictOrder (Fin 4)
        (fun x y => decide (x.val < 2 ∧ 2 ≤ y.val ∧ y.val ≤ x.val + 2) = true)
      refine { irrefl := ?_, trans := ?_ }
      · intro i h
        obtain ⟨a,b,_⟩ := of_decide_eq_true h
        exact (Nat.not_lt_of_ge b) a
      · intro i j k h g
        exact ((Nat.not_lt_of_ge (of_decide_eq_true h).2.1) (of_decide_eq_true g).1).elim }
  unless Intrinsic.selection path == [0,1,2,3] do
    throw (IO.userError "alternating four-vertex obstruction")

end IntrinsicAudit

#eval show CoreM Unit from do
  let env ← getEnv
  let joint := [`JumpStarOracle, `JumpStarClique, `JumpStarBatch, `JumpStarRecovery,
    `JumpStarGraph, `JumpStarLists, `JumpStarNames, `JumpStarEmit, `JumpStarCost, `JumpStarReduction,
    `JumpStarDecision, `JumpStarDivisor, `JumpStarTests, `JumpStarTruthTable, `JumpStarTranscript, `JumpStarShared,
    `JumpStarCounting, `JumpStarEncode, `JumpStarPosition, `JumpStarMail, `JumpStarTape, `JumpStarFlat, `JumpStarCalls, `JumpStarDistinct,
    `JumpStarFormula, `JumpStarResidues, `JumpStarResidueCost, `JumpStarUniform, `JumpStarIntrinsic]
  let mut companion := 0
  let mut current := 0
  let mut proofs := 0
  let mut declarations := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name.toString.startsWith "JumpStar" && !(joint.contains name) then
      throwError "Unlisted joint module {name}"
    if (`MathProofs).isPrefixOf name || joint.contains name then
      if joint.contains name then
        proofs := proofs + 1
      else if (`MathProofs.HasseStarForest).isPrefixOf name then
        companion := companion + 1
      else
        current := current + 1
      for n in data.constNames do
        if (← getConstInfo n) matches .axiomInfo _ then
          throwError "Project axiom {n} in {name}"
        for a in (← collectAxioms n) do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Nonstandard dependency {a} from {n} in {name}"
      declarations := declarations + data.constNames.size
      IO.println s!"checked {name} {data.constNames.size}"
  if current != 217 || companion != 30 || proofs != joint.length || declarations == 0 then
    throwError "Expected 217 local, 30 companion and 29 joint modules, found {current}, {companion}, {proofs}"
  IO.println s!"local={current} companion={companion} joint={proofs} declarations={declarations}"

open HasseJump.WeightedCNF in
example {w : ℕ} (hw : 1 ≤ w) (x : Input w) :
    JumpStar.Formula.read (x,(JumpStar.Formula.ask x).map HasseJump.AnchorOrder.Batch.answered) =
      (weighted w).value x := JumpStar.Formula.correct hw x

open HasseTreedepth Param JumpStar.Matrix in
example (M : CostModel) (h : FPTComputable M HasseJump.AnchorOrder.fours
    HasseJump.AnchorOrder.countFour) : FPTComputable M JumpStar.Matrix.problem
    JumpStar.Matrix.answer := clique_fpt h

noncomputable section
open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (M : CostModel) : TTReduction M clique divFour := primeReduction M
end

open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPT treeModel divFour) : ∀ P, W1 treeModel P → FPT treeModel P :=
  w1_of_divisibility h

open HasseTreedepth Param JumpStar.Matrix in
example (M : CostModel) :
    ∃ u v, M.Runs jobs u ∧ M.Runs readCount v ∧
      PolyIn (fun x => u x + v (x,transcript x) + csize (jobs x)) (fun x => x.2.m+x.1) ∧
      ∀ x, readCount (x,transcript x) = JumpStar.Matrix.answer x :=
  countReduction M

open HasseTreedepth.Param JumpStar.Matrix in
#eval show IO Unit from do
  let g : GraphCode := ⟨0,fun _ _ => false⟩
  unless packet (2,g) == (2,491,5,131,[(0,1,131),(1,5,110),(1,5,111)]) do
    throw (IO.userError "empty matrix with two colours")
  unless pairs 3 == [(0,1),(0,2),(1,2)] &&
      arcs 2 [[true,true],[false,false]] == [(0,1),(1,0)] do
    throw (IO.userError "pair order, loop or asymmetric adjacency")
  let names : List JumpStar.Matrix.Key :=
    [(0,0,0,0),(1,1,0,1),(2,1,3,0),(2,2,3,0),(3,1,0,0),(4,1,1,0),(5,1,0,0)]
  unless names.map (JumpStar.Matrix.emit 3 3 5 7 11 13 17 (pairs 3)) ==
      [(0,1,334),(2,5,138),(2,3,258),(3,10,224),(5,7,23),(5,9,115),(8,10,82)] do
    throw (IO.userError "synthetic item arithmetic or carry destination")
  IO.println "matrix convention, pair order, six item families, both carries and threshold"

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix in
example (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    Nonempty (JumpReduction M P) := sharp_hard M P hP

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPTComputable treeModel fours countFour) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  sharp_of_four h

open HasseTreedepth Param HasseJump.WeightedCNF in
example (h : FPTComputable treeModel HasseJump.Modulator.forests HasseJump.Modulator.countTarget) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  JumpStar.Matrix.sharp_of_five h

open HasseTreedepth Param in
example (h : FPTComputable treeModel HasseJump.Modulator.forests HasseJump.Modulator.countTarget) :
    ∀ P, W1 treeModel P → FPT treeModel P :=
  JumpStar.Matrix.w1_of_five h

open HasseTreedepth Param HasseJump.WeightedCNF JumpStar.Matrix HasseJump.AnchorOrder in
example (h : FPTComputable treeModel divFour.toParameterized residue) :
    ∀ P, SharpW1 treeModel P → FPTComputable treeModel P.base P.value :=
  sharp_of_residues h

open HasseTreedepth Param JumpStar.Matrix HasseJump.AnchorOrder in
example (x : JumpStar.Matrix.Input) :
    readPrimes (x,(primeJobs x).map returned) = JumpStar.Matrix.answer x :=
  readPrimes_eq x
