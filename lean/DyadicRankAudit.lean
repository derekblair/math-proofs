import Lean.Util.CollectAxioms
import MathProofs.DyadicRank

/-! Statement checks on neighbor-set inputs and an exhaustive declaration audit. -/
open DyadicRank
open scoped Classical
#print axioms DyadicRank.Tape.Formula.value_collect
#print axioms DyadicRank.Tape.Formula.size_collect
#print axioms DyadicRank.Sieve.Pinned.pair_simple
#print axioms DyadicRank.Sieve.Pinned.Discovery.mem_expand
#print axioms DyadicRank.Sieve.Pinned.Discovery.expand_nodup
#print axioms DyadicRank.Sieve.Pinned.Discovery.expand_length
#print axioms DyadicRank.Sieve.Pinned.Discovery.ids
#print axioms DyadicRank.Sieve.Pinned.Discovery.keys_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.mem_keys
#print axioms DyadicRank.Sieve.Pinned.Discovery.events_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.prepare_cost
#print axioms DyadicRank.Sieve.Pinned.Discovery.keys_length
#print axioms DyadicRank.Sieve.Pinned.Discovery.keys_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.events_total
#print axioms DyadicRank.Sieve.Pinned.Discovery.read_record
#print axioms DyadicRank.Sieve.Pinned.Discovery.record_indexed
#print axioms DyadicRank.Sieve.Pinned.Discovery.group_indexed
#print axioms DyadicRank.Sieve.Pinned.Discovery.mem_group
#print axioms DyadicRank.Sieve.Pinned.Discovery.group_nodup
#print axioms DyadicRank.Sieve.Pinned.Discovery.bucket_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.enough_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.offer_keys
#print axioms DyadicRank.Sieve.Pinned.Discovery.offer_images
#print axioms DyadicRank.Sieve.Pinned.Discovery.ends_nodup
#print axioms DyadicRank.Sieve.Pinned.Discovery.mem_ends
#print axioms DyadicRank.Sieve.Pinned.Discovery.payload_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.stage_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.scan_keys
#print axioms DyadicRank.Sieve.Pinned.Discovery.scan_payload
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.count
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.image_count
#print axioms DyadicRank.Sieve.Pinned.Discovery.scan_cost
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_cost
#print axioms DyadicRank.Sieve.Pinned.Discovery.touched_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_positive
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.discover_space
#print axioms DyadicRank.Tape.Formula.Reorders.refl
#print axioms DyadicRank.Tape.Formula.Reorders.binary
#print axioms DyadicRank.Tape.Formula.collect_peak_iff
#print axioms DyadicRank.Tape.Formula.collect_simple_iff
#print axioms DyadicRank.Tape.Formula.reorders_gather
#print axioms DyadicRank.Sieve.Pinned.Discovery.injectList_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.tree
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.each
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.value
#print axioms DyadicRank.Sieve.Pinned.Discovery.nodes_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.depth
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.bounds
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.measure
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.allocate_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.body
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.sweep_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.feed
#print axioms DyadicRank.Sieve.Pinned.walkProfile_spec
#print axioms DyadicRank.Sieve.Pinned.walkProfile_sum
#print axioms DyadicRank.Sieve.Pinned.walkLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeWalks_spec
#print axioms DyadicRank.Sieve.Pinned.programLimit_degree
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.expand_sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.fuse_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.expand_pattern
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.expand_shape
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.reversePush_list
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.reversePush_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.width_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.imageWalk_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.readImages_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.rowCode_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.loop_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.lower_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.program_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.loops_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.visit_count
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.iteration_count
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.block_count
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.stream_count
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.build_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.build_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.coefficients_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.records_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.visit_pulse
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.survey_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.provision_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.provisionJobs_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.visit_send
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.writeJob_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.writeJob_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.runJob_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.runJobs_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.sweepJobs_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.sweepJobs_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.feed_good
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.instructions_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.reads_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.jobSpace_turn
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.instructions_turn
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.space_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.instructions
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.reads
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.reads_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.resident_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.scan_sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.arrayFee_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Template.arrayFee_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.buckets_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Covers.passFee_le
#print axioms DyadicRank.Sieve.Pinned.templateProfile_spec
#print axioms DyadicRank.Sieve.Pinned.templateProfile_sum
#print axioms DyadicRank.Sieve.Pinned.templateLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeTemplate_spec
#print axioms DyadicRank.Radix.PrimeTape.split_concat
#print axioms DyadicRank.Sieve.Pinned.feed_common_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.vertex_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.fields_headWord
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.unpack_packHead
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.directory_length
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.contents_length
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.contents_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.lengths_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.counts_degree
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.payload_degree
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.holds_of_lists
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.appendImages_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.loadRow_at
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.loadRow_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.appendJob_at
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.write_at
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.high_program
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.appendJob_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.write_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.packJobs_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.stock_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.stock_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.stockCost_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.descend_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.readBack_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.runBlock_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.interpret_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.issue_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passCost_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passCost_cons
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passCost_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.walk_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.pass_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.pass_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.pass_good
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.lengthAt_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.lengthAt_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passCost_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.depthAt_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.runAt_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.runAt_mono
#print axioms DyadicRank.Sieve.Pinned.packedProfile_spec
#print axioms DyadicRank.Sieve.Pinned.packedProfile_sum
#print axioms DyadicRank.Sieve.Pinned.packedLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writePacked_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.iteration_counted
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passCost_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.opening_add
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.packedLimit_split
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.accepted_sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.nodeCount_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.partition
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.touched_nodes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.loopless_nodes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.cell_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.unpack_cell
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.unpack_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.decode_node
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.nodeAt_push
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.pairs_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.blank_start
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.lookup_set
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Chain.bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Chain.push
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Represents.insert
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.fold_sources
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.accepted_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.fold_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.gather_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.lookup_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.threshold_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.retreat_lt
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.follow_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Pending.next
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.flush_out
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.flush_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Represents.pending
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Represents.live_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.ids_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.Represents.segment
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.drain_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.arcs_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.row_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.fold_fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.gather_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.nodes_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.price_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.price_positive
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.price_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.empty_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.process_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.write_append
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.stream_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.load_spec
#print axioms DyadicRank.Sieve.Pinned.linkedProfile_eq
#print axioms DyadicRank.Sieve.Pinned.linkedProfile_spec
#print axioms DyadicRank.Sieve.Pinned.linkedProfile_sum
#print axioms DyadicRank.Sieve.Pinned.linkedLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeLinked_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.ascend_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.vertices_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.descend_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.reverse_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.read_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.keep_pack
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.keys_keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.fresh_start
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.mark_set
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Written.fresh
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.take_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.copy_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.spool_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.ingest_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.raw_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.fits_total
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.bounds_set
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Stores.extend
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Written.size_data
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Written.stores
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.arcs_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.arcs_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.initial_pending
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Pending.next
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Pending.finish
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.build_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.read_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.collect_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.collect_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.release_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.step_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.loop_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.sweep_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.price_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.price_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.source_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.load_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.load_total
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.Installed.bits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.index_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.spool_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.build_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.destination_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.empty_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Neighbor.sweep_space
#print axioms DyadicRank.Sieve.Pinned.neighborProfile_eq
#print axioms DyadicRank.Sieve.Pinned.neighborProfile_spec
#print axioms DyadicRank.Sieve.Pinned.neighborProfile_sum
#print axioms DyadicRank.Sieve.Pinned.neighborLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeNeighbors_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeNeighbors_total
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.accept_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.place_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.index_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.source_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.entry_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.allowed_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.eligible_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.images_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.row_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.arcs_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.walks_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.nodes_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.touches_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.price_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.price_gap
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.pending_next
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.pending_rows
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.growth
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.prefix_sizes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.high_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.high_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.high_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.high_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.depth_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.covers
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.load_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.loaded
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.packing_gap
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.destination_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.empty_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.build_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.sweep_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.allowance_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.empty_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.empty_images
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.empty_entry
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.empty_load
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.grow_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Forward.resize_spec
#print axioms DyadicRank.Sieve.Pinned.forwardProfile_empty
#print axioms DyadicRank.Sieve.Pinned.forwardProfile_spec
#print axioms DyadicRank.Sieve.Pinned.forwardLimit_degree
#print axioms DyadicRank.Sieve.Pinned.forwardProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeForward_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.relocate_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.exact_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.Exact.next
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.Exact.requests
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.enlarge_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.start_holds
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.reserve_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.store_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.accept_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.fold_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.initial_matches
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.row_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.place_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.rows_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.build_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.source_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.read_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.collect_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.sweep_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.length_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.totals
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.fee_balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.surcharge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.zero_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.Exact.recover
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.Exact.widths
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.surcharge_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.staged_comparison
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.build_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.sweep_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.empty_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.load_eq
#print axioms DyadicRank.Sieve.Pinned.growthProfile_eq
#print axioms DyadicRank.Sieve.Pinned.growthProfile_empty
#print axioms DyadicRank.Sieve.Pinned.growthProfile_spec
#print axioms DyadicRank.Sieve.Pinned.growthLimit_degree
#print axioms DyadicRank.Sieve.Pinned.growthProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeGrowth_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.fold_visits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.loopless_row
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.stored_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.distance_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.read_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.span_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.volume_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.measure_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.survey_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.survey_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.clip_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.countSpan_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.countRow_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.counted_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.reset_tracks
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Tracks.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Tracks.segment
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.begin_models
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Models.sized
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Models.link
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Models.visit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.fold_models
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.collect_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.represents
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.chain_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.release_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.step_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.loop_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.reserve_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.run_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.sweep_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.loopless_cursor
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.slots_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.payload
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.payload_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.sweep_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.zero_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.fee_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.fee_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.surcharge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.limit_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.load_eq
#print axioms DyadicRank.Sieve.Pinned.scratchProfile_eq
#print axioms DyadicRank.Sieve.Pinned.scratchProfile_empty
#print axioms DyadicRank.Sieve.Pinned.scratchProfile_spec
#print axioms DyadicRank.Sieve.Pinned.scratchLimit_degree
#print axioms DyadicRank.Sieve.Pinned.scratchProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeScratch_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Linked.foldChain_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Scratch.Models.pending
#print axioms DyadicRank.Sieve.Pinned.Discovery.Growth.block_balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.empty_stores
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.segment
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.totals
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.accept_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.row_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.emit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.written
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.flush_out
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.flush_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.release_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.pair_fold
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.step_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.loop_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.initial_ready
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.sweep_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.read_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.put_charge
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.charge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.output_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Written.lengths
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.surcharge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.empty_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.limit_degree
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.Stores.mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.split_lengths
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.prefix_written
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.header_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.image_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.header_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.image_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.sweep_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.zero_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.price_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.packing_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.load_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.finish_eq
#print axioms DyadicRank.Sieve.Pinned.destinationProfile_eq
#print axioms DyadicRank.Sieve.Pinned.destinationProfile_empty
#print axioms DyadicRank.Sieve.Pinned.destinationProfile_spec
#print axioms DyadicRank.Sieve.Pinned.destinationLimit_degree
#print axioms DyadicRank.Sieve.Pinned.destinationProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeDestination_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passTo_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Destination.dispatch_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.count_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.measure_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.fits_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.least
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.reset_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.Prefix.segment
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.Prefix.store
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.Prefix.append
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.emit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.written
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.nonempty_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.output_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.output_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.Written.lengths
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.scan_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.extra_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.surcharge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.tails
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.sweep_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.bill_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.load_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.load_none_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.read_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.packing_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.fresh_sizes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.fresh_enough
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.fresh_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.provision_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.provision_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.finish_add
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.finish_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.solve_none_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.solve_eq
#print axioms DyadicRank.Sieve.Pinned.reservation_spec
#print axioms DyadicRank.Sieve.Pinned.reservedProfile_spec
#print axioms DyadicRank.Sieve.Pinned.reservedProfile_sum
#print axioms DyadicRank.Sieve.Pinned.reservedLimit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeReserved_spec
#print axioms DyadicRank.Sieve.Pinned.reservedProfile_balance
#print axioms DyadicRank.Sieve.Pinned.reserved_vs_growth
#print axioms DyadicRank.Sieve.Pinned.reservedProfile_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.passFrom_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.replayFrom_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.stage_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Reservation.packingLengths_eq
#print axioms DyadicRank.Sieve.Pinned.reservation_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.bump_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.bump_reserve
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.claim_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.claim_ends
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.claim_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.open_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.window
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.request_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.room_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fill_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fill_ends
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.load_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.load_none_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.issued_valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.release_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Restored.valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Restored.room
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Restored.trans
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.issued_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Live.restore
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Live.read_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.restored_read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fits_demand
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fits_peak
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Restored.fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fits_outer
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.fits_inner
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.pop_outer
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.idle_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.success
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.failure
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.sequence
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.space_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.overflow
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.capacity
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.charge_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.packing_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.finish_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.finish_restored
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.solve_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.evaluate_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.solve_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.solve_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.solve_sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.call_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.Spec.nested
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.limit_degree
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writePool_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.vs_fresh
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.three_jobs
#print axioms DyadicRank.Sieve.Pinned.Discovery.Pool.empty_price

#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.search_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.search_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.block
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.search_reads
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.mark_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.blank
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ledger.insert
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ledger.erase
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.init_slot
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.init_valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.slot_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.edit_slot
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Keeps.trans
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.release_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.release_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.release_twice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.clear_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.vacant_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.test_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.found
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.least
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.reuse
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Site.room
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.install_edit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.install_valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.install_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.install_keeps
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.placed
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.acquire_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.acquire_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.acquire_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.acquire_again
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.footprint
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Placed.bits_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Freed.bits_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.searchFee_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.search_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.probes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.charge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.finish_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.result
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.sum
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Keeps.refl
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.next_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.trace_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.after
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.enough
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Placed.charge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.budget_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.returned
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Returned.bits_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.solve_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.solve_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeBitmap_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.counts_order
#print axioms DyadicRank.Sieve.Pinned.Discovery.Packed.order_fit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ledger.gap
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ledger.reads_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.capacity_succ
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.vacancy_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.barrier_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ledger.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.capacity_sharp
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.walks_within
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.zero_within
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.available
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.place
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.free
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.fill_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.fillFee_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.stock_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.provision_none
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.provision_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.bits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.inspectSlots_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.selectSlot_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.selectSlot_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.full_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.pickLimit_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.selectSlot_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.allocate_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.allocate_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.allocate_none
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.release
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.runOne_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.run_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Resident.survives
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Issued.charge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.intervalFee_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Ready.restore
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.serve_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.serve_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.runQuery_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.universal_ports
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.universal_within
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.start_ready
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Returned.not_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.freshQuery_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.batch_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.startBatch_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeProvisioned_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeUniversal_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.occupied_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.occupancy
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.refuse_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.retire_idle
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.page_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.page_acquire
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.page_charge
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Suffix.empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Suffix.take
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Suffix.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.here
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.away
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.edit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.room
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.numberPages_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.page_bits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.makePages_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.openPage
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.allBusy
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Sound.rejected
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.close_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.closePage
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Sound.closed
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Inventory.reuse
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.pageStep_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.pageRun_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Held.survives
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.makePages_run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.split_joinCells
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.CellCode.roundtrip
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.decodePair_encode
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.decodeTicket_encode
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.decodeSlot_encode
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.slot_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.pageWidth_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.decodePage_encode
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Sound.top
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.bits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.boot_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.claim
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.retire
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.refusal
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.accept
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.boot_run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.pageTraffic_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.reuse
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Backed.reply
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendPage_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.fetch_probes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.put_probes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.concat_split
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Window.refl
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Window.widen
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Window.trans
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Window.read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.store_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.field_end
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Tracks.keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Tracks.edit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.copy_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.stop_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.page_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.top_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.peek_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.place_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.reserve_short
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.reserve_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.setPage
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.setId
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.setTop
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.claim
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.drop
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.idle
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.reserve_run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.reclaim_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.reuse
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.below
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.nested
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.meterCopy_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.meterPlace_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.meterClaim_accept
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.meterClaim
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.meterDrop_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.call_probes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.probe_allowance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.Mirror.session
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendSlab_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.blank_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab.supply_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.separated
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.empty_fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.read_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.view_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.view_away
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.scan_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.next_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.pad_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.pad_old
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.pad_read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.grow_fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.grow_away
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.room_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.insert_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.retire_idle
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.retire_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.mem_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.live_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.insert_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.retire_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.insert_peak
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.step_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.run_peak
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.run_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.held
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.meterInsert_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.meters
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.claim_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.suspended
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendElastic_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.lookup_omit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.lookup_save
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.lookup_other
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.mixed_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.project_protect
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.mixed_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.keys_omit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.keys_save
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.keys_mixed
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.lookup_mem
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.mixed_space
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.mixedCall_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.claim_step
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic.mixed_append
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendElastic_state
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.mixedCall_history
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Moved.read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.transfer_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.left_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.right_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.pos_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.pos_sep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.cell_end
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Pool.Fits.addresses
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.zero_load
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.boot_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.replace_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Edit.before
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Edit.after
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.tally_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.search_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Splice.fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Splice.read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.place_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.close_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.close_fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.close_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.gap_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.gap_lt
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.insert_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.reader_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.retire_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.insert_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.hit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.session
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.step_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.held
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.gate_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.room_page
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.claim_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.claim_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendCompact_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.initial
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.gap
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.idle
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.edit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.drop
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Matches.capacity
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.capacity_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.walk_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.walk_tally
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.within_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.checked_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.oversize
#print axioms DyadicRank.MomentGrid.width_scale
#print axioms DyadicRank.MomentGrid.size_scale
#print axioms DyadicRank.MomentGrid.selectFee_scale
#print axioms DyadicRank.MomentGrid.pathRate_scale
#print axioms DyadicRank.MomentGrid.rankScale_theta
#print axioms DyadicRank.MomentGrid.square_le_scale
#print axioms DyadicRank.MomentGrid.scale_pos
#print axioms DyadicRank.MomentGrid.traversalRate_scale
#print axioms DyadicRank.MomentGrid.walk_scale
#print axioms DyadicRank.MomentGrid.leafBound_scale
#print axioms DyadicRank.MomentGrid.leafSum_scale
#print axioms DyadicRank.MomentGrid.branches_scale
#print axioms DyadicRank.MomentGrid.pathsBound_scale
#print axioms DyadicRank.MomentGrid.injectBound_scale
#print axioms DyadicRank.MomentGrid.pathsAt_rank
#print axioms DyadicRank.MomentGrid.injectAt_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.growth_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.opening_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.budget_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.injectLimit_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPaths_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runInject_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runCopies_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointBudget_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPins_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.compactProfile_rank
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeCompact_rank

#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.read
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.writeBit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.write
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.move
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.down
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.up
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.finish
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.clear_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.clear_slice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.addAddr_fee
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.addAddr_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.timesAddr_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.reserve_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.reserve_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.trace_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.wipe_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.init_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.init_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.erase_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.prepare_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.cell_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.tally_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.find_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.gap_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.idle
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.grow
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.insert_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.shrink
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.retire_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.reader_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.play_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.launch_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.launch_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.launch_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.scan_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.insertCost_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.retireCost_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.insert_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.retire_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.probes_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.launch_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.gate_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.claim_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.send_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.profile
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.first_page
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.extra_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.history_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.fresh_profile
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.frontierCheck_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.giveBack_miss
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.giveBack_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.vacant_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.nested
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.restored
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.absWalk_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.checkedReturn_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.vacancyFee_step
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.absFind_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.first_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.testWord_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.checkedGate_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.checkedGate_spec
#print axioms DyadicRank.MomentGrid.setup_rows
#print axioms DyadicRank.MomentGrid.leaf_rows
#print axioms DyadicRank.MomentGrid.price_rows
#print axioms DyadicRank.MomentGrid.overhead_rows
#print axioms DyadicRank.MomentGrid.input_rows
#print axioms DyadicRank.MomentGrid.columns_rows
#print axioms DyadicRank.MomentGrid.paths_rows
#print axioms DyadicRank.MomentGrid.inject_rows
#print axioms DyadicRank.MomentGrid.pathsBound_fast
#print axioms DyadicRank.MomentGrid.injectBound_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rank_le_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.panels_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.engine_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ballot_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.vote_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.divisor_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.arc_split
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.node_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.header_scale
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.tree_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.bank_pad
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.bank_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.routing_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.save_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.weight_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.product_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writer_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.fill_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.hostBudget_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.candidates_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.operand_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.divider_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.screen_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.boards_screen_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.traffic_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.repeat_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.tape_mono
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rankBudget_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.injectRankLimit_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPaths_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runInject_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runCopies_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinsRankLimit_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPins_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeCompact_fast
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Extension.refl
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Extension.trans
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.expand_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.expand_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.reach_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.empty_sized
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Reached.sized
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Sized.totals
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Sized.update
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.block_balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.fill_price
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.balance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Sized.bill_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Reached.increment
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Reached.mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.zero_slice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.from_empty
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.obtain_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.supply
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.execute_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.execute_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.execute_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.execute_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.planned_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.blank_slice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Extension.slice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Reached.clean
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.lease_reject
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Sized.lease_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.nested_play
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.start
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.offset
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.next
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.retable_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.pump_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.prefix_load
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.pump_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Slice.pump_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.withData
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.read_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Retabled.gap_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.payload
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.relocated
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.relocate_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.retry_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.shorter_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.moveGate_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.move_refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Image.move_checked
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Ready.stop_lt
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.migrate_skip
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.migrate_overflow
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.migrate_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.migrate_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.move_probes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.migrate_price
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Suspended.survives
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Suspended.migrate
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Suspended.read_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.issue_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Suspended.resume_here
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.switching_profile
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.initial_valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Present.bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Present.adapt_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Present.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Present.edit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.split_step
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Valid.run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.span_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.charge_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.charge_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Valid.cost
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.history
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Held.edit
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Held.drive
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.Valid.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.first_word
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.history_charge
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.Online.online_profile
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.joint_affine
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinCommon_mono
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinEach_mono
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinsFast_split
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinsFast_affine
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.arcCount_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.arcCount_in
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.aboveCount_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.degree_sites
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinGate_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_pos
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinGate_zero
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.outside_site
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.restoreSparse_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.middleHeads_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_cover
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_rectangles
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_support
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparsePins_raw
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.bumpPins_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.buildPins_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.surveyPins_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.surveyPins_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparseFront_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparseProfile_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeSparse_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparseBudget_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeSparse_fast
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pin_saving
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sparseBudget_saving
#print axioms DyadicRank.MomentWidth.sum_digits
#print axioms DyadicRank.MomentWidth.mul_digits
#print axioms DyadicRank.MomentWidth.clog_digits
#print axioms DyadicRank.MomentWidth.value_digits
#print axioms DyadicRank.MomentWidth.succ_digits
#print axioms DyadicRank.MomentWidth.search_digits
#print axioms DyadicRank.MomentWidth.mark_digits
#print axioms DyadicRank.MomentWidth.height_digits
#print axioms DyadicRank.MomentWidth.limit_digits
#print axioms DyadicRank.MomentWidth.limit_log
#print axioms DyadicRank.MomentWidth.perRow_digits
#print axioms DyadicRank.MomentWidth.arena_digits
#print axioms DyadicRank.MomentWidth.tape_digits
#print axioms DyadicRank.MomentWidth.ram_digits
#print axioms DyadicRank.MomentWidth.arc_digits
#print axioms DyadicRank.MomentWidth.entry_digits
#print axioms DyadicRank.MomentWidth.rounds_bound
#print axioms DyadicRank.MomentWidth.rounds_digits
#print axioms DyadicRank.MomentWidth.loss_digits
#print axioms DyadicRank.MomentWidth.index_digits
#print axioms DyadicRank.MomentWidth.table_digits
#print axioms DyadicRank.MomentWidth.residue_digits
#print axioms DyadicRank.MomentWidth.table_bound
#print axioms DyadicRank.MomentWidth.mass_bound
#print axioms DyadicRank.MomentWidth.row_digits
#print axioms DyadicRank.MomentWidth.mass_digits
#print axioms DyadicRank.MomentWidth.division_bound
#print axioms DyadicRank.MomentWidth.screen_bound
#print axioms DyadicRank.MomentWidth.boards_screen_bound
#print axioms DyadicRank.MomentWidth.wide_digits
#print axioms DyadicRank.MomentWidth.radix_mono
#print axioms DyadicRank.MomentWidth.tape_bound
#print axioms DyadicRank.MomentWidth.final_bound
#print axioms DyadicRank.MomentWidth.side_digits
#print axioms DyadicRank.MomentWidth.aux_digits
#print axioms DyadicRank.MomentWidth.aux_search
#print axioms DyadicRank.MomentWidth.grid_digits
#print axioms DyadicRank.MomentWidth.setup_bound
#print axioms DyadicRank.MomentWidth.search_bound
#print axioms DyadicRank.MomentWidth.log_bound
#print axioms DyadicRank.MomentWidth.ceiling_digits
#print axioms DyadicRank.MomentWidth.bank_digits
#print axioms DyadicRank.MomentWidth.padding_bound
#print axioms DyadicRank.MomentWidth.bank_bound
#print axioms DyadicRank.MomentWidth.double_digits
#print axioms DyadicRank.MomentWidth.ballot_digits
#print axioms DyadicRank.MomentWidth.engine_digits
#print axioms DyadicRank.MomentWidth.engine_bound
#print axioms DyadicRank.MomentWidth.ballot_bound
#print axioms DyadicRank.MomentWidth.request_digits
#print axioms DyadicRank.MomentWidth.odd_digits
#print axioms DyadicRank.MomentWidth.panel_digits
#print axioms DyadicRank.MomentWidth.odd_bound
#print axioms DyadicRank.MomentWidth.board_bound
#print axioms DyadicRank.MomentWidth.empty_bound
#print axioms DyadicRank.MomentWidth.divisor_bound
#print axioms DyadicRank.MomentWidth.vote_bound
#print axioms DyadicRank.MomentWidth.node_bound
#print axioms DyadicRank.MomentWidth.header_bound
#print axioms DyadicRank.MomentWidth.archive_bound
#print axioms DyadicRank.MomentWidth.weight_bound
#print axioms DyadicRank.MomentWidth.weight_digits
#print axioms DyadicRank.MomentWidth.product_bound
#print axioms DyadicRank.MomentWidth.writer_bound
#print axioms DyadicRank.MomentWidth.host_bound
#print axioms DyadicRank.MomentWidth.preparation_bound
#print axioms DyadicRank.MomentWidth.bus_bound
#print axioms DyadicRank.MomentWidth.checks_bound
#print axioms DyadicRank.MomentWidth.binary_bound
#print axioms DyadicRank.MomentWidth.cell_bound
#print axioms DyadicRank.MomentWidth.constant_bound
#print axioms DyadicRank.MomentWidth.fixed_bound
#print axioms DyadicRank.MomentWidth.linear_bound
#print axioms DyadicRank.MomentWidth.multiply_bound
#print axioms DyadicRank.MomentWidth.opening_bound
#print axioms DyadicRank.MomentWidth.inputs_bound
#print axioms DyadicRank.MomentWidth.prime_bound
#print axioms DyadicRank.MomentWidth.column_bound
#print axioms DyadicRank.MomentWidth.walk_bound
#print axioms DyadicRank.MomentWidth.walk_columns
#print axioms DyadicRank.MomentWidth.selector_bound
#print axioms DyadicRank.MomentWidth.leaf_bound
#print axioms DyadicRank.MomentWidth.scalar_mono
#print axioms DyadicRank.MomentWidth.convert_mono
#print axioms DyadicRank.MomentWidth.paths_bound
#print axioms DyadicRank.MomentWidth.inject_bound
#print axioms DyadicRank.MomentWidth.estimate_bound
#print axioms DyadicRank.MomentWidth.injection_bound
#print axioms DyadicRank.MomentWidth.runPaths_bound
#print axioms DyadicRank.MomentWidth.runInject_bound
#print axioms DyadicRank.MomentWidth.runCopies_bound
#print axioms DyadicRank.MomentWidth.net_bound
#print axioms DyadicRank.MomentWidth.common_bound
#print axioms DyadicRank.MomentWidth.each_bound
#print axioms DyadicRank.MomentWidth.pinFixed_bound
#print axioms DyadicRank.MomentWidth.pinMarginal_bound
#print axioms DyadicRank.MomentWidth.survey_bound
#print axioms DyadicRank.MomentWidth.front_bound
#print axioms DyadicRank.MomentWidth.port_bound
#print axioms DyadicRank.MomentWidth.output_bound
#print axioms DyadicRank.MomentWidth.dense_bound
#print axioms DyadicRank.MomentWidth.pinEstimate_bound
#print axioms DyadicRank.MomentWidth.writeSparse_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.cell_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.lengthAt_keep
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.spread_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.view_exists
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.retabled_of
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.recover
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.reshape_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.extend_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.extend_slice
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.extend_image
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.extent_of
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Extent.trans
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Extent.fixed
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.adapt_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.write_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.survey_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.rate_mono
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.initial_valid
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.edit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.history
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.from_zero
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.rejected
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.attempt_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.fixed_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.fixed_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.fixed_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.fixed_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.guarded_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.guarded_columns
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.next_slots
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.attempt_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.circuit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.port_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Valid.put
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Held.edit_keeps
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Held.run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.first_word
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.history_charge
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.fixed_word
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.inplace_profile

#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.peek_list
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.poke_list
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.peek_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.poke_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.provision_list
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.pad_list
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.provision_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.add_cost
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.getWord_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.setWord_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.copyBit_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.down_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.up_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.recode_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.widen_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.rearrange_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.resize_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.field_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.total_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.vacancy_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.flag_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.openGap_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.closeGap_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.placeWord_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.at_price
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.commitWord_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.release_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.action_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.execute_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.runTape_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.preflight_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.scans_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.action_le
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.lookup_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.checkout_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.finiteRun_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.sendTape_spec
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.tape_profile
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.finiteTape
#print axioms DyadicRank.MomentTail.feed_add
#print axioms DyadicRank.MomentTail.template_affine
#print axioms DyadicRank.MomentTail.register_digits
#print axioms DyadicRank.MomentTail.frame_digits
#print axioms DyadicRank.MomentTail.no_exclusions
#print axioms DyadicRank.MomentTail.prime_digits
#print axioms DyadicRank.MomentTail.trial_bound
#print axioms DyadicRank.MomentTail.store_digits
#print axioms DyadicRank.MomentTail.framed_bound
#print axioms DyadicRank.MomentTail.joint_upper
#print axioms DyadicRank.MomentTail.shared_mono
#print axioms DyadicRank.MomentTail.joint_bound
#print axioms DyadicRank.MomentTail.slope_mono
#print axioms DyadicRank.MomentTail.perWalk_bound
#print axioms DyadicRank.MomentTail.start_bound
#print axioms DyadicRank.MomentTail.point_bound
#print axioms DyadicRank.MomentTail.recovery_bound
#print axioms DyadicRank.MomentTail.base_bound
#print axioms DyadicRank.MomentTail.excess_zero
#print axioms DyadicRank.MomentTail.mixed_zero
#print axioms DyadicRank.MomentTail.walks_mixed
#print axioms DyadicRank.MomentTail.walks_arcs
#print axioms DyadicRank.MomentTail.window_of_mixed
#print axioms DyadicRank.MomentTail.window_of_local
#print axioms DyadicRank.MomentTail.window_of_arcs
#print axioms DyadicRank.MomentTail.window_of_scale
#print axioms DyadicRank.MomentTail.base_rows
#print axioms DyadicRank.MomentTail.rank_bound
#print axioms DyadicRank.MomentTail.overrun_le
#print axioms DyadicRank.MomentTail.overrun_iff
#print axioms DyadicRank.MomentTail.charge_bound
#print axioms DyadicRank.MomentTail.charge_tail
#print axioms DyadicRank.MomentTail.charge_rank
#print axioms DyadicRank.MomentTail.by_degree
#print axioms DyadicRank.MomentTail.overrun_degree
#print axioms DyadicRank.MomentTail.overrun_order
#print axioms DyadicRank.MomentTail.writeTemplate_tail
#print axioms DyadicRank.MomentTail.writeTemplate_rank
#print axioms DyadicRank.MomentTail.complete_loopless
#print axioms DyadicRank.MomentTail.complete_counts
#print axioms DyadicRank.MomentTail.complete_overrun
#print axioms DyadicRank.MomentTail.window_all_iff
#print axioms DyadicRank.MomentTail.writeTemplate_order
#print axioms DyadicRank.MomentTail.writeTemplate_all
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.splitRun
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.run_append
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.positive_parts
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.first_test
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.first_refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.first_cut
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.scans_live
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.preflight_refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.positive_join
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.run_fits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.singleton_run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.cut_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.run_rejection
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.stopped_run
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Cut.prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.finite_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.first_contacts
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.checkout_head
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Cut.receipt
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.capped_word
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Receipt.release_first
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.checkout_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Receipt.send_protected
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.page_refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.capped_profile
#print axioms DyadicRank.MomentPrune.keep_iff
#print axioms DyadicRank.MomentPrune.keep_nonzero
#print axioms DyadicRank.MomentPrune.mem_prune
#print axioms DyadicRank.MomentPrune.loopless
#print axioms DyadicRank.MomentPrune.entries_le
#print axioms DyadicRank.MomentPrune.walks_le
#print axioms DyadicRank.MomentPrune.summand_eq
#print axioms DyadicRank.MomentPrune.entry_eq
#print axioms DyadicRank.MomentPrune.mem_incoming
#print axioms DyadicRank.MomentPrune.mem_outgoing
#print axioms DyadicRank.MomentPrune.walks_envelope
#print axioms DyadicRank.MomentPrune.complete_envelope
#print axioms DyadicRank.MomentPrune.block_sum
#print axioms DyadicRank.MomentPrune.envelope_le
#print axioms DyadicRank.MomentPrune.disjoint_le
#print axioms DyadicRank.MomentPrune.scan_spec
#print axioms DyadicRank.MomentPrune.pass_spec
#print axioms DyadicRank.MomentPrune.build_spec
#print axioms DyadicRank.MomentPrune.residual_le
#print axioms DyadicRank.MomentPrune.pruned_charge
#print axioms DyadicRank.MomentPrune.writePruned_tail
#print axioms DyadicRank.MomentPrune.writePruned_rank
#print axioms DyadicRank.MomentTwin.separate_iff
#print axioms DyadicRank.MomentTwin.inject_rows
#print axioms DyadicRank.MomentTwin.Plan.mem_jobs
#print axioms DyadicRank.MomentTwin.Plan.off_key
#print axioms DyadicRank.MomentTwin.Plan.Sound.mid_eq
#print axioms DyadicRank.MomentTwin.Plan.Sound.on_key
#print axioms DyadicRank.MomentTwin.Plan.Sound.value_eq
#print axioms DyadicRank.MomentTwin.Plan.Sound.all_eq
#print axioms DyadicRank.MomentTwin.Plan.row_bound
#print axioms DyadicRank.MomentTwin.Plan.part_bound
#print axioms DyadicRank.MomentTwin.address_le
#print axioms DyadicRank.MomentTwin.start_spec
#print axioms DyadicRank.MomentTwin.Plan.part_fee
#print axioms DyadicRank.MomentTwin.Plan.sum_fee
#print axioms DyadicRank.MomentTwin.Plan.Sound.run_spec
#print axioms DyadicRank.MomentTwin.Plan.Sound.feed_good
#print axioms DyadicRank.MomentTwin.Plan.Sound.profile_spec
#print axioms DyadicRank.MomentTwin.Plan.Sound.write_spec
#print axioms DyadicRank.MomentTwin.probe_iff
#print axioms DyadicRank.MomentTwin.Maps.test_iff
#print axioms DyadicRank.MomentTwin.off_diag
#print axioms DyadicRank.MomentTwin.augmented_length
#print axioms DyadicRank.MomentTwin.Maps.sound
#print axioms DyadicRank.MomentTwin.Maps.volume_eq
#print axioms DyadicRank.MomentTwin.unit_bound
#print axioms DyadicRank.MomentTwin.load_bound
#print axioms DyadicRank.MomentTwin.file_bound
#print axioms DyadicRank.MomentTwin.scale_bound
#print axioms DyadicRank.MomentTwin.fixed_bound
#print axioms DyadicRank.MomentTwin.Plan.affine
#print axioms DyadicRank.MomentTwin.Plan.charge_bound
#print axioms DyadicRank.MomentTwin.counted
#print axioms DyadicRank.MomentTwin.Maps.choose_iff
#print axioms DyadicRank.MomentTwin.survey_le
#print axioms DyadicRank.MomentTwin.select_bound
#print axioms DyadicRank.MomentTwin.Maps.score_le
#print axioms DyadicRank.MomentTwin.Maps.score_eq
#print axioms DyadicRank.MomentTwin.pruned_bound
#print axioms DyadicRank.MomentTwin.Maps.solve_spec
#print axioms DyadicRank.MomentTwin.both_le
#print axioms DyadicRank.MomentTwin.Maps.writer_tail
#print axioms DyadicRank.MomentTwin.Maps.writer_rank
#print axioms DyadicRank.MomentTwin.prepend_length
#print axioms DyadicRank.MomentTwin.prepend_cancel
#print axioms DyadicRank.MomentTwin.code_length
#print axioms DyadicRank.MomentTwin.code_ne_nil
#print axioms DyadicRank.MomentTwin.code_injective
#print axioms DyadicRank.MomentTwin.Dict.costs
#print axioms DyadicRank.MomentTwin.Dict.lookup_label
#print axioms DyadicRank.MomentTwin.dictionary_hit
#print axioms DyadicRank.MomentTwin.names_hit
#print axioms DyadicRank.MomentTwin.names_iff
#print axioms DyadicRank.MomentTwin.read_addSource
#print axioms DyadicRank.MomentTwin.scatter_read
#print axioms DyadicRank.MomentTwin.scatter_cost
#print axioms DyadicRank.MomentTwin.scatterRows_read
#print axioms DyadicRank.MomentTwin.scatterRows_cost
#print axioms DyadicRank.MomentTwin.transpose_eq
#print axioms DyadicRank.MomentTwin.transpose_entries
#print axioms DyadicRank.MomentTwin.transpose_length
#print axioms DyadicRank.MomentTwin.transpose_mono
#print axioms DyadicRank.MomentTwin.transpose_bound
#print axioms DyadicRank.MomentTwin.dictionary_cost
#print axioms DyadicRank.MomentTwin.nameFee_eq
#print axioms DyadicRank.MomentTwin.nameFee_le
#print axioms DyadicRank.MomentTwin.mem_transpose
#print axioms DyadicRank.MomentTwin.columns_eq
#print axioms DyadicRank.MomentTwin.twice
#print axioms DyadicRank.MomentTwin.canonical_left
#print axioms DyadicRank.MomentTwin.canonical_right
#print axioms DyadicRank.MomentTwin.canonical_valid
#print axioms DyadicRank.MomentTwin.image_le
#print axioms DyadicRank.MomentTwin.canonical_min
#print axioms DyadicRank.MomentTwin.discover_spec
#print axioms DyadicRank.MomentTwin.auto_tail
#print axioms DyadicRank.MomentTwin.auto_rank
#print axioms DyadicRank.MomentTwin.units_le
#print axioms DyadicRank.MomentTwin.mem_closed
#print axioms DyadicRank.MomentTwin.complete_volume
#print axioms DyadicRank.MomentTwin.complete_window
#print axioms DyadicRank.MomentTwin.write_complete
#print axioms DyadicRank.MomentTwin.best_eq
#print axioms DyadicRank.MomentTwin.pair_bound
#print axioms DyadicRank.MomentTwin.jointWrite_eq
#print axioms DyadicRank.MomentTwin.joint_tail
#print axioms DyadicRank.MomentTwin.joint_rank
#print axioms DyadicRank.MomentTwin.best_le
#print axioms DyadicRank.MomentTwin.joint_complete
#print axioms DyadicRank.MomentTwin.class_excess
#print axioms DyadicRank.MomentTwin.joint_classes
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.bias_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_guard
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_step
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_action
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.size_split
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.spills_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.capacity_split
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.guard_linear
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.rows_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.last_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_prefix
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.ranAll_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_stop
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.drive_join
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.spills_after
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.biased_exact
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.exactFee_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.limited_width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.limited_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.exact_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.first_size
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.limited_refused
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.admitted_split
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.limited_word
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.limited_checkout
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.provisioned_refusal
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.provisioned_profile
#print axioms DyadicRank.MomentTwin.peers_spec
#print axioms DyadicRank.MomentTwin.mark_eq
#print axioms DyadicRank.MomentTwin.mixed_iff
#print axioms DyadicRank.MomentTwin.Undirected.aug
#print axioms DyadicRank.MomentTwin.Undirected.column
#print axioms DyadicRank.MomentTwin.bit_forced
#print axioms DyadicRank.MomentTwin.incompatible
#print axioms DyadicRank.MomentTwin.Undirected.forced
#print axioms DyadicRank.MomentTwin.Undirected.retains
#print axioms DyadicRank.MomentTwin.Undirected.optimal
#print axioms DyadicRank.MomentTwin.product_window
#print axioms DyadicRank.MomentTwin.joint_product
#print axioms DyadicRank.MomentTwin.mixed_tail
#print axioms DyadicRank.MomentTwin.Undirected.units_min
#print axioms DyadicRank.MomentTwin.mixed_rank
#print axioms DyadicRank.MomentTwin.mixed_product
#print axioms DyadicRank.MomentTwin.AffineCounts.add
#print axioms DyadicRank.MomentTwin.AffineCounts.bound
#print axioms DyadicRank.MomentTwin.scan_affine
#print axioms DyadicRank.MomentTwin.recovery_affine
#print axioms DyadicRank.MomentTwin.surveys_affine
#print axioms DyadicRank.MomentTwin.overhead_affine
#print axioms DyadicRank.MomentTwin.joint_eq
#print axioms DyadicRank.MomentTwin.mixed_eq
#print axioms DyadicRank.MomentTwin.window_bound
#print axioms DyadicRank.MomentTwin.joint_bits
#print axioms DyadicRank.MomentTwin.mixed_bits
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.complement
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.ripple_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.ripple_short
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Short.width
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.sweep_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.port_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.guard_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.turn_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.turn_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.fits_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.measure_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.measure_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.move_blank
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.scout_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.scout_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runMeasured_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runMeasured_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runMeasured_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runMeasured_exact
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runMeasured_checkout
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.scout_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runEarly_ok
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runEarly_full
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.usable_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.full_port
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runPrefix_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.scout_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runPrefix_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.runPrefix_checkout
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.prefix_refusal
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.prefix_profile
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.measured_refusal
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.measured_profile
#print axioms DyadicRank.MomentTag.incoming_rank
#print axioms DyadicRank.MomentTag.detect
#print axioms DyadicRank.MomentTag.width
#print axioms DyadicRank.MomentTag.distinguish
#print axioms DyadicRank.MomentTag.count_le
#print axioms DyadicRank.MomentTag.incoming_mass
#print axioms DyadicRank.MomentTag.sample_eq
#print axioms DyadicRank.MomentTag.sample_iff
#print axioms DyadicRank.MomentTag.sample_cost
#print axioms DyadicRank.MomentTag.select_cost
#print axioms DyadicRank.MomentTag.price_le
#print axioms DyadicRank.MomentTag.tree_le
#print axioms DyadicRank.MomentTag.total_le
#print axioms DyadicRank.MomentSingle.width_eq
#print axioms DyadicRank.MomentSingle.peak_le_size
#print axioms DyadicRank.MomentSingle.start_spec
#print axioms DyadicRank.MomentSingle.space_eq
#print axioms DyadicRank.MomentSingle.Agrees.scaled
#print axioms DyadicRank.MomentSingle.playOne_spec
#print axioms DyadicRank.MomentSingle.coordinateFee_eq
#print axioms DyadicRank.MomentSingle.feed_good
#print axioms DyadicRank.MomentSingle.recover_spec
#print axioms DyadicRank.MomentSingle.write_spec
#print axioms DyadicRank.MomentSingle.width_digits
#print axioms DyadicRank.MomentSingle.opening_mono
#print axioms DyadicRank.MomentSingle.setup_mono
#print axioms DyadicRank.MomentSingle.coordinateFee_mono
#print axioms DyadicRank.MomentSingle.charge_bound
#print axioms DyadicRank.MomentSingle.price_eq
#print axioms DyadicRank.MomentSingle.program_bound
#print axioms DyadicRank.MomentSingle.program_bits
#print axioms DyadicRank.MomentShore.partition
#print axioms DyadicRank.MomentShore.mem_placements
#print axioms DyadicRank.MomentShore.blank
#print axioms DyadicRank.MomentShore.inactive
#print axioms DyadicRank.MomentShore.listed
#print axioms DyadicRank.MomentShore.slate_bound
#print axioms DyadicRank.MomentShore.only_blank
#print axioms DyadicRank.MomentShore.fan_le
#print axioms DyadicRank.MomentShore.allowance_pos
#print axioms DyadicRank.MomentShore.allowance_mono
#print axioms DyadicRank.MomentShore.allowance_leaf
#print axioms DyadicRank.MomentShore.allowance_step
#print axioms DyadicRank.MomentShore.proper_cost
#print axioms DyadicRank.MomentShore.sum_jobs
#print axioms DyadicRank.MomentShore.sites
#print axioms DyadicRank.MomentShore.tint_iff
#print axioms DyadicRank.MomentShore.Fits.restrict
#print axioms DyadicRank.MomentShore.cut_pair
#print axioms DyadicRank.MomentShore.cross
#print axioms DyadicRank.MomentShore.splice_fits
#print axioms DyadicRank.MomentShore.splice_side
#print axioms DyadicRank.MomentShore.splice_report
#print axioms DyadicRank.MomentShore.fiber
#print axioms DyadicRank.MomentShore.split_mass
#print axioms DyadicRank.MomentShore.tip_simple
#print axioms DyadicRank.MomentShore.tip_size
#print axioms DyadicRank.MomentShore.empty_mass
#print axioms DyadicRank.MomentShore.one_mass
#print axioms DyadicRank.MomentShore.tip_value
#print axioms DyadicRank.MomentShore.build_simple
#print axioms DyadicRank.MomentShore.build_empty
#print axioms DyadicRank.MomentShore.build_value
#print axioms DyadicRank.MomentShore.formula_value
#print axioms DyadicRank.MomentShore.images
#print axioms DyadicRank.MomentShore.root_mass
#print axioms DyadicRank.MomentShore.branch
#print axioms DyadicRank.MomentShore.build_size
#print axioms DyadicRank.MomentShore.formula_size
#print axioms DyadicRank.MomentShore.program_agrees
#print axioms DyadicRank.MomentShore.program_simple
#print axioms DyadicRank.MomentShore.program_size
#print axioms DyadicRank.MomentShore.measured
#print axioms DyadicRank.MomentShore.tree_rows
#print axioms DyadicRank.MomentShore.per_row
#print axioms DyadicRank.MomentShore.count_digits
#print axioms DyadicRank.MomentShore.absorb
#print axioms DyadicRank.MomentShore.signed_bound
#print axioms DyadicRank.MomentShore.signed_rank
#print axioms DyadicRank.MomentShore.signed_small
#print axioms DyadicRank.MomentLevel.address_length
#print axioms DyadicRank.MomentLevel.across_extend
#print axioms DyadicRank.MomentLevel.halves_union
#print axioms DyadicRank.MomentLevel.opposite_subset
#print axioms DyadicRank.MomentLevel.half_cases
#print axioms DyadicRank.MomentLevel.across_finset
#print axioms DyadicRank.MomentLevel.across_iff
#print axioms DyadicRank.MomentLevel.separating_level
#print axioms DyadicRank.MomentLevel.address_match
#print axioms DyadicRank.MomentLevel.read_pack
#print axioms DyadicRank.MomentLevel.hit_pack
#print axioms DyadicRank.MomentLevel.label_pack
#print axioms DyadicRank.MomentLevel.pack_bound
#print axioms DyadicRank.MomentLevel.layer_entries
#print axioms DyadicRank.MomentLevel.read_sheet
#print axioms DyadicRank.MomentLevel.hit_sheet
#print axioms DyadicRank.MomentLevel.covers
#print axioms DyadicRank.MomentLevel.Covers.children
#print axioms DyadicRank.MomentLevel.Covers.current
#print axioms DyadicRank.MomentLevel.different
#print axioms DyadicRank.MomentLevel.at_most_once
#print axioms DyadicRank.MomentLevel.row_kept
#print axioms DyadicRank.MomentLevel.total_kept
#print axioms DyadicRank.MomentLevel.kept_once
#print axioms DyadicRank.MomentLevel.row_kept_eq
#print axioms DyadicRank.MomentLevel.total_kept_eq
#print axioms DyadicRank.MomentLevel.stamp_read
#print axioms DyadicRank.MomentLevel.stamp_fee
#print axioms DyadicRank.MomentLevel.prepend_extend
#print axioms DyadicRank.MomentLevel.paint_read
#print axioms DyadicRank.MomentLevel.addresses_read
#print axioms DyadicRank.MomentLevel.split_fee
#print axioms DyadicRank.MomentLevel.paint_fee
#print axioms DyadicRank.MomentLevel.addresses_spec
#print axioms DyadicRank.MomentLevel.Same.image
#print axioms DyadicRank.MomentLevel.Same.slate
#print axioms DyadicRank.MomentLevel.EqualOn.child_eq
#print axioms DyadicRank.MomentLevel.EqualOn.tip_eq
#print axioms DyadicRank.MomentLevel.assemble_eq
#print axioms DyadicRank.MomentLevel.compile_eq
#print axioms DyadicRank.MomentLevel.pass_eq
#print axioms DyadicRank.MomentLevel.level_le
#print axioms DyadicRank.MomentLevel.pass_cost
#print axioms DyadicRank.MomentLevel.pack_split
#print axioms DyadicRank.MomentLevel.directory_ok
#print axioms DyadicRank.MomentLevel.directory_cost
#print axioms DyadicRank.MomentLevel.write_eq
#print axioms DyadicRank.MomentLevel.price_eq
#print axioms DyadicRank.MomentLevel.write_bound
#print axioms DyadicRank.MomentLevel.write_small

#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.tick_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.advance
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.at_end
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.walk_bounded
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.walk_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.bracket
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.capacity_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.optimal_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.seek_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.port_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.guard_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.setup_exact
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.setup_bound
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_eq
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_iff
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_exact
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_space
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_checkout
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_refusal
#print axioms DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool.Gauge.Survey.serve_profile
#print axioms DyadicRank.MomentEmit.tip_peak
#print axioms DyadicRank.MomentEmit.product_peak
#print axioms DyadicRank.MomentEmit.build_peak
#print axioms DyadicRank.MomentEmit.program_peak
#print axioms DyadicRank.MomentEmit.reserve_spec
#print axioms DyadicRank.MomentEmit.slots_le
#print axioms DyadicRank.MomentEmit.width_le
#print axioms DyadicRank.MomentEmit.footprint_eq
#print axioms DyadicRank.MomentEmit.savings
#print axioms DyadicRank.MomentEmit.sweep_spec
#print axioms DyadicRank.MomentEmit.setup_le
#print axioms DyadicRank.MomentEmit.feed_good
#print axioms DyadicRank.MomentEmit.recover_spec
#print axioms DyadicRank.MomentEmit.writeCapped_spec
#print axioms DyadicRank.MomentEmit.combine_eq
#print axioms DyadicRank.MomentEmit.lit_ok
#print axioms DyadicRank.MomentEmit.input_ok
#print axioms DyadicRank.MomentEmit.pair_ok
#print axioms DyadicRank.MomentEmit.total_ok
#print axioms DyadicRank.MomentEmit.sizeUp_ok
#print axioms DyadicRank.MomentEmit.fee_bound
#print axioms DyadicRank.MomentEmit.serve_bound
#print axioms DyadicRank.MomentEmit.run_bound
#print axioms DyadicRank.MomentEmit.bottom_ok
#print axioms DyadicRank.MomentEmit.grow_ok
#print axioms DyadicRank.MomentEmit.make_ok
#print axioms DyadicRank.MomentEmit.price_eq
#print axioms DyadicRank.MomentEmit.write_bound
#print axioms DyadicRank.MomentEmit.write_rank
#print axioms DyadicRank.MomentEmit.member_peak
#print axioms DyadicRank.MomentEmit.tip_attained
#print axioms DyadicRank.MomentEmit.source_slate
#print axioms DyadicRank.MomentEmit.witness
#print axioms DyadicRank.MomentEmit.program_tight
#print axioms DyadicRank.MomentEmit.program_tiny
#print axioms DyadicRank.MomentKey.Book.mem
#print axioms DyadicRank.MomentKey.Book.blank
#print axioms DyadicRank.MomentKey.index_read
#print axioms DyadicRank.MomentKey.index_empty
#print axioms DyadicRank.MomentKey.index_unique
#print axioms DyadicRank.MomentKey.ready
#print axioms DyadicRank.MomentKey.Ready.children
#print axioms DyadicRank.MomentKey.Ready.split
#print axioms DyadicRank.MomentKey.clear_read
#print axioms DyadicRank.MomentKey.scan_spec
#print axioms DyadicRank.MomentKey.scan_reset
#print axioms DyadicRank.MomentKey.scan_length
#print axioms DyadicRank.MomentKey.Local.image
#print axioms DyadicRank.MomentKey.palette_spec
#print axioms DyadicRank.MomentKey.plan_cost
#print axioms DyadicRank.MomentKey.plan_bound
#print axioms DyadicRank.MomentKey.get_valid
#print axioms DyadicRank.MomentKey.decode_inj
#print axioms DyadicRank.MomentKey.decode_mem
#print axioms DyadicRank.MomentKey.decode_onto
#print axioms DyadicRank.MomentKey.sum_tuples
#print axioms DyadicRank.MomentKey.push
#print axioms DyadicRank.MomentKey.no_loops
#print axioms DyadicRank.MomentKey.end_test
#print axioms DyadicRank.MomentKey.block_length
#print axioms DyadicRank.MomentKey.list_exact
#print axioms DyadicRank.MomentKey.vectors_length
#print axioms DyadicRank.MomentKey.updates
#print axioms DyadicRank.MomentKey.vectors_cover
#print axioms DyadicRank.MomentKey.all_mem
#print axioms DyadicRank.MomentKey.all_length
#print axioms DyadicRank.MomentKey.all_updates
#print axioms DyadicRank.MomentKey.splits_perm
#print axioms DyadicRank.MomentKey.tuples_perm
#print axioms DyadicRank.MomentKey.loop_simple
#print axioms DyadicRank.MomentKey.draw_simple
#print axioms DyadicRank.MomentKey.same_both
#print axioms DyadicRank.MomentKey.loop_size
#print axioms DyadicRank.MomentKey.loop_value
#print axioms DyadicRank.MomentKey.same_loop
#print axioms DyadicRank.MomentKey.same_tuples
#print axioms DyadicRank.MomentKey.draw_correct
#print axioms DyadicRank.MomentKey.size_one
#print axioms DyadicRank.MomentKey.loop_budget
#print axioms DyadicRank.MomentKey.loop_peak
#print axioms DyadicRank.MomentKey.both_budget
#print axioms DyadicRank.MomentKey.draw_budget
#print axioms DyadicRank.MomentKey.draw_peak
#print axioms DyadicRank.MomentKey.program_same
#print axioms DyadicRank.MomentKey.agrees
#print axioms DyadicRank.MomentKey.length_eq
#print axioms DyadicRank.MomentKey.simple
#print axioms DyadicRank.MomentKey.peak_le
#print axioms DyadicRank.MomentKey.events_le
#print axioms DyadicRank.MomentEmit.loop_image
#print axioms DyadicRank.MomentEmit.keyed_peak
#print axioms DyadicRank.MomentEmit.key_eq
#print axioms DyadicRank.MomentKey.cost_le
#print axioms DyadicRank.MomentKey.write_bound
#print axioms DyadicRank.MomentTrace.shatters_subset
#print axioms DyadicRank.MomentTrace.shatters_lift
#print axioms DyadicRank.MomentTrace.image_bound
#print axioms DyadicRank.MomentTrace.restrict_card
#print axioms DyadicRank.MomentTrace.count_vc
#print axioms DyadicRank.MomentTrace.width_rank
#print axioms DyadicRank.MomentTrace.width_vc
#print axioms DyadicRank.MomentTrace.degree_succ
#print axioms DyadicRank.MomentTrace.cap_pos
#print axioms DyadicRank.MomentTrace.factor_pos
#print axioms DyadicRank.MomentTrace.cap_mono
#print axioms DyadicRank.MomentTrace.cap_leaf
#print axioms DyadicRank.MomentTrace.cap_step
#print axioms DyadicRank.MomentTrace.active_bound
#print axioms DyadicRank.MomentTrace.active_fan
#print axioms DyadicRank.MomentTrace.proper
#print axioms DyadicRank.MomentTrace.branch
#print axioms DyadicRank.MomentTrace.split_sum
#print axioms DyadicRank.MomentTrace.build_size
#print axioms DyadicRank.MomentTrace.formula_size
#print axioms DyadicRank.MomentTrace.per_row
#print axioms DyadicRank.MomentTrace.program_size
#print axioms DyadicRank.MomentTrace.signed_width
#print axioms DyadicRank.MomentTrace.bound_next
#print axioms DyadicRank.MomentTrace.bound_step
#print axioms DyadicRank.MomentTrace.bound_le
#print axioms DyadicRank.MomentTrace.width_mono
#print axioms DyadicRank.MomentKey.write_width
#print axioms DyadicRank.MomentKey.write_rank
#print axioms DyadicRank.MomentKey.write_vc
#print axioms DyadicRank.MomentKey.write_polylog
#print axioms DyadicRank.MomentTrace.cover_bound
#print axioms DyadicRank.MomentTrace.count_cover
#print axioms DyadicRank.MomentTrace.width_cover
#print axioms DyadicRank.MomentTrace.emit_width
#print axioms DyadicRank.MomentTrace.emit_rank
#print axioms DyadicRank.MomentTrace.emit_vc
#print axioms DyadicRank.MomentTrace.emit_polylog
#print axioms DyadicRank.MomentTrace.nested_vc
#print axioms DyadicRank.MomentTrace.sparse_vc
#print axioms DyadicRank.MomentTrace.dense_vc
#print axioms DyadicRank.MomentTrace.mixed_cover
#print axioms DyadicRank.MomentTrace.onCuts_map
#print axioms DyadicRank.MomentTrace.write_width
#print axioms DyadicRank.MomentTrace.write_rank
#print axioms DyadicRank.MomentTrace.write_vc
#print axioms DyadicRank.MomentTrace.write_nested
#print axioms DyadicRank.MomentTrace.write_cover
#print axioms DyadicRank.MomentTrace.write_mixed

#print axioms DyadicRank.Sieve.Pinned.Preserves.move
#print axioms DyadicRank.Sieve.Pinned.Preserves.entry_eq
#print axioms DyadicRank.Sieve.Pinned.jumps_next
#print axioms DyadicRank.Sieve.Pinned.jumps_hit
#print axioms DyadicRank.Sieve.Pinned.jumps_le
#print axioms DyadicRank.Sieve.Pinned.jump_collision
#print axioms DyadicRank.Sieve.Pinned.leastImage_le
#print axioms DyadicRank.Sieve.Pinned.leastImage_fixed
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.represents_least
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.restoreOrbit_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitPins_product
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitPins_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.fixedSites_one
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.arcTest_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitTest_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitKey_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.weight_iterate
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.out_iterate
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitPins_pos
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitPass_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitSurvey_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitSize_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitJoint_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitReject_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitProfile_spec
#print axioms DyadicRank.MomentWidth.writeOrbit_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.cycle_heads
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.orbitSize_three
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.transitive_sites
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.cycle_sites
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.equal_entries
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneProfile_spec
#print axioms DyadicRank.MomentWidth.onePrice
#print axioms DyadicRank.MomentWidth.writeOne_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneGate_keys
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneGate_sound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneGate_le
#print axioms DyadicRank.Sieve.Pinned.return_step
#print axioms DyadicRank.Sieve.Pinned.reaches_of_least
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneGate_iff
#print axioms DyadicRank.MomentWidth.verifyOne_spec
#print axioms DyadicRank.Sieve.Pinned.runTable_from
#print axioms DyadicRank.Sieve.Pinned.runTable_spec
#print axioms DyadicRank.Sieve.Pinned.tableLimit_degree
#print axioms DyadicRank.Tape.update_jet
#print axioms DyadicRank.Tape.transpose_step
#print axioms DyadicRank.Sieve.Pinned.recoverFeed_spec
#print axioms DyadicRank.Tape.transpose_stack
#print axioms DyadicRank.Tape.Formula.dot_seeded
#print axioms DyadicRank.Tape.Formula.part_dot
#print axioms DyadicRank.Tape.Formula.flat_direction
#print axioms DyadicRank.Tape.Formula.part_clear
#print axioms DyadicRank.Tape.Formula.part_entry
#print axioms DyadicRank.Tape.Ram.pack_spec
#print axioms DyadicRank.Tape.Ram.Matches.address
#print axioms DyadicRank.Tape.Ram.Matches.read_val
#print axioms DyadicRank.Tape.Ram.Matches.set
#print axioms DyadicRank.Tape.Ram.inc_spec
#print axioms DyadicRank.Tape.Ram.propagate_spec
#print axioms DyadicRank.Tape.Ram.pop_spec
#print axioms DyadicRank.Tape.Ram.address_val
#print axioms DyadicRank.Tape.Ram.resolve_address
#print axioms DyadicRank.Tape.Ram.decode_encode
#print axioms DyadicRank.Tape.Ram.fetchFrame_eq
#print axioms DyadicRank.Tape.Ram.expand_trim
#print axioms DyadicRank.Tape.Ram.Covers.keep
#print axioms DyadicRank.Tape.Ram.Covers.push
#print axioms DyadicRank.Tape.Ram.execute_spec
#print axioms DyadicRank.Tape.Ram.fill_spec
#print axioms DyadicRank.Tape.Ram.drain_spec
#print axioms DyadicRank.Tape.Ram.stepRate_eq
#print axioms DyadicRank.Tape.Ram.beginRun_spec
#print axioms DyadicRank.Tape.Ram.one_spec
#print axioms DyadicRank.Tape.Ram.Ready.scale_eq
#print axioms DyadicRank.Tape.Ram.Ready.sizes
#print axioms DyadicRank.Tape.Ram.series_spec
#print axioms DyadicRank.Tape.Ram.gather_spec
#print axioms DyadicRank.Sieve.Pinned.cells_eq
#print axioms DyadicRank.Sieve.Pinned.addrBits_eq
#print axioms DyadicRank.Sieve.Pinned.addresses
#print axioms DyadicRank.Sieve.Pinned.segment_dims
#print axioms DyadicRank.Sieve.Pinned.steps_eq
#print axioms DyadicRank.Sieve.Pinned.steps_le
#print axioms DyadicRank.Sieve.Pinned.steps_degree
#print axioms DyadicRank.Sieve.Pinned.segmentFee_eq
#print axioms DyadicRank.Sieve.Pinned.segmentFee_le
#print axioms DyadicRank.Sieve.Pinned.segmentFee_degree
#print axioms DyadicRank.Sieve.Pinned.segmentBits_le
#print axioms DyadicRank.Sieve.Pinned.runSegments_spec
#print axioms DyadicRank.Sieve.Pinned.segment_space
#print axioms DyadicRank.Sieve.Pinned.segmentFeed_good
#print axioms DyadicRank.Sieve.Pinned.segmentProfile_spec
#print axioms DyadicRank.Sieve.Pinned.segmentProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeSegments_spec
#print axioms DyadicRank.Tape.Ram.runParts_spec
#print axioms DyadicRank.Tape.Ram.runParts_gather
#print axioms DyadicRank.Sieve.Pinned.sweepFeed_good
#print axioms DyadicRank.Tape.Ram.SimpleCode.append
#print axioms DyadicRank.Tape.Ram.SimpleCode.single
#print axioms DyadicRank.Tape.Ram.simple_emit
#print axioms DyadicRank.Tape.Ram.simple_gather
#print axioms DyadicRank.Tape.Ram.simple_inject
#print axioms DyadicRank.Sieve.Pinned.segment_alphabet
#print axioms DyadicRank.Sieve.Pinned.segment_room
#print axioms DyadicRank.Tape.Ram.prepareMinus_spec
#print axioms DyadicRank.Tape.Ram.literalWord_spec
#print axioms DyadicRank.Tape.Ram.issue_halt
#print axioms DyadicRank.Tape.Ram.issue_instruction
#print axioms DyadicRank.Tape.Ram.writeList_append
#print axioms DyadicRank.Tape.Ram.generate_eq
#print axioms DyadicRank.Tape.Ram.writeList_spec
#print axioms DyadicRank.Tape.Ram.assemble_spec
#print axioms DyadicRank.Tape.Ram.Loaded.keep
#print axioms DyadicRank.Tape.Ram.play_spec
#print axioms DyadicRank.Tape.Ram.deliveredRate_eq
#print axioms DyadicRank.Tape.Ram.boundary_le
#print axioms DyadicRank.Tape.Ram.Ready.replace
#print axioms DyadicRank.Tape.Ram.deliver_spec
#print axioms DyadicRank.Sieve.Pinned.programBody_eq
#print axioms DyadicRank.Sieve.Pinned.programBody_extra
#print axioms DyadicRank.Sieve.Pinned.programBody_le
#print axioms DyadicRank.Sieve.Pinned.programBody_degree
#print axioms DyadicRank.Sieve.Pinned.runProgram_spec
#print axioms DyadicRank.Sieve.Pinned.programFeed_good
#print axioms DyadicRank.Tape.Ram.tick_spec
#print axioms DyadicRank.Tape.Ram.countOps_spec
#print axioms DyadicRank.Tape.Ram.room_iff
#print axioms DyadicRank.Tape.Ram.room_le_sum
#print axioms DyadicRank.Tape.Ram.measureParts_spec
#print axioms DyadicRank.Tape.Ram.provision_spec
#print axioms DyadicRank.Tape.Ram.newStore_spec
#print axioms DyadicRank.Sieve.Pinned.programDepth_iff
#print axioms DyadicRank.Sieve.Pinned.programDepth_le
#print axioms DyadicRank.Sieve.Pinned.programDepth_steps
#print axioms DyadicRank.Sieve.Pinned.programDepth_lt
#print axioms DyadicRank.Sieve.Pinned.programBits_le
#print axioms DyadicRank.Sieve.Pinned.program_space
#print axioms DyadicRank.Sieve.Pinned.measureFee_eq
#print axioms DyadicRank.Sieve.Pinned.prepareStore_spec
#print axioms DyadicRank.Sieve.Pinned.setupFee_le
#print axioms DyadicRank.Sieve.Pinned.setupFee_degree
#print axioms DyadicRank.Sieve.Pinned.programProfile_spec
#print axioms DyadicRank.Sieve.Pinned.programProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeProgram_spec
#print axioms DyadicRank.sum_tuples
#print axioms DyadicRank.inj_step
#print axioms DyadicRank.Tape.jet_product
#print axioms DyadicRank.Tape.Formula.slot_ne
#print axioms DyadicRank.Tape.Formula.emit_length
#print axioms DyadicRank.Tape.Formula.emit_spec
#print axioms DyadicRank.Tape.Formula.all_cost
#print axioms DyadicRank.Tape.Formula.all_eq
#print axioms DyadicRank.Tape.Formula.value_gather
#print axioms DyadicRank.Tape.Formula.size_gather
#print axioms DyadicRank.Tape.Formula.size_gather_le
#print axioms DyadicRank.Tape.Formula.peak_gather
#print axioms DyadicRank.Tape.Formula.masked_combine
#print axioms DyadicRank.Tape.Formula.value_inject
#print axioms DyadicRank.Tape.Formula.size_inject
#print axioms DyadicRank.Tape.Formula.peak_inject
#print axioms DyadicRank.Sieve.Pinned.mem_allowed
#print axioms DyadicRank.Sieve.Pinned.enough_images
#print axioms DyadicRank.Sieve.Pinned.value_circuit
#print axioms DyadicRank.Sieve.Pinned.circuit_size
#print axioms DyadicRank.Sieve.Pinned.volume_le
#print axioms DyadicRank.Sieve.Pinned.images_le_walks
#print axioms DyadicRank.Sieve.Pinned.volume_degree
#print axioms DyadicRank.Sieve.Pinned.circuit_degree
#print axioms DyadicRank.Sieve.Pinned.circuit_peak
#print axioms DyadicRank.Sieve.Pinned.circuit_cost
#print axioms DyadicRank.Sieve.Pinned.labels_product
#print axioms DyadicRank.Sieve.Pinned.term_jet
#print axioms DyadicRank.Sieve.Pinned.term_cast
#print axioms DyadicRank.Sieve.Pinned.all_entries
#print axioms DyadicRank.Sieve.Pinned.integer_entries
#print axioms DyadicRank.Tape.Words.gate_spec
#print axioms DyadicRank.Tape.Words.frame_save
#print axioms DyadicRank.Tape.Words.write
#print axioms DyadicRank.Tape.Words.advance_spec
#print axioms DyadicRank.Tape.Words.inc_spec
#print axioms DyadicRank.Tape.Words.pop_spec
#print axioms DyadicRank.Tape.Words.rewind_spec
#print axioms DyadicRank.Tape.Words.gradient_spec
#print axioms DyadicRank.Tape.Words.frame_count
#print axioms DyadicRank.Tape.Words.allWords_spec
#print axioms DyadicRank.Sieve.Pinned.convertWeight_spec
#print axioms DyadicRank.Sieve.Pinned.tapeFeed_good
#print axioms DyadicRank.Sieve.Pinned.primes_fit
#print axioms DyadicRank.Sieve.Pinned.tape_entry_bound
#print axioms DyadicRank.Sieve.Pinned.tapeProfile_spec
#print axioms DyadicRank.Sieve.Pinned.tapeProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeTape_spec
#print axioms DyadicRank.Radix.Joint.seed_spec
#print axioms DyadicRank.Radix.Joint.digit_split
#print axioms DyadicRank.Radix.Joint.branches_spec
#print axioms DyadicRank.Radix.Joint.copies_spec
#print axioms DyadicRank.Radix.Joint.lines_spec
#print axioms DyadicRank.Radix.Joint.distribute_spec
#print axioms DyadicRank.Radix.Joint.seed_covers_bus
#print axioms DyadicRank.Radix.Joint.netFee_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.profileGuard_fee
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.profileGuard_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.guard_zero
#print axioms DyadicRank.Sieve.Pinned.entry_middle_cross
#print axioms DyadicRank.Sieve.Pinned.entry_middle_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.signedMul_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.crossTest_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.Cross.symm
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.Cross.trans
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.cross_pivot
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rowTest_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.testColumns_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.matchesFor_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.leader_cross
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.leader_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rowKey_entry
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rowKey_fixed
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.scanKeys_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.keyPass_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.keys_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.keys_positive
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.keys_subset
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.keys_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.expandKeys_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.compactSize_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.compact_reject
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.compactProfile_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.compactProfile_sum
#print axioms DyadicRank.Radix.Joint.round_lines
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointBudget_live
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendProfile_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeCompact_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sendWords_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.entry_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.writeProfile_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.probeBill_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.emptyProfile
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointProfile_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointProfile_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pinAnswers
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPins_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.activePins_iff
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.activePins_card
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.restorePins_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointSolve_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.jointBudget_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.hostDivisor
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.hostFeed_good
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.hostScreen
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.prepareHost_spec
#print axioms DyadicRank.Radix.Joint.scan_width
#print axioms DyadicRank.Radix.Joint.restart
#print axioms DyadicRank.Radix.Joint.cut_width
#print axioms DyadicRank.Radix.Joint.decode_spec
#print axioms DyadicRank.Radix.Joint.run_spec
#print axioms DyadicRank.Radix.Joint.limit_saving
#print axioms DyadicRank.Radix.Joint.update_view
#print axioms DyadicRank.Radix.Joint.scan_cons
#print axioms DyadicRank.Radix.Joint.split_fee
#print axioms DyadicRank.Radix.Joint.scan_spec
#print axioms DyadicRank.Radix.Joint.dispatch_prime
#print axioms DyadicRank.Radix.Joint.drive_prefix
#print axioms DyadicRank.Radix.Joint.sweep_eq
#print axioms DyadicRank.Radix.Joint.bank_account
#print axioms DyadicRank.Radix.Joint.storageBits_le
#print axioms DyadicRank.Radix.Joint.transport_saving
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.probeWeight_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.supportedAt_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.supportCharge_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.rowQuery_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.profileAt_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.profileAt_sum
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.profileCharge_le
#print axioms DyadicRank.Sieve.Pinned.small_pin
#print axioms DyadicRank.Sieve.Pinned.monomial_zero
#print axioms DyadicRank.Sieve.Pinned.pin_monomial
#print axioms DyadicRank.Sieve.Pinned.expand
#print axioms DyadicRank.Sieve.Pinned.pin_eq
#print axioms DyadicRank.Sieve.Pinned.entry_zero
#print axioms DyadicRank.Sieve.Pinned.sum_entry
#print axioms DyadicRank.Radix.PrimeTape.Shift.supplied
#print axioms DyadicRank.Radix.PrimeTape.Shift.generateBank_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.prepared_width
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.shiftCharge_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.shift_transport
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveShift_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.account
#print axioms DyadicRank.Radix.PrimeTape.Shift.storage_le
#print axioms DyadicRank.Radix.PrimeTape.Shift.units_le
#print axioms DyadicRank.Radix.PrimeTape.Shift.below_ports
#print axioms DyadicRank.Radix.PrimeTape.Shift.fifth
#print axioms DyadicRank.Radix.PrimeTape.Shift.parameters
#print axioms DyadicRank.Radix.PrimeTape.Shift.taps_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.fan_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.routeBit_eq
#print axioms DyadicRank.Radix.PrimeTape.Shift.high_zero
#print axioms DyadicRank.Radix.PrimeTape.Shift.low_taps
#print axioms DyadicRank.Radix.PrimeTape.Shift.shiftUnits_eq
#print axioms DyadicRank.Radix.PrimeTape.Shift.registers_start
#print axioms DyadicRank.Radix.PrimeTape.Shift.registers_step
#print axioms DyadicRank.Radix.PrimeTape.Shift.resume_prefix
#print axioms DyadicRank.Radix.PrimeTape.Shift.fill_trace
#print axioms DyadicRank.Radix.PrimeTape.Shift.sweepBank_eq
#print axioms DyadicRank.Radix.PrimeTape.Shift.sweepBank_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.nextCell
#print axioms DyadicRank.Radix.PrimeTape.Shift.drain_stop
#print axioms DyadicRank.Radix.PrimeTape.Shift.drain_more
#print axioms DyadicRank.Radix.PrimeTape.Shift.trace_prefix
#print axioms DyadicRank.Radix.PrimeTape.Shift.insert_eq
#print axioms DyadicRank.Radix.PrimeTape.Shift.fill_take
#print axioms DyadicRank.Radix.PrimeTape.Shift.fill_full
#print axioms DyadicRank.Radix.PrimeTape.Shift.writeUnits_eq
#print axioms DyadicRank.Radix.PrimeTape.Shift.code_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.pop_val
#print axioms DyadicRank.Radix.PrimeTape.Shift.sense_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.recover_spec
#print axioms DyadicRank.Radix.PrimeTape.Shift.packed_succ
#print axioms DyadicRank.Radix.PrimeTape.Shift.packed_lt
#print axioms DyadicRank.Radix.PrimeTape.Shift.empty
#print axioms DyadicRank.Radix.PrimeTape.Shift.read_succ
#print axioms DyadicRank.Radix.PrimeTape.Overlay.runRouted_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.tape_charge
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveRouted_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.replace_transport
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveRouted_spec
#print axioms DyadicRank.Radix.PrimeTape.Overlay.units_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.fee_lower
#print axioms DyadicRank.Radix.PrimeTape.Overlay.units_le
#print axioms DyadicRank.Radix.PrimeTape.Overlay.levels_le
#print axioms DyadicRank.Radix.PrimeTape.Overlay.priced
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.round_capacity
#print axioms DyadicRank.Radix.PrimeTape.Overlay.enabled
#print axioms DyadicRank.Radix.PrimeTape.Overlay.drive_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.totalCost_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.exitPort_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.travel_from
#print axioms DyadicRank.Radix.PrimeTape.Overlay.travel_full
#print axioms DyadicRank.Radix.PrimeTape.Overlay.pairStep_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.portTest_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.portPrime_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.advance_boundary
#print axioms DyadicRank.Radix.PrimeTape.Overlay.portStep_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.writePort_take
#print axioms DyadicRank.Radix.PrimeTape.Overlay.beginPort_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.port_pair
#print axioms DyadicRank.Radix.PrimeTape.Overlay.port_store
#print axioms DyadicRank.Radix.PrimeTape.Overlay.boundary_val
#print axioms DyadicRank.Radix.PrimeTape.Overlay.boundary_bits
#print axioms DyadicRank.Radix.PrimeTape.Overlay.image_ports
#print axioms DyadicRank.Barrel.stages_spec
#print axioms DyadicRank.Barrel.up_spec
#print axioms DyadicRank.Barrel.down_val
#print axioms DyadicRank.Barrel.down_spec
#print axioms DyadicRank.Barrel.subtractWord_spec
#print axioms DyadicRank.Barrel.cut_spec
#print axioms DyadicRank.Barrel.paste_spec
#print axioms DyadicRank.Radix.PrimeTape.fetch_eq
#print axioms DyadicRank.Radix.PrimeTape.write_spec
#print axioms DyadicRank.Radix.PrimeTape.pack_spec
#print axioms DyadicRank.Radix.PrimeTape.pack_space
#print axioms DyadicRank.Radix.PrimeTape.retreat_zero
#print axioms DyadicRank.Radix.PrimeTape.retreat_succ
#print axioms DyadicRank.Radix.PrimeTape.drain_split
#print axioms DyadicRank.Radix.PrimeTape.fee_eq
#print axioms DyadicRank.Radix.PrimeTape.sweep_eq
#print axioms DyadicRank.Radix.PrimeTape.generateTape_spec
#print axioms DyadicRank.Radix.PrimeTape.writeLive_eq
#print axioms DyadicRank.Radix.PrimeTape.packLive_eq
#print axioms DyadicRank.Radix.PrimeTape.tick_zero
#print axioms DyadicRank.Radix.PrimeTape.tick_succ
#print axioms DyadicRank.Radix.PrimeTape.tick_decreases
#print axioms DyadicRank.Radix.PrimeTape.runLive_stop
#print axioms DyadicRank.Radix.PrimeTape.runLive_next
#print axioms DyadicRank.Radix.PrimeTape.updateLive_eq
#print axioms DyadicRank.Radix.PrimeTape.atCut_step
#print axioms DyadicRank.Radix.PrimeTape.liveAt_fields
#print axioms DyadicRank.Radix.PrimeTape.liveAt_start
#print axioms DyadicRank.Radix.PrimeTape.tick_liveAt
#print axioms DyadicRank.Radix.PrimeTape.resume_liveAt
#print axioms DyadicRank.Radix.PrimeTape.sweepLive_run
#print axioms DyadicRank.Radix.PrimeTape.sweepLive_spec
#print axioms DyadicRank.Radix.PrimeTape.products_fit
#print axioms DyadicRank.Radix.PrimeTape.products_liveAt
#print axioms DyadicRank.Radix.PrimeTape.remaining_fee
#print axioms DyadicRank.Radix.PrimeTape.reload_checkpoint
#print axioms DyadicRank.Radix.PrimeTape.pulse_checkpoint
#print axioms DyadicRank.Radix.PrimeTape.pulse_liveAt
#print axioms DyadicRank.Radix.PrimeTape.pulse_exit
#print axioms DyadicRank.Radix.PrimeTape.restart_checkpoint
#print axioms DyadicRank.Radix.PrimeTape.Overlay.partition
#print axioms DyadicRank.Radix.PrimeTape.Overlay.grow
#print axioms DyadicRank.Radix.PrimeTape.Overlay.stack_succ
#print axioms DyadicRank.Radix.PrimeTape.Overlay.block_lt
#print axioms DyadicRank.Radix.PrimeTape.Overlay.stack_lt
#print axioms DyadicRank.Radix.PrimeTape.Overlay.load_take
#print axioms DyadicRank.Radix.PrimeTape.Overlay.unstack
#print axioms DyadicRank.Radix.PrimeTape.Overlay.read_store
#print axioms DyadicRank.Radix.PrimeTape.Overlay.Returns.step
#print axioms DyadicRank.Radix.PrimeTape.Overlay.Layout.fits
#print axioms DyadicRank.Radix.PrimeTape.Overlay.read_image
#print axioms DyadicRank.Radix.PrimeTape.Overlay.firstPrime_image
#print axioms DyadicRank.Radix.PrimeTape.Overlay.move_image
#print axioms DyadicRank.Radix.PrimeTape.Overlay.restart
#print axioms DyadicRank.Radix.PrimeTape.Overlay.seed_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.sweep
#print axioms DyadicRank.Radix.PrimeTape.Overlay.room_le
#print axioms DyadicRank.Radix.PrimeTape.Overlay.cell_lt
#print axioms DyadicRank.Radix.PrimeTape.Overlay.controller_bits
#print axioms DyadicRank.Radix.PrimeTape.Overlay.fixed_prefix
#print axioms DyadicRank.Radix.PrimeTape.Overlay.restart_word
#print axioms DyadicRank.Radix.PrimeTape.Overlay.start_word
#print axioms DyadicRank.Radix.PrimeTape.Overlay.start_safe
#print axioms DyadicRank.Radix.PrimeTape.Overlay.execute_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveOverlay_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveOverlay_spec
#print axioms DyadicRank.Radix.PrimeTape.Overlay.window_read
#print axioms DyadicRank.Radix.PrimeTape.Overlay.paired
#print axioms DyadicRank.Radix.PrimeTape.Overlay.traffic_eq
#print axioms DyadicRank.Radix.PrimeTape.Overlay.traffic_le
#print axioms DyadicRank.Radix.PrimeTape.generateLive_eq
#print axioms DyadicRank.Radix.PrimeTape.atCut_eq
#print axioms DyadicRank.Radix.PrimeTape.product_bits
#print axioms DyadicRank.Radix.PrimeTape.registers
#print axioms DyadicRank.Cache.Slots.screened_width
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.controller_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.prime_space
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.prepared_layout
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveLive_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solveLive_spec
#print axioms DyadicRank.Radix.consumeWith_spec
#print axioms DyadicRank.Radix.generateWith_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.fillLoop_prefix
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.fill_addresses
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.seedWorkspace_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.liveOpen_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.modelOpen_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.liveOpen_space
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.liveOpen_compact
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.opening_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.opening_exponent
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.liveOpen_exponent
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.fillFee_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reuse_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.signed_fill_lt
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oracle_refines
#print axioms DyadicRank.Cache.Slots.Deferred.longest_le
#print axioms DyadicRank.Cache.Slots.Deferred.Sizing.add_spec
#print axioms DyadicRank.Cache.Slots.Deferred.sizeCounts_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.longest_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reserveTape_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reserveTape_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answer_space_at
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reserved_space
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reservationFee_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reserved_exponent
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.Copied.push
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answerStep_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answerLoop_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answerLoop_prefix
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answer_addresses
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.packAnswers_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answer_length
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.directory_answers
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.answer_space
#print axioms DyadicRank.BufferStack.observe_spec
#print axioms DyadicRank.BufferStack.pending_copies
#print axioms DyadicRank.BufferStack.walk_spec
#print axioms DyadicRank.BufferStack.survey_spec
#print axioms DyadicRank.BufferStack.walk_reject
#print axioms DyadicRank.BufferStack.survey_reject_iff
#print axioms DyadicRank.Shared.tensor_pending
#print axioms DyadicRank.Shared.crop_pending
#print axioms DyadicRank.Shared.inverse_pending
#print axioms DyadicRank.Shared.projection_pending
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.continuations_depth
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.frame_limits
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.layout_limits
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.surveyDirectory_spec
#print axioms DyadicRank.BufferStack.payload_le
#print axioms DyadicRank.BufferStack.emitPlan_spec
#print axioms DyadicRank.BufferStack.interpret_code
#print axioms DyadicRank.BufferStack.control_spec
#print axioms DyadicRank.BufferStack.control_le
#print axioms DyadicRank.BufferStack.visits_copies
#print axioms DyadicRank.Shared.tensor_visits
#print axioms DyadicRank.Shared.crop_visits
#print axioms DyadicRank.Shared.inverse_visits
#print axioms DyadicRank.Shared.projection_visits
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.layout_visits
#print axioms DyadicRank.Shared.Ram.Line.Sound.pre
#print axioms DyadicRank.Shared.Ram.Line.Sound.link
#print axioms DyadicRank.Shared.Ram.Line.point_sound
#print axioms DyadicRank.Shared.Ram.Line.call_sound
#print axioms DyadicRank.Shared.Ram.Line.product_sound
#print axioms DyadicRank.Shared.Ram.Line.Sound.agree
#print axioms DyadicRank.Shared.Ram.Pivot.parts_flat
#print axioms DyadicRank.Shared.Ram.Pivot.reduceBlock_sound
#print axioms DyadicRank.Shared.Ram.Pivot.complement_sound
#print axioms DyadicRank.Shared.Ram.Pivot.joinBlock_sound
#print axioms DyadicRank.Shared.Ram.Pivot.descend_sound
#print axioms DyadicRank.Shared.Ram.Pivot.frameLine_sound
#print axioms DyadicRank.Shared.Ram.Pivot.frame_words
#print axioms DyadicRank.Shared.Ram.Pivot.frame_code
#print axioms DyadicRank.Shared.Ram.Pivot.frame_peak
#print axioms DyadicRank.Shared.Ram.Line.Sound.deliver
#print axioms DyadicRank.Shared.Ram.invertOn_spec
#print axioms DyadicRank.Shared.Ram.combine_transfers
#print axioms DyadicRank.Shared.Ram.readInverse_eq
#print axioms DyadicRank.Shared.Ram.solve_read
#print axioms DyadicRank.Shared.Ram.inverse_room
#print axioms DyadicRank.Shared.Ram.rect_stable
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.slice_split
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.tape_split
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramWidth_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramWidth_fits
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.control_directory
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pass_total
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.openSized_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramOpen_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.side_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.directory_bound_linear
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.setup_le_units
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramLimit_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramLimit_exponent
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ramOpen_exponent
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.storedSlice_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.storedTree_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.stored_opening
#print axioms DyadicRank.BufferStack.reserve_spec
#print axioms DyadicRank.BufferStack.release_spec
#print axioms DyadicRank.BufferStack.inspect_spec
#print axioms DyadicRank.BufferStack.bill_le
#print axioms DyadicRank.Shared.with_moves
#print axioms DyadicRank.Shared.checked_rows
#print axioms DyadicRank.Shared.Ram.Change.refl
#print axioms DyadicRank.Shared.Ram.Change.widen
#print axioms DyadicRank.Shared.Ram.Change.trans
#print axioms DyadicRank.Shared.Ram.Below.mono
#print axioms DyadicRank.Shared.Ram.load_eq
#print axioms DyadicRank.Shared.Ram.load_below
#print axioms DyadicRank.Shared.Ram.emit_spec
#print axioms DyadicRank.Shared.Ram.store_spec
#print axioms DyadicRank.Shared.Ram.Produces.changes
#print axioms DyadicRank.Shared.Ram.slot_next
#print axioms DyadicRank.Shared.Ram.slot_ge
#print axioms DyadicRank.Shared.Ram.slot_disjoint
#print axioms DyadicRank.Shared.Ram.dispatch_spec
#print axioms DyadicRank.Shared.Ram.loop_spec
#print axioms DyadicRank.Shared.Ram.mix_below
#print axioms DyadicRank.Shared.Ram.post_eq
#print axioms DyadicRank.Shared.Ram.square_step
#print axioms DyadicRank.Shared.Ram.tensor_top
#print axioms DyadicRank.Shared.Ram.node_spec
#print axioms DyadicRank.Shared.Ram.tensor_spec
#print axioms DyadicRank.Shared.Ram.tensor_read
#print axioms DyadicRank.Shared.Ram.extend_below
#print axioms DyadicRank.Shared.Ram.cropped_spec
#print axioms DyadicRank.Shared.Ram.driver_spec
#print axioms DyadicRank.Shared.Ram.driver_read
#print axioms DyadicRank.Shared.Ram.product_spec
#print axioms DyadicRank.Shared.Ram.grid_charge
#print axioms DyadicRank.Shared.Ram.grid_spec
#print axioms DyadicRank.Shared.Ram.tiles_stable
#print axioms DyadicRank.Shared.Ram.grid_fits
#print axioms DyadicRank.Shared.Ram.putRect_spec
#print axioms DyadicRank.Shared.Ram.residues_ready
#print axioms DyadicRank.Shared.Ram.rect_range
#print axioms DyadicRank.Shared.Ram.execute_spec
#print axioms DyadicRank.Shared.Ram.room
#print axioms DyadicRank.Shared.Ram.applyGrid_spec
#print axioms DyadicRank.Shared.Ram.projectOn_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.Runs.join
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneWrite_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.reference_write
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pass_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.write_charge
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.pass_charge
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.directory_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.directory_pass
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.written_pass
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.checked_pass
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.frame_bound
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.layout_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.frame_price
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.layout_price
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.written_layout
#print axioms DyadicRank.Shared.tensor_peak
#print axioms DyadicRank.Shared.crop_peak
#print axioms DyadicRank.Shared.dyadic_crop_peak
#print axioms DyadicRank.Shared.inverse_peak
#print axioms DyadicRank.Shared.tensor_steps
#print axioms DyadicRank.Shared.crop_steps
#print axioms DyadicRank.Shared.inverse_steps
#print axioms DyadicRank.Shared.tile_area
#print axioms DyadicRank.Shared.projection_peak
#print axioms DyadicRank.Shared.projection_steps
#print axioms DyadicRank.Shared.capacity_mono
#print axioms DyadicRank.Shared.pointer_run
#print axioms DyadicRank.Shared.with_cursor
#print axioms DyadicRank.Shared.cursor_rows
#print axioms DyadicRank.BufferStack.steps_frame
#print axioms DyadicRank.BufferStack.steps_seq
#print axioms DyadicRank.BufferStack.steps_copies
#print axioms DyadicRank.BufferStack.peak_copies
#print axioms DyadicRank.BufferStack.run_code
#print axioms DyadicRank.BufferStack.run_eq
#print axioms DyadicRank.BufferStack.address_lt
#print axioms DyadicRank.BufferStack.address_lt_next
#print axioms DyadicRank.Shared.tiles_eq
#print axioms DyadicRank.Shared.blocked_eq
#print axioms DyadicRank.Shared.solve_eq
#print axioms DyadicRank.Shared.projectBlock_eq
#print axioms DyadicRank.Shared.project_balance
#print axioms DyadicRank.Shared.project_rows
#print axioms DyadicRank.Shared.batch_eq
#print axioms DyadicRank.Shared.hold_eq
#print axioms DyadicRank.Shared.dot48
#print axioms DyadicRank.Shared.finish_eq
#print axioms DyadicRank.Shared.multiply_eq
#print axioms DyadicRank.Shared.prepare_eq
#print axioms DyadicRank.Shared.blockMul_eq
#print axioms DyadicRank.Shared.residual_eq
#print axioms DyadicRank.Shared.merge_eq
#print axioms DyadicRank.Shared.inverse_eq
#print axioms DyadicRank.Shared.inverse_balance
#print axioms DyadicRank.Cache.Slots.Deferred.prefix_size
#print axioms DyadicRank.Cache.Slots.Deferred.copy_within
#print axioms DyadicRank.Cache.Slots.Deferred.emit_within
#print axioms DyadicRank.Cache.Slots.Deferred.capacity_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runPaths_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runInject_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.runCopies_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.solve_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.openTape_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.openWritten_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.sliceFee_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.projectSlice_eq
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.openSlice_spec
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.budget_mono
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.oneLayer
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.gridLayer
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.tilesCover
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.scaleRows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.growth_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.arithmetic_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.calculation_rows
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.layerMoves_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.inverseMoves_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.calculation_le
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.covered
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.kernel_ok
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.cropped_ok
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.invert_ok
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.ratio
#print axioms DyadicRank.Cache.Slots.Deferred.Direct.project_ok
#print axioms DyadicRank.Cache.Slots.Deferred.look_spec
#print axioms DyadicRank.Cache.Slots.Deferred.viewCounts_eq
#print axioms DyadicRank.Cache.Slots.Deferred.jointBits_le
#print axioms DyadicRank.Cache.Slots.Deferred.measureCounts_spec
#print axioms DyadicRank.Cache.Slots.Deferred.emit_spec
#print axioms DyadicRank.Cache.Slots.Deferred.writeTape_spec
#print axioms DyadicRank.Cache.Slots.Deferred.host_bound
#print axioms DyadicRank.Cache.Slots.Deferred.snapshot_fits
#print axioms DyadicRank.Cache.Slots.Deferred.writerFee_mono
#print axioms DyadicRank.Cache.Slots.Deferred.advance_spec
#print axioms DyadicRank.Cache.Slots.Deferred.before_spec
#print axioms DyadicRank.Cache.Slots.Deferred.copyLoop_spec
#print axioms DyadicRank.Cache.Slots.Deferred.copyArray_spec
#print axioms DyadicRank.Cache.Slots.Deferred.segments
#print axioms DyadicRank.Cache.Slots.Deferred.readSlice_eq
#print axioms DyadicRank.Cache.Slots.Deferred.fetchSlice_eq
#print axioms DyadicRank.Cache.Slots.Deferred.fetchTree_eq
#print axioms DyadicRank.Cache.Slots.Deferred.readCounts_writeCounts
#print axioms DyadicRank.Cache.Slots.Deferred.blockSpace
#print axioms DyadicRank.Cache.Slots.Deferred.space
#print axioms DyadicRank.Cache.Slots.Deferred.dataSize
#print axioms DyadicRank.Cache.Slots.Deferred.retained_le
#print axioms DyadicRank.Cache.Slots.Deferred.passFee_mono
#print axioms DyadicRank.Cache.Slots.Deferred.solve_spec
#print axioms DyadicRank.Cache.Slots.Deferred.countPaths_spec
#print axioms DyadicRank.Cache.Slots.Deferred.countInject_spec
#print axioms DyadicRank.Cache.Slots.Deferred.countCopies_spec
#print axioms DyadicRank.Cache.Slots.Deferred.feedFee_le
#print axioms DyadicRank.Cache.Slots.Deferred.feedAt_spec
#print axioms DyadicRank.Cache.Slots.Deferred.scaleAt_spec
#print axioms DyadicRank.Cache.Slots.Deferred.openBlock_spec
#print axioms DyadicRank.Cache.Slots.Deferred.blockFee_le
#print axioms DyadicRank.Cache.Slots.Deferred.openTree_spec
#print axioms DyadicRank.Cache.Slots.Deferred.openSnapshot_spec
#print axioms DyadicRank.Cache.Slots.Deferred.counts_size
#print axioms DyadicRank.Cache.Slots.Deferred.payloadSize_le
#print axioms DyadicRank.Cache.Slots.Deferred.saveBlock_eq
#print axioms DyadicRank.Cache.Slots.Deferred.determinant_le
#print axioms DyadicRank.Cache.Slots.Deferred.saveBlock_le
#print axioms DyadicRank.Cache.Slots.Deferred.build_spec
#print axioms DyadicRank.Cache.Slots.Deferred.save_spec
#print axioms DyadicRank.Cache.Slots.Deferred.headers_spec
#print axioms DyadicRank.Cache.Slots.Deferred.form_spec
#print axioms DyadicRank.MomentGrid.leaf_traffic
#print axioms DyadicRank.MomentGrid.addMoves
#print axioms DyadicRank.MomentGrid.crossMoves_le
#print axioms DyadicRank.MomentGrid.visitMoves_le
#print axioms DyadicRank.MomentGrid.largest_spec
#print axioms DyadicRank.MomentGrid.selectFee_mono
#print axioms DyadicRank.MomentGrid.choose_spec
#print axioms DyadicRank.MomentGrid.selected_eq
#print axioms DyadicRank.MomentGrid.controls_le
#print axioms DyadicRank.Cache.Slots.tiledPaths_spec
#print axioms DyadicRank.Cache.Slots.tiledInject_spec
#print axioms DyadicRank.Cache.Slots.tiledCopies_spec
#print axioms DyadicRank.MomentGrid.pathsAt_spec
#print axioms DyadicRank.MomentGrid.terminal_spec
#print axioms DyadicRank.MomentGrid.branches_le
#print axioms DyadicRank.MomentGrid.injectAt_spec
#print axioms DyadicRank.MomentGrid.leaf_le
#print axioms DyadicRank.MomentGrid.leaf_spec
#print axioms DyadicRank.MomentGrid.bits_spec
#print axioms DyadicRank.MomentGrid.moves_le
#print axioms DyadicRank.MomentGrid.gridMoves_le
#print axioms DyadicRank.MomentGrid.traffic_le
#print axioms DyadicRank.MomentGrid.scalarMoves_le
#print axioms DyadicRank.MomentGrid.visit_ok
#print axioms DyadicRank.MomentGrid.visit_le
#print axioms DyadicRank.MomentGrid.op_le
#print axioms DyadicRank.MomentGrid.rate_nonneg
#print axioms DyadicRank.MomentGrid.grid_le
#print axioms DyadicRank.MomentGrid.stripFee_le
#print axioms DyadicRank.MomentGrid.pairFee_le
#print axioms DyadicRank.MomentGrid.exponent_nonneg
#print axioms DyadicRank.MomentGrid.cross_le
#print axioms DyadicRank.MomentGrid.span_le
#print axioms DyadicRank.MomentGrid.span_spec
#print axioms DyadicRank.MomentGrid.strip_ok
#print axioms DyadicRank.MomentGrid.reconstruct_ok
#print axioms DyadicRank.MomentGrid.table_ok
#print axioms DyadicRank.MomentGrid.grouped_ok
#print axioms DyadicRank.MomentGrid.cross_ok
#print axioms DyadicRank.MomentGrid.setup_le
#print axioms DyadicRank.MomentGrid.square_ok
#print axioms DyadicRank.MomentGrid.slot_injective
#print axioms DyadicRank.MomentGrid.fill_slot
#print axioms DyadicRank.MomentGrid.padded_dot
#print axioms DyadicRank.MomentGrid.laneSum_spec
#print axioms DyadicRank.MomentGrid.product_ok
#print axioms DyadicRank.MomentGrid.count_mono
#print axioms DyadicRank.MomentGrid.single
#print axioms DyadicRank.MomentGrid.columns_le
#print axioms DyadicRank.WordSieve.mergeTransfers_eq
#print axioms DyadicRank.WordSieve.sieveTransfers_le
#print axioms DyadicRank.Cache.Slots.runOpened_spec
#print axioms DyadicRank.Cache.Slots.measuredPaths_spec
#print axioms DyadicRank.Cache.Slots.measuredInject_spec
#print axioms DyadicRank.Cache.Slots.measuredCopies_spec
#print axioms DyadicRank.WordSieve.mapCharged_spec
#print axioms DyadicRank.WordSieve.signedRow_spec
#print axioms DyadicRank.WordSieve.signedPaths_spec
#print axioms DyadicRank.WordSieve.pathStore_spec
#print axioms DyadicRank.Cache.Slots.decodeTree_spec
#print axioms DyadicRank.Cache.Slots.decodeBoards_spec
#print axioms DyadicRank.Cache.Slots.readInt_fits
#print axioms DyadicRank.Cache.Slots.wordProbe_spec
#print axioms DyadicRank.Cache.Slots.readRatio_spec
#print axioms DyadicRank.Cache.Slots.openPanel_spec
#print axioms DyadicRank.Cache.Slots.reopen_length
#print axioms DyadicRank.Cache.Slots.panelCharge_le
#print axioms DyadicRank.Cache.Slots.capture_fits
#print axioms DyadicRank.Hier.chainSum_le
#print axioms DyadicRank.Hier.blockT_ops_at
#print axioms DyadicRank.Hier.countT_ops_at
#print axioms DyadicRank.Hier.contractWords_le
#print axioms DyadicRank.Hier.contractWords_spec
#print axioms DyadicRank.WordSieve.injectionLeaves_le
#print axioms DyadicRank.WordSieve.unpack_repr
#print axioms DyadicRank.WordSieve.injectLeaf_spec
#print axioms DyadicRank.WordSieve.evalRows_spec
#print axioms DyadicRank.WordSieve.injectStore_spec
#print axioms DyadicRank.Radix.generate_priced
#print axioms DyadicRank.Cache.Slots.screened_priced
#print axioms DyadicRank.Cache.Slots.screened_le
#print axioms DyadicRank.Cache.Slots.pipeline_le
#print axioms DyadicRank.WordSieve.collect_extra
#print axioms DyadicRank.WordSieve.runWith_spec
#print axioms DyadicRank.WordSieve.visit_le_leafSum
#print axioms DyadicRank.WordSieve.leafSum_le
#print axioms DyadicRank.Cache.Slots.pipeline_spec
#print axioms DyadicRank.Cache.Slots.runPaths_spec
#print axioms DyadicRank.Cache.Slots.runInject_spec
#print axioms DyadicRank.Cache.Slots.runCopies_spec
#print axioms DyadicRank.Cache.Slots.rectangleUnits_le
#print axioms DyadicRank.Cache.Slots.rowOrder_size
#print axioms DyadicRank.Cache.Slots.packedBits_le
#print axioms DyadicRank.Cache.Slots.buildPanel_spec
#print axioms DyadicRank.Cache.Slots.buildTree_spec
#print axioms DyadicRank.Cache.Slots.buildArchive_spec
#print axioms DyadicRank.Cache.Slots.queryUnits_le
#print axioms DyadicRank.Cache.Slots.panelBatch_le
#print axioms DyadicRank.Cache.Slots.panelTree_le
#print axioms DyadicRank.Cache.Slots.chosen_le
#print axioms DyadicRank.Cache.panelBatch_spec
#print axioms DyadicRank.PanelVote.engineWidth_spec
#print axioms DyadicRank.PanelVote.inverseFee_covers
#print axioms DyadicRank.PanelVote.voteFee_mono
#print axioms DyadicRank.Sparse.reconstruction_count_nat
#print axioms DyadicRank.Cache.Slots.chosen_rank
#print axioms DyadicRank.Cache.Slots.packedRun_le
#print axioms DyadicRank.Bits.wordWidth_mono
#print axioms DyadicRank.Bits.uniformBudget_le
#print axioms DyadicRank.Bits.oddSearch_mono
#print axioms DyadicRank.Bits.boardRate_mono
#print axioms DyadicRank.Bits.divisor_amortized
#print axioms DyadicRank.Cache.Slots.projection_prefix
#print axioms DyadicRank.Cache.Slots.blockTable_eq
#print axioms DyadicRank.Cache.Slots.blockDivisor_eq
#print axioms DyadicRank.Cache.Slots.packedRun_eq
#print axioms DyadicRank.Gram.det_int_gram_le
#print axioms DyadicRank.Bits.divisor_prime_count
#print axioms DyadicRank.Radix.generate_fixed
#print axioms DyadicRank.Bits.panelTrial_spec
#print axioms DyadicRank.Bits.panelPrime_fits
#print axioms DyadicRank.Bits.panelRun_spec
#print axioms DyadicRank.Bits.panel_prime_count
#print axioms DyadicRank.Bits.boardDivisor_spec
#print axioms DyadicRank.Bits.oddSearch_le
#print axioms DyadicRank.Bits.scalarCRT_le
#print axioms DyadicRank.Bits.boardBudget_le
#print axioms DyadicRank.Bits.boardDivisor_exponent
#print axioms DyadicRank.Bits.divisor_radius
#print axioms DyadicRank.Cache.Slots.capture_radius
#print axioms DyadicRank.Sparse.BasisFor.factor
#print axioms DyadicRank.Cache.Slots.capture_bounds
#print axioms DyadicRank.Cache.Slots.capture_holds
#print axioms DyadicRank.Cache.Slots.screened_spec
#print axioms DyadicRank.Cache.Slots.panelPaths_spec
#print axioms DyadicRank.Cache.Slots.panelInject_spec
#print axioms DyadicRank.Cache.Slots.panelCopies_spec
#print axioms DyadicRank.PanelDet.same_spec
#print axioms DyadicRank.PanelDet.exchange_spec
#print axioms DyadicRank.PanelDet.priced_le
#print axioms DyadicRank.Rank48.prepare_spec
#print axioms DyadicRank.PanelDet.trialCost_le
#print axioms DyadicRank.PanelDet.side_sq_le
#print axioms DyadicRank.PanelDet.scale_exponent
#print axioms DyadicRank.PanelDet.trialCost_exponent
#print axioms DyadicRank.Cache.gather_array
#print axioms DyadicRank.Cache.Slots.chosenRun_spec
#print axioms DyadicRank.Cache.Slots.chosenRun_read
#print axioms DyadicRank.Original.rectangle_ok
#print axioms DyadicRank.Original.back_ok
#print axioms DyadicRank.Original.thin_solve
#print axioms DyadicRank.Original.thin_back
#print axioms DyadicRank.Original.discover_ok
#print axioms DyadicRank.Original.tally_ok
#print axioms DyadicRank.Original.counted_ok
#print axioms DyadicRank.Original.search_ok
#print axioms DyadicRank.Original.determinant_ok
#print axioms DyadicRank.Original.binaryAll_ok
#print axioms DyadicRank.Quadrants.bitAll_ok
#print axioms DyadicRank.Quadrants.outer_ok
#print axioms DyadicRank.Quadrants.joint_ok
#print axioms DyadicRank.Quadrants.odd_joint
#print axioms DyadicRank.Quadrants.binary_joint
#print axioms DyadicRank.Quadrants.solve_ok
#print axioms DyadicRank.Quadrants.inverse
#print axioms DyadicRank.Quadrants.run_ok
#print axioms DyadicRank.Quadrants.exact_rank
#print axioms DyadicRank.Quadrants.total_work
#print axioms DyadicRank.TileController.compileWords_spec
#print axioms DyadicRank.TileController.compileBits_spec
#print axioms DyadicRank.Rank48.generate_eq
#print axioms DyadicRank.Rank48.auxiliary_spec
#print axioms DyadicRank.Rank48.binaryProduct_ok
#print axioms DyadicRank.Cache.Slots.parallel
#print axioms DyadicRank.Cache.Slots.paths_eq
#print axioms DyadicRank.GridMoments.paths
#print axioms DyadicRank.Rank48.tensor
#print axioms DyadicRank.Rank48.read
#print axioms DyadicRank.Rank48.read_binary
#print axioms DyadicRank.Rank48.grid_le
#print axioms DyadicRank.Rank48.exponent
#print axioms DyadicRank.SevenWords.analyze_ok
#print axioms DyadicRank.SevenWords.analyzeCost_le
#print axioms DyadicRank.Rank48.analyze48_ok
#print axioms DyadicRank.Rank48.analysisCost_le
#print axioms DyadicRank.RankCertificate.complete
#print axioms DyadicRank.RankCertificate.check_iff
#print axioms DyadicRank.RankCertificate.inspect_ok
#print axioms DyadicRank.SevenWords.accepts_iff
#print axioms DyadicRank.SevenWords.adaptive_ok
#print axioms DyadicRank.Rank48.guardedCost_le
#print axioms DyadicRank.Cache.Slots.saveRun_spec
#print axioms DyadicRank.Cache.Slots.from_lists
#print axioms DyadicRank.Cache.Slots.copies_spec
#print axioms DyadicRank.Bits.uniformTable_spec
#print axioms DyadicRank.Bits.uniformFeed_spec
#print axioms DyadicRank.Bits.recoverAny_spec
#print axioms DyadicRank.Cache.unpack_pack
#print axioms DyadicRank.Cache.pack_total
#print axioms DyadicRank.Cache.decode_pack
#print axioms DyadicRank.Cache.retain
#print axioms DyadicRank.Cache.batch_spec
#print axioms DyadicRank.Cache.tree_spec
#print axioms DyadicRank.Cache.tree_tests
#print axioms DyadicRank.Cache.panel_result
#print axioms DyadicRank.Cache.slotBoard_spec
#print axioms DyadicRank.SevenWords.scalar
#print axioms DyadicRank.SevenWords.add_ok
#print axioms DyadicRank.SevenWords.sub_ok
#print axioms DyadicRank.SevenWords.step_ok
#print axioms DyadicRank.SevenWords.mul_ok
#print axioms DyadicRank.SevenWords.padded_ok
#print axioms DyadicRank.SevenWords.square_ok
#print axioms DyadicRank.SevenWords.columns_le
#print axioms DyadicRank.SevenWords.read_tile
#print axioms DyadicRank.SevenWords.read_seven
#print axioms DyadicRank.SevenWords.grid_bound
#print axioms DyadicRank.SevenWords.seven_bound
#print axioms DyadicRank.SevenProduct.stage_spec
#print axioms DyadicRank.SevenProduct.run_spec
#print axioms DyadicRank.SevenProduct.product_spec
#print axioms DyadicRank.SevenProduct.rate
#print axioms DyadicRank.SevenProduct.read_grid
#print axioms DyadicRank.SevenProduct.grid_rate
#print axioms DyadicRank.Cache.unique_spec
#print axioms DyadicRank.Cache.merge_spec
#print axioms DyadicRank.Cache.positions

section
variable {V : Type} [Fintype V] [DecidableEq V]

example (o : Order V) (N : V → Finset V) (u v : V → ℚ) (ws : Fin 3 → List (V → ℚ)) :
    parallel o (adj N) u v ws =
      ∑ x, ∑ y, u x * v y *
        ∑ f : (i : Fin 3) → Fin (ws i).length → V, ∏ i, walk (adj N) (ws i) x y (f i) :=
  parallel_literal o _ _ _ _

example (o : Order V) (N : V → Finset V) (h : ∀ x, x ∉ N x) (p : ℕ) :
    biclique o N (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1) =
      ∑ x, ∑ y, if x ≠ y then
        ∑ f : Fin p → V, if Function.Injective f ∧
          ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
          then (1 : ℚ) else 0 else 0 := by
  rw [biclique_literal o N h]
  simp
end

example : (discover [false, true] [false, true]
    (Matrix.of fun i j => if i = j then 1 else 0)).length = 2 := by
  simp [discover, DyadicRank.residual]

example : Bits.plus 4 11 9 8 = (6, 10) := by decide
example : Bits.times 4 11 9 4 8 = (6, 80) := by decide

example : signedCRT [3,5] (by decide) 7 (fun p => ((-7 : ℤ) : ZMod p)) = -7 := by
  apply signedCRT_exact _ _ _ _ _ _ _ _ (fun _ _ => rfl)
  · simp
  · decide
  · decide

/- The same integer diagonal loses one pivot modulo 2, and none modulo 3. -/
example : (Pivot.scan [false, true] [false, true] (Matrix.of fun i j =>
    if i = j then (if i then 1 else 2 : ZMod 2) else 0)).card = 1 := by decide

example : (Pivot.scan [false, true] [false, true] (Matrix.of fun i j =>
    if i = j then (if i then 1 else 2 : ZMod 3) else 0)).card = 2 := by
  simp [Pivot.scan, DyadicRank.residual, show (2 : ZMod 3) ≠ 0 by decide]

/- An edge listed twice in each direction, two parallel copies of that
edge and signed endpoint weights. There are two ordered contributions. -/
example (o : Order Bool) (R : ℕ) :
    Hier.exactRun o (fun i => [!i,!i]) R 3 [[],[]] (fun _ => -3) (fun _ => 2) = -12 := by
  rw [Hier.exactRun_eq]
  · norm_num [Hier.total, Hier.kernel, Sparse.edge, Fintype.sum_bool]
  · intro i; norm_num
  · intro i; norm_num
  · simp

#check DyadicRank.Net.scalar_eq
#check DyadicRank.Net.requests_width
#check DyadicRank.Binary.eval_hist
#check DyadicRank.Necklace.count_eq
#check DyadicRank.raw_rank
#check DyadicRank.Patch.apply_bound
#check DyadicRank.Raw.output_exact
#check DyadicRank.Raw.residue_count
#check DyadicRank.Tape.conditioned
#check DyadicRank.treeTiles_le
#check DyadicRank.TileController.power_spec
#check DyadicRank.TileController.below_spec
#check DyadicRank.TileController.select_spec
#check DyadicRank.TileController.schedule_spec
#check DyadicRank.TileController.run_spec
#check DyadicRank.TileController.measure_spec
#check DyadicRank.TileController.width_spec
#check DyadicRank.TileController.halves_spec
#check DyadicRank.TileController.build_spec
#check DyadicRank.TileController.compile_spec
#check DyadicRank.TileController.compile_cost_le
#check DyadicRank.TileGrid.count_eq
#check DyadicRank.TileGrid.index_block
#check DyadicRank.TileGrid.read_run
#check DyadicRank.TileGrid.columns_run
#check DyadicRank.TileGrid.price_run
#check DyadicRank.TileGrid.execute_price
#check DyadicRank.TileGrid.eval_price
#check DyadicRank.TileGrid.eval_compile_le
#check DyadicRank.TileGrid.eval_correct
#check DyadicRank.path_width
#check DyadicRank.cycles_literal
#check DyadicRank.biclique_literal
#check DyadicRank.parallel_literal
#check DyadicRank.treeCharge_le
#print axioms DyadicCycleCount.oneTaggedBlock
#print axioms DyadicCycleCount.groupMixedTerm
#print axioms DyadicCycleCount.occupiedMixedTrace
#print axioms DyadicCycleCount.fourth_trace
#print axioms DyadicRank.factor_exists
#print axioms DyadicRank.coord_bound
#print axioms DyadicRank.balanced_eq
#print axioms DyadicRank.path_width
#print axioms DyadicRank.dyadic_eq
#print axioms DyadicRank.parallel_literal
#print axioms DyadicRank.biclique_literal
#print axioms DyadicRank.biclique_copies
#print axioms DyadicRank.cycles_literal
#print axioms DyadicRank.theta_exponent
#print axioms DyadicRank.treeCharge_le

#print axioms DyadicRank.residual_rank_lt
#print axioms DyadicRank.recover_spec
#print axioms DyadicRank.raw_rank
#print axioms DyadicRank.Patch.apply_bound
#print axioms DyadicRank.Patch.path_apply
#print axioms DyadicRank.Raw.mem_maps
#print axioms DyadicRank.treeTiles_le
#print axioms DyadicRank.TileController.power_spec
#print axioms DyadicRank.TileController.below_spec
#print axioms DyadicRank.TileController.select_spec
#print axioms DyadicRank.TileController.schedule_spec
#print axioms DyadicRank.TileController.run_spec
#print axioms DyadicRank.TileController.measure_spec
#print axioms DyadicRank.TileController.width_spec
#print axioms DyadicRank.TileController.halves_spec
#print axioms DyadicRank.TileController.build_spec
#print axioms DyadicRank.TileController.compile_spec
#print axioms DyadicRank.TileController.compile_cost_le
#print axioms DyadicRank.TileGrid.count_eq
#print axioms DyadicRank.TileGrid.index_block
#print axioms DyadicRank.TileGrid.read_run
#print axioms DyadicRank.TileGrid.columns_run
#print axioms DyadicRank.TileGrid.price_run
#print axioms DyadicRank.TileGrid.execute_price
#print axioms DyadicRank.TileGrid.eval_price
#print axioms DyadicRank.TileGrid.eval_compile_le
#print axioms DyadicRank.TileGrid.eval_correct
#print axioms DyadicRank.enough_primes
#print axioms DyadicRank.primes_spec
#print axioms DyadicRank.prime_bound
#print axioms DyadicRank.signedCRT_exact
#print axioms DyadicRank.reconstruct_exact
#print axioms DyadicRank.Tape.sweep_correct
#print axioms DyadicRank.Tape.sweep_cost
#print axioms DyadicRank.Tape.compile_correct
#print axioms DyadicRank.Tape.conditioned
#print axioms DyadicRank.Tape.profiles_eq
#print axioms DyadicRank.Raw.mass_bound
#print axioms DyadicRank.Raw.reverse_cost
#print axioms DyadicRank.Raw.output_exact
#print axioms DyadicRank.Raw.residue_count
#print axioms DyadicRank.Bits.plus_spec
#print axioms DyadicRank.Bits.times_spec
#print axioms DyadicRank.Gram.cap_bits
#print axioms DyadicRank.Gram.gram_rank
#print axioms DyadicRank.Gram.scaled
#print axioms DyadicRank.Gram.good_det
#print axioms DyadicRank.Gram.crt_exact

#print axioms DyadicRank.bicliqueCount_eq
#print axioms DyadicRank.Necklace.orbit_size
#print axioms DyadicRank.Necklace.normalization
#print axioms DyadicRank.Necklace.count_eq
#print axioms DyadicRank.lift_width
#print axioms DyadicRank.Net.point_rank
#print axioms DyadicRank.Net.kernel_eq
#print axioms DyadicRank.Net.kernel_width
#print axioms DyadicRank.Net.requests_width
#print axioms DyadicRank.Net.scalar_eq
#print axioms DyadicRank.Binary.tags
#print axioms DyadicRank.Binary.occupied
#print axioms DyadicRank.Binary.walsh_eq
#print axioms DyadicRank.Binary.work_eq
#print axioms DyadicRank.Binary.eval_hist

#check DyadicRank.Pivot.modularRows_spec
#check DyadicRank.Sparse.factor
#check DyadicRank.Sparse.totalPrice
#check DyadicRank.Hier.build_product
#check DyadicRank.Sparse.raw_product
#print axioms DyadicRank.Pivot.selected
#print axioms DyadicRank.Pivot.witness
#print axioms DyadicRank.Pivot.reduction_le
#print axioms DyadicRank.Pivot.detects
#print axioms DyadicRank.Pivot.modularRows_spec
#print axioms DyadicRank.Sparse.gram_eq
#print axioms DyadicRank.Sparse.keep_spec
#print axioms DyadicRank.Sparse.merge
#print axioms DyadicRank.Sparse.tree_basis
#print axioms DyadicRank.Sparse.rounds_le
#print axioms DyadicRank.Sparse.plan_bound
#print axioms DyadicRank.Sparse.numerator_bound
#print axioms DyadicRank.Sparse.table_eq
#print axioms DyadicRank.Sparse.plan_det
#print axioms DyadicRank.Sparse.factor
#print axioms DyadicRank.Sparse.projection_le
#print axioms DyadicRank.Sparse.factorPrice_le
#print axioms DyadicRank.Hier.mv_ok
#print axioms DyadicRank.Hier.update_ok
#print axioms DyadicRank.Hier.product_ok
#print axioms DyadicRank.Hier.product_width
#print axioms DyadicRank.Hier.mulCost_le
#print axioms DyadicRank.Hier.build_product
#print axioms DyadicRank.Sparse.strip_ok
#print axioms DyadicRank.Sparse.build_ok
#print axioms DyadicRank.Sparse.build_fits
#print axioms DyadicRank.Sparse.raw_product
#print axioms DyadicRank.Sparse.arcs_split
#print axioms DyadicRank.Sparse.cutPrice_le
#print axioms DyadicRank.Sparse.totalPrice

#check DyadicRank.Hier.raw_path
#check DyadicRank.Hier.raw_parallel
#check DyadicRank.Hier.raw_biclique
#check DyadicRank.Sparse.common_bits
#check DyadicRank.Hier.signed_schedule
#print axioms DyadicRank.Hier.accumulate_eq
#print axioms DyadicRank.Hier.flip_cost
#print axioms DyadicRank.Hier.product_mixed
#print axioms DyadicRank.Hier.scale_ok
#print axioms DyadicRank.Hier.scaleCost_le
#print axioms DyadicRank.Hier.chain_fits
#print axioms DyadicRank.Hier.stored_kernel
#print axioms DyadicRank.Hier.stored_ok
#print axioms DyadicRank.Hier.chainCost_le
#print axioms DyadicRank.Hier.raw_path
#print axioms DyadicRank.Hier.point_eq
#print axioms DyadicRank.Hier.dimensions
#print axioms DyadicRank.Hier.pair_eq
#print axioms DyadicRank.Hier.rectangle_eq
#print axioms DyadicRank.Hier.count_eq
#print axioms DyadicRank.Hier.run_eq
#print axioms DyadicRank.Hier.raw_parallel
#print axioms DyadicRank.Hier.inject_eq
#print axioms DyadicRank.Hier.raw_biclique
#print axioms DyadicRank.Hier.rectCost_le
#print axioms DyadicRank.Hier.traversal_le
#print axioms DyadicRank.Hier.work_le
#print axioms DyadicRank.Sparse.asStrip_ok
#print axioms DyadicRank.Sparse.over_fits
#print axioms DyadicRank.Sparse.common_pos
#print axioms DyadicRank.Sparse.common_bits
#print axioms DyadicRank.Sparse.build_mod
#print axioms DyadicRank.Hier.total_parallel
#print axioms DyadicRank.Hier.total_bound
#print axioms DyadicRank.Hier.fieldRun_eq
#print axioms DyadicRank.Hier.exactRun_eq
#print axioms DyadicRank.Hier.chosen_le
#print axioms DyadicRank.Hier.price_le
#print axioms DyadicRank.Hier.signed_schedule


set_option maxRecDepth 4096 in
example : Bits.reciprocal 3 7 3 = (5,288) := by decide
example : Bits.reciprocal 1 2 1 = (1,16) := by decide
example : Bits.divide 4 12 6 60 = (5,0,30) := by decide
example : Bits.divide 4 12 6 59 = (4,11,30) := by decide
example : (Route.mask ([3,1,3,1,3] : List (Fin 4))).keys = [1,3] := by decide
example : Route.hits (Route.mask ([3,1,3] : List (Fin 4))) [2,1,0,3] = (2,12) := by decide

#check DyadicRank.Route.routed_total
#check DyadicRank.Route.trace_le
#check DyadicRank.Route.order_selection
#check DyadicRank.Bits.word_basis
#check DyadicRank.Bits.multiplyAdd_spec
#check DyadicRank.Sieve.literal
#check DyadicRank.Sieve.finish_spec
#check DyadicRank.Sieve.all_calls
#print axioms DyadicRank.Route.Trie.read_put
#print axioms DyadicRank.Route.Trie.put_size
#print axioms DyadicRank.Route.pack_spec
#print axioms DyadicRank.Route.pack_cost
#print axioms DyadicRank.Route.pack_space
#print axioms DyadicRank.Route.hits_spec
#print axioms DyadicRank.Route.panel_spec
#print axioms DyadicRank.Route.panel_cost
#print axioms DyadicRank.Route.dot_spec
#print axioms DyadicRank.Route.query_eq
#print axioms DyadicRank.Route.route_cost
#print axioms DyadicRank.Route.order_cost
#print axioms DyadicRank.Route.support_eq
#print axioms DyadicRank.Route.materialize_eq
#print axioms DyadicRank.Route.batch_le
#print axioms DyadicRank.Route.queries_le
#print axioms DyadicRank.Route.order_access
#print axioms DyadicRank.Route.addresses
#print axioms DyadicRank.Route.trace_le
#print axioms DyadicRank.Route.routed_total
#print axioms DyadicRank.Route.selectPanel_spec
#print axioms DyadicRank.Route.selection_le
#print axioms DyadicRank.Route.order_selection
#print axioms DyadicRank.Hier.masked_bound
#print axioms DyadicRank.Hier.count_cast
#print axioms DyadicRank.Hier.fieldOn_eq
#print axioms DyadicRank.Hier.exactOn_eq
#print axioms DyadicRank.Hier.price_at
#print axioms DyadicRank.Bits.divide_spec
#print axioms DyadicRank.Bits.times_aux
#print axioms DyadicRank.Bits.power_spec
#print axioms DyadicRank.Bits.reciprocal_spec
#print axioms DyadicRank.Bits.reduce_spec
#print axioms DyadicRank.Bits.cell_spec
#print axioms DyadicRank.Bits.pivot_spec
#print axioms DyadicRank.Bits.eliminate_spec
#print axioms DyadicRank.Bits.select_spec
#print axioms DyadicRank.Bits.trial_spec
#print axioms DyadicRank.Bits.trials_spec
#print axioms DyadicRank.Bits.cubic
#print axioms DyadicRank.Bits.prime_fits
#print axioms DyadicRank.Bits.gramTrials_spec
#print axioms DyadicRank.Bits.tree_price
#print axioms DyadicRank.Bits.word_basis
#print axioms DyadicRank.Bits.dotAdd_spec
#print axioms DyadicRank.Bits.multiplyAdd_spec
#print axioms DyadicRank.Bits.tile_cubic
#print axioms DyadicRank.Sieve.initial
#print axioms DyadicRank.Sieve.merge_small
#print axioms DyadicRank.Sieve.visit_eq
#print axioms DyadicRank.Sieve.visit_const
#print axioms DyadicRank.Sieve.visit_le
#print axioms DyadicRank.Sieve.leaf_eq
#print axioms DyadicRank.Sieve.labeled_eq
#print axioms DyadicRank.Sieve.literal
#print axioms DyadicRank.Sieve.normalized_eq
#print axioms DyadicRank.Sieve.exponent_mono
#print axioms DyadicRank.Sieve.overhead_le
#print axioms DyadicRank.Sieve.terminal_le
#print axioms DyadicRank.Sieve.all_calls
#print axioms DyadicRank.Sieve.choices_card
#print axioms DyadicRank.Sieve.edges_inj
#print axioms DyadicRank.Sieve.normalized_edges
#print axioms DyadicRank.Sieve.numerator_le
#print axioms DyadicRank.Sieve.numerator_eq
#print axioms DyadicRank.Sieve.finish_spec
#print axioms DyadicRank.Sieve.subtotals
#print axioms DyadicRank.Sieve.accumulator

#check DyadicRank.Four.corrected
#check DyadicRank.Tape.stacked_conditioned
#check DyadicRank.Hier.dual_count
#print axioms DyadicRank.Tape.replay
#print axioms DyadicRank.Tape.storage
#print axioms DyadicRank.Tape.stacked_spec
#print axioms DyadicRank.Tape.stacked_conditioned
#print axioms DyadicRank.Hier.map_holds
#print axioms DyadicRank.Hier.dual_fits
#print axioms DyadicRank.Hier.dual_count
#print axioms DyadicRank.Four.trace_eq
#print axioms DyadicRank.Four.injective_sum
#print axioms DyadicRank.Four.first_eq
#print axioms DyadicRank.Four.both_eq
#print axioms DyadicRank.Four.corrected

/- Identity labelings are injective; alternating ones are not. -/
example : CycleKernel.pattern Six.shapes (fun i : ZMod 6 => i) = 12 := by decide +kernel
example : CycleKernel.pattern Six.shapes ![(0 : Fin 2), 1, 0, 1, 0, 1] = 0 := by decide +kernel
example : CycleKernel.pattern Seven.shapes (fun i : ZMod 7 => i) = 14 := by decide +kernel
example : CycleKernel.pattern Seven.shapes ![(0 : Fin 3), 1, 0, 1, 0, 1, 2] = 0 := by
  decide +kernel
example : CycleKernel.pattern Eight.shapes (fun i : ZMod 8 => i) = 16 := by decide +kernel
example : CycleKernel.pattern Eight.shapes ![(0 : Fin 3), 1, 2, 0, 1, 2, 0, 1] = 0 := by
  decide +kernel

#check DyadicRank.Six.corrected
#check DyadicRank.Seven.corrected
#check DyadicRank.Eight.corrected
#print axioms DyadicRank.CycleKernel.mem_canon
#print axioms DyadicRank.CycleKernel.canon_mem
#print axioms DyadicRank.CycleKernel.pattern_eq
#print axioms DyadicRank.CycleKernel.walk_turn
#print axioms DyadicRank.CycleKernel.motion_sum
#print axioms DyadicRank.CycleKernel.pattern_sum
#print axioms DyadicRank.CycleKernel.labeled_sum
#print axioms DyadicRank.CycleKernel.scaled
#print axioms DyadicRank.CycleKernel.labeled_eq
#print axioms DyadicRank.CycleKernel.sum_motions
#print axioms DyadicRank.CycleKernel.turn_mul
#print axioms DyadicRank.CycleKernel.pattern_turn
#print axioms DyadicRank.CycleKernel.loopless_turn
#print axioms DyadicRank.CycleKernel.distinct_turn
#print axioms DyadicRank.CycleKernel.ofList_act
#print axioms DyadicRank.CycleKernel.least_eq
#print axioms DyadicRank.CycleKernel.covers_spec
#print axioms DyadicRank.CycleKernel.walk_folds
#print axioms DyadicRank.CycleKernel.hom_folds
#print axioms DyadicRank.Six.table
#print axioms DyadicRank.Six.hom_eq
#print axioms DyadicRank.Six.hom_nil
#print axioms DyadicRank.Six.hom_02
#print axioms DyadicRank.Six.hom_03
#print axioms DyadicRank.Six.hom_0213
#print axioms DyadicRank.Six.hom_0235
#print axioms DyadicRank.Six.hom_0214
#print axioms DyadicRank.Six.hom_0314
#print axioms DyadicRank.Six.hom_031425
#print axioms DyadicRank.Six.hom_021435
#print axioms DyadicRank.Six.hom_0224
#print axioms DyadicRank.Six.hom_022413
#print axioms DyadicRank.Six.hom_02241335
#print axioms DyadicRank.Six.corrected
#print axioms DyadicRank.Seven.table
#print axioms DyadicRank.Seven.hom_eq
#print axioms DyadicRank.Seven.pow_three_comm
#print axioms DyadicRank.Seven.hom_nil
#print axioms DyadicRank.Seven.hom_02
#print axioms DyadicRank.Seven.hom_03
#print axioms DyadicRank.Seven.hom_0213
#print axioms DyadicRank.Seven.hom_0316
#print axioms DyadicRank.Seven.hom_0224
#print axioms DyadicRank.Seven.hom_0513
#print axioms DyadicRank.Seven.hom_0514
#print axioms DyadicRank.Seven.hom_0314
#print axioms DyadicRank.Seven.hom_0315
#print axioms DyadicRank.Seven.hom_023546
#print axioms DyadicRank.Seven.hom_051326
#print axioms DyadicRank.Seven.hom_031524
#print axioms DyadicRank.Seven.hom_022413
#print axioms DyadicRank.Seven.hom_022435
#print axioms DyadicRank.Seven.hom_022436
#print axioms DyadicRank.Seven.hom_031526
#print axioms DyadicRank.Seven.hom_02241335
#print axioms DyadicRank.Seven.hom_02251346
#print axioms DyadicRank.Seven.hom_02251436
#print axioms DyadicRank.Seven.corrected
#print axioms DyadicRank.Eight.checked1
#print axioms DyadicRank.Eight.checked2
#print axioms DyadicRank.Eight.checked3
#print axioms DyadicRank.Eight.table
#print axioms DyadicRank.Eight.fold_nil
#print axioms DyadicRank.Eight.fold_02
#print axioms DyadicRank.Eight.fold_03
#print axioms DyadicRank.Eight.fold_04
#print axioms DyadicRank.Eight.fold_0204
#print axioms DyadicRank.Eight.fold_0205
#print axioms DyadicRank.Eight.fold_0213
#print axioms DyadicRank.Eight.fold_0214
#print axioms DyadicRank.Eight.fold_0215
#print axioms DyadicRank.Eight.fold_0235
#print axioms DyadicRank.Eight.fold_0236
#print axioms DyadicRank.Eight.fold_0237
#print axioms DyadicRank.Eight.fold_0246
#print axioms DyadicRank.Eight.fold_0314
#print axioms DyadicRank.Eight.fold_0315
#print axioms DyadicRank.Eight.fold_0316
#print axioms DyadicRank.Eight.fold_0347
#print axioms DyadicRank.Eight.fold_0415
#print axioms DyadicRank.Eight.fold_0426
#print axioms DyadicRank.Eight.fold_020406
#print axioms DyadicRank.Eight.fold_020413
#print axioms DyadicRank.Eight.fold_020415
#print axioms DyadicRank.Eight.fold_020416
#print axioms DyadicRank.Eight.fold_020417
#print axioms DyadicRank.Eight.fold_020457
#print axioms DyadicRank.Eight.fold_020513
#print axioms DyadicRank.Eight.fold_020514
#print axioms DyadicRank.Eight.fold_020536
#print axioms DyadicRank.Eight.fold_020537
#print axioms DyadicRank.Eight.fold_020546
#print axioms DyadicRank.Eight.fold_021346
#print axioms DyadicRank.Eight.fold_021347
#print axioms DyadicRank.Eight.fold_021435
#print axioms DyadicRank.Eight.fold_021436
#print axioms DyadicRank.Eight.fold_021437
#print axioms DyadicRank.Eight.fold_021457
#print axioms DyadicRank.Eight.fold_021536
#print axioms DyadicRank.Eight.fold_021537
#print axioms DyadicRank.Eight.fold_021546
#print axioms DyadicRank.Eight.fold_023647
#print axioms DyadicRank.Eight.fold_023746
#print axioms DyadicRank.Eight.fold_031425
#print axioms DyadicRank.Eight.fold_031426
#print axioms DyadicRank.Eight.fold_031526
#print axioms DyadicRank.Eight.fold_031547
#print axioms DyadicRank.Eight.fold_031625
#print axioms DyadicRank.Eight.fold_041526
#print axioms DyadicRank.Eight.fold_02040613
#print axioms DyadicRank.Eight.fold_02040615
#print axioms DyadicRank.Eight.fold_02041315
#print axioms DyadicRank.Eight.fold_02041316
#print axioms DyadicRank.Eight.fold_02041357
#print axioms DyadicRank.Eight.fold_02041517
#print axioms DyadicRank.Eight.fold_02041536
#print axioms DyadicRank.Eight.fold_02041537
#print axioms DyadicRank.Eight.fold_02041635
#print axioms DyadicRank.Eight.fold_02041657
#print axioms DyadicRank.Eight.fold_02041735
#print axioms DyadicRank.Eight.fold_02051316
#print axioms DyadicRank.Eight.fold_02051346
#print axioms DyadicRank.Eight.fold_02051347
#print axioms DyadicRank.Eight.fold_02051416
#print axioms DyadicRank.Eight.fold_02051436
#print axioms DyadicRank.Eight.fold_02051437
#print axioms DyadicRank.Eight.fold_02053647
#print axioms DyadicRank.Eight.fold_02053746
#print axioms DyadicRank.Eight.fold_02134657
#print axioms DyadicRank.Eight.fold_02143657
#print axioms DyadicRank.Eight.fold_02153647
#print axioms DyadicRank.Eight.fold_02153746
#print axioms DyadicRank.Eight.fold_03152647
#print axioms DyadicRank.Eight.fold_03162547
#print axioms DyadicRank.Eight.fold_04152637
#print axioms DyadicRank.Eight.fold_0204061315
#print axioms DyadicRank.Eight.fold_0204061357
#print axioms DyadicRank.Eight.fold_0204061537
#print axioms DyadicRank.Eight.fold_0204131657
#print axioms DyadicRank.Eight.fold_0204151736
#print axioms DyadicRank.Eight.fold_0205131647
#print axioms DyadicRank.Eight.fold_0205141637
#print axioms DyadicRank.Eight.fold_020406131517
#print axioms DyadicRank.Eight.corrected

#check DyadicRank.Binary.capped_spec
#check DyadicRank.Binary.prune_le
#print axioms DyadicRank.Binary.early_spec
#print axioms DyadicRank.Binary.capped_spec
#print axioms DyadicRank.Binary.retained
#print axioms DyadicRank.Binary.prune_step
#print axioms DyadicRank.Binary.prune_le

/- Two repeated hits and an excluded key. Both rows share the same array. -/
set_option maxRecDepth 4096 in
example :
    let u := Arena.writePanel (fun _ => [2,2,0]) [0,1] [2] (Arena.Heap.start 3)
    let t := Arena.query u.1 u.2 0 1
    (t.value,t.reads,t.columns) = (1,9,3) := by decide

example : Wide.multiply 6 7 3 5 = (35,36) := by decide

/- Both ends of the signed interval, in opposite prime orders. -/
set_option maxRecDepth 4096 in
example : (Radix.recover 2 4 2 (fun q => if q = 2 then 0 else 1) [2,3]).1 = -2 := by decide
set_option maxRecDepth 4096 in
example : (Radix.recover 2 4 2 (fun q => if q = 2 then 0 else 2) [3,2]).1 = 2 := by decide

#check DyadicRank.Arena.query_eq
#check DyadicRank.Arena.assemble_eq
#check DyadicRank.Arena.compiled
#check DyadicRank.Arena.directed_spec
#check DyadicRank.Arena.from_lists
#print axioms DyadicRank.Arena.Heap.push_ext
#print axioms DyadicRank.Arena.Heap.put_effect
#print axioms DyadicRank.Arena.Heap.seek_put
#print axioms DyadicRank.Arena.addr_set
#print axioms DyadicRank.Arena.get_set
#print axioms DyadicRank.Arena.row_spec
#print axioms DyadicRank.Arena.panel_written
#print axioms DyadicRank.Arena.directory_fee
#print axioms DyadicRank.Arena.tree_written
#print axioms DyadicRank.Arena.unpack_eq
#print axioms DyadicRank.Arena.query_eq
#print axioms DyadicRank.Arena.ready
#print axioms DyadicRank.Arena.assemble_eq
#print axioms DyadicRank.Arena.exclusions_eq
#print axioms DyadicRank.Arena.evaluate_eq
#print axioms DyadicRank.Arena.signed
#print axioms DyadicRank.Arena.copies_spec
#print axioms DyadicRank.Arena.decode_encode
#print axioms DyadicRank.Arena.array_restore
#print axioms DyadicRank.Arena.roundtrip
#print axioms DyadicRank.Arena.compiled
#print axioms DyadicRank.Arena.execute_word
#print axioms DyadicRank.Arena.execute_reads
#print axioms DyadicRank.Arena.directed_spec
#print axioms DyadicRank.Arena.visit_spec
#print axioms DyadicRank.Arena.measured_le
#print axioms DyadicRank.Arena.from_lists

#print axioms DyadicRank.Wide.multiply_spec
#print axioms DyadicRank.Wide.finish_spec

#check DyadicRank.Radix.recover_spec
#print axioms DyadicRank.Radix.reduceNat_spec
#print axioms DyadicRank.Radix.digit_spec
#print axioms DyadicRank.Radix.corrected
#print axioms DyadicRank.Radix.step_spec
#print axioms DyadicRank.Radix.accumulate_spec
#print axioms DyadicRank.Radix.recover_spec
#print axioms DyadicRank.Radix.product_fits
#print axioms DyadicRank.Radix.stream_eq
#print axioms DyadicRank.Radix.output_eq

#print axioms DyadicRank.Sieve.price_list_le

#check DyadicRank.WordSieve.run_spec
#check DyadicRank.WordSieve.radius
#check DyadicRank.WordSieve.solve_eq
#check DyadicRank.WordSieve.from_lists
#check DyadicRank.WordSieve.divideCopies_spec
#check DyadicRank.WordSieve.leaves_le
#print axioms DyadicRank.WordSieve.subtract_spec
#print axioms DyadicRank.WordSieve.collect_spec
#print axioms DyadicRank.WordSieve.combine_spec
#print axioms DyadicRank.WordSieve.run_spec
#print axioms DyadicRank.WordSieve.price_bound
#print axioms DyadicRank.WordSieve.target_eq
#print axioms DyadicRank.WordSieve.radius
#print axioms DyadicRank.WordSieve.input_spec
#print axioms DyadicRank.WordSieve.leaf_spec
#print axioms DyadicRank.WordSieve.evaluate_spec
#print axioms DyadicRank.WordSieve.rounds_le
#print axioms DyadicRank.WordSieve.length_le
#print axioms DyadicRank.WordSieve.bits_le
#print axioms DyadicRank.WordSieve.trial_spec
#print axioms DyadicRank.WordSieve.answer_eq
#print axioms DyadicRank.WordSieve.charged_eq
#print axioms DyadicRank.WordSieve.fits
#print axioms DyadicRank.WordSieve.solve_eq
#print axioms DyadicRank.WordSieve.solve_spec
#print axioms DyadicRank.WordSieve.from_lists
#print axioms DyadicRank.WordSieve.divideCopies_spec
#print axioms DyadicRank.WordSieve.leaves_le

/- Mark six twice. At N = 8 there are five writes, eight initial
doubles, five increments and thirteen comparisons of five bits each. -/
set_option maxRecDepth 4096 in
example : PrimeTable.enumerate 8 = ([2,3,5,7],130) := by decide
example : (PrimeTable.layers 8 8).writes = 5 := by decide
example : PrimeTable.enumerate 0 = ([],0) := by decide
example : PrimeTable.enumerate 1 = ([],6) := by decide
example : PrimeTable.screen 3 4 10 [2,3,5,7] = ([3,7],64) := by decide
/- The remainder tree on the same table gives the residues of 10, and the
survivors agree with the direct screen. -/
example : (Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).residues 10 =
    [0,1,0,3] := by decide
example : PrimeTable.survivors [2,3,5,7] [0,1,0,3] = [3,7] := by decide
/- Its preorder arrays of products and residues, and the 35 logged
accesses of the build, the root reduction and the descent. -/
example : (Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).prods =
    [210,6,2,3,35,5,7] := by decide
example : (Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).resids 10 =
    [10,4,0,1,10,0,3] := by decide
example : ((Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).accessLog
    10).length = 35 ∧
    ((Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).accessLog
      10).sum = 105 := by decide
example : Cache.readInt (Cache.bias 4 (-15)) = -15 := by decide
example : Cache.readInt (Cache.bias 4 15) = 15 := by decide

#check DyadicRank.PrimeTable.scan_sorted
#check DyadicRank.PrimeTable.writes_le
#check DyadicRank.PrimeTable.enumerate_eq
#check DyadicRank.PrimeTable.bank_eq
#check DyadicRank.PrimeTable.find_spec
#print axioms DyadicRank.PrimeTable.strike_size
#print axioms DyadicRank.PrimeTable.strike_mem
#print axioms DyadicRank.PrimeTable.strike_cost
#print axioms DyadicRank.PrimeTable.cross_mem
#print axioms DyadicRank.PrimeTable.layers_size
#print axioms DyadicRank.PrimeTable.layers_mem
#print axioms DyadicRank.PrimeTable.accept_iff
#print axioms DyadicRank.PrimeTable.scan_eq
#print axioms DyadicRank.PrimeTable.scan_sorted
#print axioms DyadicRank.PrimeTable.block
#print axioms DyadicRank.PrimeTable.dyadic
#print axioms DyadicRank.PrimeTable.layers_cost
#print axioms DyadicRank.PrimeTable.writes_le
#print axioms DyadicRank.PrimeTable.transfers_le
#print axioms DyadicRank.PrimeTable.scan_prefix
#print axioms DyadicRank.PrimeTable.filtered
#print axioms DyadicRank.PrimeTable.first
#print axioms DyadicRank.PrimeTable.take_eq
#print axioms DyadicRank.PrimeTable.request_le
#print axioms DyadicRank.PrimeTable.supply_eq
#print axioms DyadicRank.PrimeTable.advance_spec
#print axioms DyadicRank.PrimeTable.runRow_spec
#print axioms DyadicRank.PrimeTable.runTable_spec
#print axioms DyadicRank.PrimeTable.columns_le
#print axioms DyadicRank.PrimeTable.enumerate_eq
#print axioms DyadicRank.PrimeTable.bank_eq
#print axioms DyadicRank.PrimeTable.screen_eq
#print axioms DyadicRank.PrimeTable.find_spec

#check DyadicRank.Batch.remainders_spec
#check DyadicRank.PrimeTable.batch_spec
#check DyadicRank.PrimeTable.batch_quasi
#check DyadicRank.Cache.exclusion_le
#print axioms DyadicRank.Batch.lt_two_pow
#print axioms DyadicRank.Batch.bits_mono
#print axioms DyadicRank.Batch.bits_le
#print axioms DyadicRank.Batch.bits_mul
#print axioms DyadicRank.Batch.quasi
#print axioms DyadicRank.Batch.ModTree.bits_prod
#print axioms DyadicRank.Batch.ModTree.prod_pos
#print axioms DyadicRank.Batch.ModTree.down_mod
#print axioms DyadicRank.Batch.ModTree.residues_eq
#print axioms DyadicRank.Batch.ModTree.mulCost_le
#print axioms DyadicRank.Batch.ModTree.modCost_le
#print axioms DyadicRank.Batch.ModTree.cost_le
#print axioms DyadicRank.Batch.balanced_toList
#print axioms DyadicRank.Batch.balanced_height
#print axioms DyadicRank.Batch.balanced_weight
#print axioms DyadicRank.Batch.balanced_weight_le
#print axioms DyadicRank.Batch.remainders_spec
#print axioms DyadicRank.PrimeTable.survivors_eq
#print axioms DyadicRank.PrimeTable.scan_pos
#print axioms DyadicRank.PrimeTable.scan_length
#print axioms DyadicRank.PrimeTable.scan_bits
#print axioms DyadicRank.PrimeTable.batch_spec
#print axioms DyadicRank.PrimeTable.batch_eq_find
#print axioms DyadicRank.PrimeTable.batch_quasi
#print axioms DyadicRank.PrimeTable.direct
#print axioms DyadicRank.PrimeTable.tree
#print axioms DyadicRank.Cache.bits_product
#print axioms DyadicRank.Cache.exclusionCost_le
#print axioms DyadicRank.Cache.divisor_bits
#print axioms DyadicRank.Cache.exclusionWeight_le
#print axioms DyadicRank.Cache.exclusion_le

#check DyadicRank.Batch.laidCost_le
#check DyadicRank.Batch.laid_words
#check DyadicRank.PrimeTable.laid_spec
#check DyadicRank.PrimeTable.laid_quasi
#check DyadicRank.Cache.exclusion_laid
#print axioms DyadicRank.Batch.wordsFor_le
#print axioms DyadicRank.Batch.wordsFor_sum
#print axioms DyadicRank.Batch.bits_mod
#print axioms DyadicRank.Batch.ModTree.length_prods
#print axioms DyadicRank.Batch.ModTree.length_resids
#print axioms DyadicRank.Batch.ModTree.prods_bits
#print axioms DyadicRank.Batch.ModTree.resids_bits
#print axioms DyadicRank.Batch.ModTree.buildLog_sum
#print axioms DyadicRank.Batch.ModTree.buildLog_length
#print axioms DyadicRank.Batch.ModTree.descentLog_sum
#print axioms DyadicRank.Batch.ModTree.descentLog_length
#print axioms DyadicRank.Batch.ModTree.accessLog_sum
#print axioms DyadicRank.Batch.ModTree.accessLog_length
#print axioms DyadicRank.Batch.balanced_nodes
#print axioms DyadicRank.Batch.laidCost_le
#print axioms DyadicRank.Batch.laid_words
#print axioms DyadicRank.PrimeTable.laid_spec
#print axioms DyadicRank.PrimeTable.laid_quasi
#print axioms DyadicRank.PrimeTable.laidTree
#print axioms DyadicRank.Cache.exclusionLog_sum
#print axioms DyadicRank.Cache.exclusionLog_length
#print axioms DyadicRank.Cache.exclusionLaid_le
#print axioms DyadicRank.Cache.exclusion_laid

/- Modulo `2^16+1` the word `2^16` is `-1`, so its products are negations
at 36 adder cells. Integers below `2^3` are multiplied by the schoolbook
routine at level three. -/
example : Fermat.mulMod 4 (2^16) 12345 = (53192, 36) := by decide
example : Fermat.mulMod 4 777 (2^16) = (64760, 36) := by decide
example : Fermat.natMul 3 5 7 = (35, 360) := by decide +kernel

#check DyadicRank.Transform.fft_spec
#check DyadicRank.Transform.nconv_eq
#check DyadicRank.Fermat.step_value
#check DyadicRank.Fermat.mulMod_spec
#check DyadicRank.Fermat.natMul_spec
#check DyadicRank.Batch.products_run
#check DyadicRank.Cache.exclusion_fermat
#print axioms DyadicRank.Transform.dft_split
#print axioms DyadicRank.Transform.fft_spec
#print axioms DyadicRank.Transform.fft_cost
#print axioms DyadicRank.Transform.sum_pow_eq_zero
#print axioms DyadicRank.Transform.dft_mul
#print axioms DyadicRank.Transform.cconv_twist
#print axioms DyadicRank.Transform.nconv_eq
#print axioms DyadicRank.Transform.dft_congr
#print axioms DyadicRank.Transform.nconv_mul
#print axioms DyadicRank.Transform.nconv_cast
#print axioms DyadicRank.Transform.lowSum_add_highSum
#print axioms DyadicRank.Fermat.minus_spec
#print axioms DyadicRank.Fermat.fermat_le
#print axioms DyadicRank.Fermat.two_pow_eq
#print axioms DyadicRank.Fermat.two_pow_mod
#print axioms DyadicRank.Fermat.fold_spec
#print axioms DyadicRank.Fermat.shiftLow_spec
#print axioms DyadicRank.Fermat.shift_spec
#print axioms DyadicRank.Fermat.butterfly_spec
#print axioms DyadicRank.Fermat.half_add_inner
#print axioms DyadicRank.Fermat.pieces_len
#print axioms DyadicRank.Fermat.wid_eq
#print axioms DyadicRank.Fermat.tw_pieces
#print axioms DyadicRank.Fermat.pieces_wid
#print axioms DyadicRank.Fermat.entry_room
#print axioms DyadicRank.Fermat.wid_le
#print axioms DyadicRank.Fermat.place_lt
#print axioms DyadicRank.Fermat.digits_sum
#print axioms DyadicRank.Fermat.gather_spec
#print axioms DyadicRank.Fermat.decode
#print axioms DyadicRank.Fermat.fermat_fft
#print axioms DyadicRank.Fermat.root_neg
#print axioms DyadicRank.Fermat.fwd_spec
#print axioms DyadicRank.Fermat.pointwise_spec
#print axioms DyadicRank.Fermat.bwd_spec
#print axioms DyadicRank.Fermat.split_spec
#print axioms DyadicRank.Fermat.combine_spec
#print axioms DyadicRank.Fermat.step_cost
#print axioms DyadicRank.Fermat.recombine
#print axioms DyadicRank.Fermat.conv_value
#print axioms DyadicRank.Fermat.step_value
#print axioms DyadicRank.Fermat.base_spec
#print axioms DyadicRank.Fermat.neg_one_of_val
#print axioms DyadicRank.Fermat.mulAt_spec
#print axioms DyadicRank.Fermat.over_le
#print axioms DyadicRank.Fermat.cellsAt_four
#print axioms DyadicRank.Fermat.cellsAt_le
#print axioms DyadicRank.Fermat.mulMod_spec
#print axioms DyadicRank.Fermat.rate_spec
#print axioms DyadicRank.Fermat.two_pow_clog_lt
#print axioms DyadicRank.Fermat.natMul_spec
#print axioms DyadicRank.Fermat.multiplier
#print axioms DyadicRank.Batch.Multiplier.mul_spec
#print axioms DyadicRank.Batch.ModTree.prod_eq
#print axioms DyadicRank.Batch.ModTree.prodRun_spec
#print axioms DyadicRank.Batch.products_run
#print axioms DyadicRank.Batch.products_fermat
#print axioms DyadicRank.Cache.exclusionRun_spec
#print axioms DyadicRank.Cache.exclusionRun_laid
#print axioms DyadicRank.Cache.exclusion_fermat

/- Newton division with an exact multiplication charged one cell per
operand bit. The reciprocal of 200 at eight bits is `⌊4^8/200⌋ = 327`.
The quotient of 1000 by 7 is exact after the shift, and the quotient of
1002 by 3 needs the final correction. The remainder tree on the table
2, 3, 5, 7 gives the residues of 10 by these divisions. -/
example : (Newton.recip (M := id) ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
    8 200).1 = 327 := by decide
example : Newton.divmod (M := id) ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
    1000 7 = (142, 6, 363) := by decide
example : Newton.divmod (M := id) ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
    1002 3 = (334, 0, 363) := by decide
example : ((Batch.ModTree.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 5) (.leaf 7))).run
    (M := id) ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
    (Newton.divider ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
      ⟨fun _ _ h => h, fun _ _ => le_rfl⟩) 10).1 = [0,1,0,3] := by decide

#check DyadicRank.Newton.recip_spec
#check DyadicRank.Newton.divmod_spec
#check DyadicRank.Newton.rate_spec
#check DyadicRank.Batch.ModTree.run_spec
#check DyadicRank.Batch.remainders_fermat
#check DyadicRank.PrimeTable.laidRun_le
#check DyadicRank.PrimeTable.laid_rate
#check DyadicRank.PrimeTable.fermat_spec
#print axioms DyadicRank.Newton.core
#print axioms DyadicRank.Newton.top
#print axioms DyadicRank.Newton.step
#print axioms DyadicRank.Newton.fix_spec
#print axioms DyadicRank.Newton.newton_spec
#print axioms DyadicRank.Newton.recipAt_spec
#print axioms DyadicRank.Newton.recip_spec
#print axioms DyadicRank.Newton.bits_lo
#print axioms DyadicRank.Newton.approx
#print axioms DyadicRank.Newton.divmod_spec
#print axioms DyadicRank.Newton.rate_spec
#print axioms DyadicRank.Newton.le_rate
#print axioms DyadicRank.Newton.divider
#print axioms DyadicRank.Batch.ModTree.modRun_spec
#print axioms DyadicRank.Batch.ModTree.mulCost_mono
#print axioms DyadicRank.Batch.ModTree.run_spec
#print axioms DyadicRank.Batch.remaindersRun_spec
#print axioms DyadicRank.PrimeTable.table_pos
#print axioms DyadicRank.PrimeTable.batchRun_le
#print axioms DyadicRank.PrimeTable.laidRun_le
#print axioms DyadicRank.PrimeTable.batchTree
#print axioms DyadicRank.PrimeTable.laidTreeRun
#print axioms DyadicRank.PrimeTable.laid_rate
#print axioms DyadicRank.Fermat.divider
#print axioms DyadicRank.Fermat.quasi_le
#print axioms DyadicRank.Batch.remainders_fermat
#print axioms DyadicRank.PrimeTable.fermatTree
#print axioms DyadicRank.PrimeTable.fermat_spec

/- The frames of the two recursions. The layout of the schoolbook routine at
level three is 63, that of level four is 7746 for any budget, and its frame
at level two is 18 bits. The framed product of 5 and 7 at three bits adds the
63 of its base frame to the 360 cells. The frames of a division of total
length thirteen add 11160 to its 363 cells, and those of length ten come to
9768. -/
example : Fermat.layoutAt 5 3 = 63 := by decide
example : Fermat.spaceAt 2 2 = 18 := by decide
example : Newton.divLayout 10 = 9768 := by decide
set_option maxRecDepth 8000 in
example : Fermat.layoutAt 5 4 = 7746 := by decide
set_option maxRecDepth 8000 in
example : Fermat.framedMul 3 5 7 = (35, 423) := by decide +kernel
set_option maxRecDepth 8000 in
example : (Newton.framed (M := id) ⟨fun N x y => (x * y, N), fun _ _ _ _ _ => ⟨rfl, le_rfl⟩⟩
    ⟨fun _ _ h => h, fun _ _ => le_rfl⟩).run 1000 7 = (6, 11523) := by decide

#check DyadicRank.Fermat.level_le
#check DyadicRank.Fermat.layoutMod_le
#check DyadicRank.Fermat.framedMul_spec
#check DyadicRank.Fermat.framedRate_spec
#check DyadicRank.Fermat.natMul_space
#check DyadicRank.Newton.layoutAt_le
#check DyadicRank.Newton.divLayout_le
#check DyadicRank.Newton.framedRate_spec
#check DyadicRank.Newton.framed
#check DyadicRank.Fermat.framed_quasi_le
#check DyadicRank.Batch.remainders_framed
#check DyadicRank.PrimeTable.framed_spec
#check DyadicRank.Batch.products_framed
#check DyadicRank.Cache.exclusion_framed
#print axioms DyadicRank.Fermat.cellsMod_le
#print axioms DyadicRank.Fermat.levelSpace_le
#print axioms DyadicRank.Fermat.spaceAt_lt
#print axioms DyadicRank.Fermat.levelLog_sum
#print axioms DyadicRank.Fermat.levelLog_length
#print axioms DyadicRank.Fermat.poly_le
#print axioms DyadicRank.Fermat.addr_le
#print axioms DyadicRank.Fermat.level_le
#print axioms DyadicRank.Fermat.layoutAt_three
#print axioms DyadicRank.Fermat.layoutAt_four
#print axioms DyadicRank.Fermat.layoutAt_le
#print axioms DyadicRank.Fermat.layoutMod_le
#print axioms DyadicRank.Fermat.framedMul_spec
#print axioms DyadicRank.Fermat.framedRate_spec
#print axioms DyadicRank.Fermat.rate_le_framed
#print axioms DyadicRank.Fermat.framed
#print axioms DyadicRank.Fermat.natMul_space
#print axioms DyadicRank.Newton.bits_le_self
#print axioms DyadicRank.Newton.frameAt_le
#print axioms DyadicRank.Newton.frameAt_lt
#print axioms DyadicRank.Newton.charge_level
#print axioms DyadicRank.Newton.layoutAt_le
#print axioms DyadicRank.Newton.divSpace_lt
#print axioms DyadicRank.Newton.divLayout_le
#print axioms DyadicRank.Newton.framedRate_spec
#print axioms DyadicRank.Newton.le_framedRate
#print axioms DyadicRank.Newton.framed
#print axioms DyadicRank.Fermat.framedDivider
#print axioms DyadicRank.Fermat.framed_rate_eq
#print axioms DyadicRank.Fermat.framed_quasi_le
#print axioms DyadicRank.Batch.remainders_framed
#print axioms DyadicRank.PrimeTable.framedTree
#print axioms DyadicRank.PrimeTable.framed_spec
#print axioms DyadicRank.Batch.products_framed
#print axioms DyadicRank.Cache.exclusion_framed

/- The tallied leaf contraction. A cross block of one strip of two features on
two shores of two vertices each is evaluated as the products of its two
weighted columns: 15 ring operations for the value 28. Two strips of one
feature take 23 operations in the small regime at width five, each entry
being reconstructed at each of the four pairs, and 11 in the paired regime at
width three. Both give 24. Two strips of two features take 39 operations in
the paired regime and give 168. An empty group takes three operations, the
two column sums and their product. A leaf on two vertices with no paths takes
11 operations and gives 4. -/
private def unitWeights : Fin 2 → ℤ := fun _ => 1
private def strip12 : Hier.Strip (Fin 2) ℤ := [(fun _ => 1, fun _ => 1), (fun _ => 2, fun _ => 3)]
private def strip1 : Hier.Strip (Fin 2) ℤ := [(fun _ => 1, fun _ => 1)]
private def strip23 : Hier.Strip (Fin 2) ℤ := [(fun _ => 2, fun _ => 3)]
private def strip121 : Hier.Strip (Fin 2) ℤ := [(fun _ => 1, fun _ => 1), (fun _ => 2, fun _ => 1)]
private def strip1234 : Hier.Strip (Fin 2) ℤ := [(fun _ => 1, fun _ => 2), (fun _ => 3, fun _ => 4)]
private def noKernel : Unit → Fin 2 → Fin 2 → ℤ := fun _ _ _ => 0

example : (Hier.blockT 2 unitWeights unitWeights [strip12] Finset.univ Finset.univ).val = 28 ∧
    ((Hier.blockT 2 unitWeights unitWeights [strip12] Finset.univ Finset.univ : Hier.Tallied ℤ).ops = 15) := by decide
example : (Hier.blockT 5 unitWeights unitWeights [strip1, strip23] Finset.univ Finset.univ).val = 24 ∧
    ((Hier.blockT 5 unitWeights unitWeights [strip1, strip23] Finset.univ Finset.univ : Hier.Tallied ℤ).ops = 23) := by decide
example : (Hier.blockT 3 unitWeights unitWeights [strip1, strip23] Finset.univ Finset.univ).val = 24 ∧
    ((Hier.blockT 3 unitWeights unitWeights [strip1, strip23] Finset.univ Finset.univ : Hier.Tallied ℤ).ops = 11) := by decide
example : (Hier.blockT 3 unitWeights unitWeights [strip121, strip1234] Finset.univ Finset.univ).val = 168 ∧
    ((Hier.blockT 3 unitWeights unitWeights [strip121, strip1234] Finset.univ Finset.univ : Hier.Tallied ℤ).ops = 39) := by decide
example : (Hier.blockT 3 unitWeights unitWeights [] Finset.univ Finset.univ).val = 4 ∧
    ((Hier.blockT 3 unitWeights unitWeights [] Finset.univ Finset.univ : Hier.Tallied ℤ).ops = 3) := by decide
example : (Hier.countT 2 true [] unitWeights unitWeights 0 [0, 1] noKernel).val = 4 ∧
    ((Hier.countT 2 true [] unitWeights unitWeights 0 [0, 1] noKernel : Hier.Tallied ℤ).ops = 11) := by decide

#check DyadicRank.Hier.sumT_sumT_ops
#check DyadicRank.Hier.sumT_mul_pure_ops
#check DyadicRank.Hier.entryT_val
#check DyadicRank.Hier.entryT_ops
#check DyadicRank.Hier.pointT_ops
#check DyadicRank.Hier.leafT_val
#check DyadicRank.Hier.leafT_ops_le
#check DyadicRank.Hier.factorT_val
#check DyadicRank.Hier.factorT_ops_le
#check DyadicRank.Hier.directT_val
#check DyadicRank.Hier.directT_ops_le
#check DyadicRank.Hier.weightedT_ops
#check DyadicRank.Hier.pairT_val
#check DyadicRank.Hier.pairT_ops_le
#check DyadicRank.Hier.blockT_val
#check DyadicRank.Hier.blockT_ops_le
#check DyadicRank.Hier.countT_val
#check DyadicRank.Hier.countT_ops_le
#check DyadicRank.Hier.countT_ops_rate
#check DyadicRank.Hier.opColumns
#check DyadicRank.Hier.plus_le_columns
#check DyadicRank.Hier.times_le_columns
#check DyadicRank.Hier.countT_columns_le
#check DyadicRank.Hier.storedT_val
#check DyadicRank.Hier.storedT_ops_le
#check DyadicRank.Hier.storedT_ops_rate
#print axioms DyadicRank.Hier.sumT_sumT_ops
#print axioms DyadicRank.Hier.sumT_mul_pure_ops
#print axioms DyadicRank.Hier.prodT_pure_ops
#print axioms DyadicRank.Hier.factor_sum
#print axioms DyadicRank.Hier.entryT_val
#print axioms DyadicRank.Hier.entryT_ops
#print axioms DyadicRank.Hier.pointT_val
#print axioms DyadicRank.Hier.pointT_ops
#print axioms DyadicRank.Hier.pointT_ops_le
#print axioms DyadicRank.Hier.leafT_val
#print axioms DyadicRank.Hier.leafT_ops_le
#print axioms DyadicRank.Hier.factorT_val
#print axioms DyadicRank.Hier.factorT_ops_le
#print axioms DyadicRank.Hier.directT_val
#print axioms DyadicRank.Hier.directT_ops_le
#print axioms DyadicRank.Hier.featureT_val
#print axioms DyadicRank.Hier.featureT_ops
#print axioms DyadicRank.Hier.weightedT_val
#print axioms DyadicRank.Hier.weightedT_ops
#print axioms DyadicRank.Hier.momentT_val
#print axioms DyadicRank.Hier.momentT2_val
#print axioms DyadicRank.Hier.pairingT_val
#print axioms DyadicRank.Hier.pairT_val
#print axioms DyadicRank.Hier.pairT_ops_le
#print axioms DyadicRank.Hier.blockT_val
#print axioms DyadicRank.Hier.blockT_ops_le
#print axioms DyadicRank.Hier.countT_val
#print axioms DyadicRank.Hier.countT_ops_le
#print axioms DyadicRank.Hier.countT_rate
#print axioms DyadicRank.Hier.countT_ops_rate
#print axioms DyadicRank.Hier.opColumns
#print axioms DyadicRank.Hier.plus_le_columns
#print axioms DyadicRank.Hier.times_le_columns
#print axioms DyadicRank.Hier.countT_columns_le
#print axioms DyadicRank.Hier.storedT_val
#print axioms DyadicRank.Hier.storedT_ops_le
#print axioms DyadicRank.Hier.storedT_ops_rate

#check DyadicRank.Radix.generate_eq
#print axioms DyadicRank.Radix.consume_eq
#print axioms DyadicRank.Radix.certified
#print axioms DyadicRank.Radix.generate_eq
#print axioms DyadicRank.Radix.generate_fst

#check DyadicRank.Cache.matrix_eq
#check DyadicRank.Cache.vote_eq
#check DyadicRank.Cache.choose_eq
#check DyadicRank.Cache.run_slots
#check DyadicRank.Cache.grab_ids
#check DyadicRank.Cache.project_eq
#check DyadicRank.Cache.load_eq
#check DyadicRank.Cache.prepare_bill
#check DyadicRank.Cache.openTree_eq
#check DyadicRank.Cache.retained
#check DyadicRank.Cache.charge_le
#check DyadicRank.Cache.parallel
#check DyadicRank.Cache.from_lists
#check DyadicRank.Cache.divideCopies_spec
#print axioms DyadicRank.Cache.fetch_size
#print axioms DyadicRank.Cache.matrix_eq
#print axioms DyadicRank.Cache.total_eq
#print axioms DyadicRank.Cache.vote_eq
#print axioms DyadicRank.Cache.vote_size
#print axioms DyadicRank.Cache.box_ge
#print axioms DyadicRank.Cache.process_eq
#print axioms DyadicRank.Cache.slots_le
#print axioms DyadicRank.Cache.choose_eq
#print axioms DyadicRank.Cache.choose_slots
#print axioms DyadicRank.Cache.run_eq
#print axioms DyadicRank.Cache.run_slots
#print axioms DyadicRank.Cache.payload
#print axioms DyadicRank.Cache.field_valid
#print axioms DyadicRank.Cache.grab_eq
#print axioms DyadicRank.Cache.grab_ids
#print axioms DyadicRank.Cache.grab_matrix
#print axioms DyadicRank.Cache.bias_ok
#print axioms DyadicRank.Cache.save_size
#print axioms DyadicRank.Cache.read_save
#print axioms DyadicRank.Cache.span_mono
#print axioms DyadicRank.Cache.det_lt
#print axioms DyadicRank.Cache.num_lt
#print axioms DyadicRank.Cache.project_eq
#print axioms DyadicRank.Cache.indicator_eq
#print axioms DyadicRank.Cache.board_eq
#print axioms DyadicRank.Cache.divisor_eq
#print axioms DyadicRank.Cache.load_eq
#print axioms DyadicRank.Cache.prepare_bill
#print axioms DyadicRank.Cache.prepare_slots
#print axioms DyadicRank.Cache.product_eq
#print axioms DyadicRank.Cache.openTree_eq
#print axioms DyadicRank.Cache.dimension
#print axioms DyadicRank.Cache.boardBits_le
#print axioms DyadicRank.Cache.storage_le
#print axioms DyadicRank.Cache.retained
#print axioms DyadicRank.Cache.bank_le
#print axioms DyadicRank.Cache.charge_le
#print axioms DyadicRank.Cache.divisor_spec
#print axioms DyadicRank.Cache.fieldStore_eq
#print axioms DyadicRank.Cache.oracle_eq
#print axioms DyadicRank.Cache.solve_eq
#print axioms DyadicRank.Cache.pathOracle_eq
#print axioms DyadicRank.Cache.paths_eq
#print axioms DyadicRank.Cache.parallel
#print axioms DyadicRank.Cache.from_lists
#print axioms DyadicRank.Cache.divideCopies_spec

/- The word plan of the sparse factors. The overlap of the row {false, true}
with the row {true} is one. A dot product of 1 and 2 modulo 5 on two explicit
positions accumulates 4 in 112 columns, two products and two sums of 56. -/
example : DyadicRank.Sparse.cross (fun i : Bool => if i then {true} else {false, true})
    Finset.univ false ⟨true, by decide⟩ = 1 := by decide
example : DyadicRank.Bits.dotAdd 3 5 0 (fun _ : Bool => 1) (fun _ => 2) [false, true] = (4, 112) := by
  decide
#check DyadicRank.Bits.cross_bound
#check DyadicRank.Bits.cross_lt
#check DyadicRank.Bits.prime_fits_of
#check DyadicRank.Bits.feed_val
#check DyadicRank.Bits.feed_cost
#check DyadicRank.Bits.feed_numerator
#check DyadicRank.Bits.reduce_numerator
#check DyadicRank.Bits.feed_le
#check DyadicRank.Bits.projectWords
#check DyadicRank.Bits.projectWords_le
#check DyadicRank.Bits.projectWords_feeds_le
#check DyadicRank.Bits.projectWords_adjugates_le
#check DyadicRank.Bits.projectWords_residue
#check DyadicRank.Bits.wordTable_eq
#check DyadicRank.Bits.wordTable_table
#check DyadicRank.Bits.merge_elim
#check DyadicRank.Bits.tree_elim_price
#check DyadicRank.Sparse.factorWords_spec
#check DyadicRank.Sparse.factorWords_columns
#check DyadicRank.Sparse.factorWords_feeds_le
#check DyadicRank.Sparse.factorWords_adjugates_le
#check DyadicRank.Sparse.cutWordTable_eq
#check DyadicRank.Sparse.cutWords_columns
#check DyadicRank.Sparse.cutWords_le
#check DyadicRank.Sparse.pricesWords_le
#check DyadicRank.Hier.traversalRate_three
#check DyadicRank.Hier.runColumns_le_budget
#check DyadicRank.Hier.residueColumns_le
#check DyadicRank.Hier.residueTally_val
#check DyadicRank.Hier.signed_schedule_words
#print axioms DyadicRank.Bits.cross_nonneg
#print axioms DyadicRank.Bits.cross_bound
#print axioms DyadicRank.Bits.cross_lt
#print axioms DyadicRank.Bits.prime_fits_of
#print axioms DyadicRank.Bits.feed_val
#print axioms DyadicRank.Bits.feed_cost
#print axioms DyadicRank.Bits.feed_numerator
#print axioms DyadicRank.Bits.reduce_numerator
#print axioms DyadicRank.Bits.feed_le
#print axioms DyadicRank.Bits.projectWords
#print axioms DyadicRank.Bits.projectWords_le
#print axioms DyadicRank.Bits.projectWords_feeds_le
#print axioms DyadicRank.Bits.projectWords_adjugates_le
#print axioms DyadicRank.Bits.projectWords_residue
#print axioms DyadicRank.Bits.wordTable_eq
#print axioms DyadicRank.Bits.wordTable_table
#print axioms DyadicRank.Bits.merge_elim
#print axioms DyadicRank.Bits.merge_price
#print axioms DyadicRank.Bits.tree_elim_price
#print axioms DyadicRank.Bits.tree_price
#print axioms DyadicRank.Sparse.charge_nonneg
#print axioms DyadicRank.Sparse.bill_nonneg
#print axioms DyadicRank.Sparse.tests
#print axioms DyadicRank.Sparse.elim
#print axioms DyadicRank.Sparse.elimBill
#print axioms DyadicRank.Sparse.charge_eq
#print axioms DyadicRank.Sparse.bill_eq
#print axioms DyadicRank.Sparse.probes_le
#print axioms DyadicRank.Sparse.elim_le
#print axioms DyadicRank.Sparse.elim_nonneg
#print axioms DyadicRank.Sparse.elimBill_nonneg
#print axioms DyadicRank.Sparse.tree_tests
#print axioms DyadicRank.Sparse.tree_elim
#print axioms DyadicRank.Sparse.plan_tests
#print axioms DyadicRank.Sparse.plan_elim
#print axioms DyadicRank.Sparse.factorPrice_eq
#print axioms DyadicRank.Sparse.factorElim
#print axioms DyadicRank.Sparse.factorElim_nonneg
#print axioms DyadicRank.Sparse.factorElim_le
#print axioms DyadicRank.Sparse.projectionPrice_nonneg
#print axioms DyadicRank.Sparse.factorPrice_nonneg
#print axioms DyadicRank.Sparse.factorWords_spec
#print axioms DyadicRank.Sparse.factorWords_columns
#print axioms DyadicRank.Sparse.factorWords_feeds_le
#print axioms DyadicRank.Sparse.factorWords_adjugates_le
#print axioms DyadicRank.Sparse.cutWordTable_eq
#print axioms DyadicRank.Sparse.cutWords_columns
#print axioms DyadicRank.Sparse.cutWords_le
#print axioms DyadicRank.Sparse.pricesWords_le
#print axioms DyadicRank.Sparse.cutTests
#print axioms DyadicRank.Sparse.cutElim
#print axioms DyadicRank.Sparse.cutPrice_eq
#print axioms DyadicRank.Sparse.cutElim_le
#print axioms DyadicRank.Sparse.prices_eq
#print axioms DyadicRank.Sparse.cutTests_le
#print axioms DyadicRank.Sparse.testsWords_le
#print axioms DyadicRank.Sparse.testsWords_total
#print axioms DyadicRank.Sparse.totalElimPrice
#print axioms DyadicRank.Hier.traversalRate_three
#print axioms DyadicRank.Hier.runColumns_le_budget
#print axioms DyadicRank.Hier.liftPath_length
#print axioms DyadicRank.Hier.residueTally_val
#print axioms DyadicRank.Hier.residueColumns_le
#print axioms DyadicRank.Hier.signed_schedule_words

/- The support probes of the sparse plan. The column price of a count at most
2 is 3, and the sum of two such counts takes 2 columns. The tallied overlap of
the row {false, true} with the row {true} has value 1 in 3 operations, and of
the row {true} with the row {false, true} in 1 operation. The Gram entries of
the batch of both rows take 8 operations for 6 membership tests, the plan of
that batch and the singleton batch takes 9 operations for 7 tests. -/
example : DyadicRank.Sparse.probes (fun i : Bool => if i then {true} else {false, true})
    {true} = 1 := by decide
example : DyadicRank.Sparse.tests (fun i : Bool => if i then {true} else {false, true})
    ⟨∅, [Finset.univ]⟩ = 6 := by decide
example : DyadicRank.Sparse.countColumns 2 = 3 := by decide
example : DyadicRank.Bits.adc 2 1 1 0 = (2, 2) := by decide
example : (DyadicRank.Sparse.overlapT (fun i : Bool => if i then {true} else {false, true})
    false true).val = 1 := by decide
example : (DyadicRank.Sparse.overlapT (fun i : Bool => if i then {true} else {false, true})
    false true).ops = 3 := by decide
example : (DyadicRank.Sparse.overlapT (fun i : Bool => if i then {true} else {false, true})
    true false).ops = 1 := by decide
example : DyadicRank.Sparse.gramOps (fun i : Bool => if i then {true} else {false, true})
    Finset.univ = 8 := by decide
example : DyadicRank.Sparse.tests (fun i : Bool => if i then {true} else {false, true})
    ⟨∅, [Finset.univ, {true}]⟩ = 7 := by decide
example : DyadicRank.Sparse.gramBill (fun i : Bool => if i then {true} else {false, true})
    ⟨∅, [Finset.univ, {true}]⟩ = 9 := by decide
#check DyadicRank.Sparse.countColumns
#check DyadicRank.Sparse.adc_columns
#check DyadicRank.Sparse.overlapT_val
#check DyadicRank.Sparse.overlapT_ops
#check DyadicRank.Sparse.overlapT_ops_le
#check DyadicRank.Sparse.gramT_val
#check DyadicRank.Sparse.gramOps_le
#check DyadicRank.Sparse.gramBill_le
#check DyadicRank.Sparse.plan_tests_card
#check DyadicRank.Sparse.gramBill_plan_le
#check DyadicRank.Sparse.gramBill_columns_le
#check DyadicRank.Sparse.wordWidth_pos
#check DyadicRank.Sparse.gramRate_two
#check DyadicRank.Sparse.cutProbes_le
#check DyadicRank.Sparse.probesWords_le_tests
#check DyadicRank.Sparse.probesWords_columns
#check DyadicRank.Sparse.probeColumns_le
#check DyadicRank.Sparse.probesWords_columns_le
#check DyadicRank.Sparse.probeLine_le
#check DyadicRank.Sparse.readColumns_le
#check DyadicRank.Sparse.lookupColumns
#check DyadicRank.Sparse.testsWords_lookups
#check DyadicRank.Sparse.gramRate_probes
#check DyadicRank.Sparse.probesColumns_le
#check DyadicRank.Sparse.probesColumns_le_plan
#check DyadicRank.Hier.planColumns
#check DyadicRank.Hier.pricesWords_line
#check DyadicRank.Hier.runColumns_le_budget
#check DyadicRank.Hier.residueColumns_le
#check DyadicRank.Hier.residueTally_val
#check DyadicRank.Hier.signed_schedule_words
#print axioms DyadicRank.Sparse.countColumns
#print axioms DyadicRank.Sparse.adc_columns
#print axioms DyadicRank.Sparse.overlapT_val
#print axioms DyadicRank.Sparse.overlapT_ops
#print axioms DyadicRank.Sparse.overlapT_ops_le
#print axioms DyadicRank.Sparse.gramT_val
#print axioms DyadicRank.Sparse.gramOps_le
#print axioms DyadicRank.Sparse.gramBill_le
#print axioms DyadicRank.Sparse.plan_tests_card
#print axioms DyadicRank.Sparse.gramBill_plan_le
#print axioms DyadicRank.Sparse.gramBill_columns_le
#print axioms DyadicRank.Sparse.wordWidth_pos
#print axioms DyadicRank.Sparse.gramRate_two
#print axioms DyadicRank.Sparse.cutProbes_le
#print axioms DyadicRank.Sparse.probesWords_le_tests
#print axioms DyadicRank.Sparse.probesWords_columns
#print axioms DyadicRank.Sparse.probeColumns_le
#print axioms DyadicRank.Sparse.probesWords_columns_le
#print axioms DyadicRank.Sparse.probeLine_le
#print axioms DyadicRank.Sparse.readColumns_le
#print axioms DyadicRank.Sparse.lookupColumns
#print axioms DyadicRank.Sparse.testsWords_lookups
#print axioms DyadicRank.Sparse.gramRate_probes
#print axioms DyadicRank.Sparse.probesColumns_le
#print axioms DyadicRank.Sparse.probesColumns_le_plan
#print axioms DyadicRank.Hier.planColumns
#print axioms DyadicRank.Hier.liftPath_length
#print axioms DyadicRank.Hier.residueTally_val
#print axioms DyadicRank.Hier.pricesWords_line
#print axioms DyadicRank.Hier.residueColumns_le
#print axioms DyadicRank.Hier.signed_schedule_words

/- The plan of the host is charged once. The plan `Hier.planColumnsOf` is the
sum of the Gram entries of the plans at the column price of a count, the trie
lookups of their membership bits and the plans in words; the shared reduction
`Hier.sharedColumns` reduces the stored strips to the words of the chosen
primes once for the whole run, per stored entry by the cheaper of a
remainder tree and the direct reduction on words; one residue
`Hier.residueColumns` is the words of the stored strips formed from the
shared reduction when there are paths, the path construction and the tallied
traversal, `Hier.residueBudget` bounds it, and the signed run
`Hier.runColumns`, the plan once, the shared reduction once and every residue
of the chosen primes, stays within the plan, the shared reduction and the
prime count bound times the residue budget. For at least two primes the run
stays within their number times the abstract budget at the schoolbook
exponent times any rate above the word rate of the plan and the residue cube
rate at the magnitude of the stored entries: the direct reduction is one
cube of the word rate per stored entry and per prime, so the shared
reduction is at most a quarter of the row rate for every prime
(`Hier.sharedColumns_direct_le`); with the remainder tree alone the same
bound needs a third rate, twice the rank bound times `treeCube` over the row
rate (`Hier.sharedColumns_le`, `Hier.runColumns_le_budget_tree`). The prime
count bound at n = 3, W = 5 and two roles is 12, and it is never below two. A
composite modulus costs nothing: on the two-vertex order without lists, the
residue at the modulus 4 is 0; without paths the stored strips are not
converted. Without the sharing every residue reduces the stored strips
directly as it reads them, with the traffic, addresses and control of the
direct reduction (`Hier.residueDirectColumns`), within a direct residue
budget (`Hier.residueDirectColumns_le`), and the run without a shared
reduction (`Hier.runDirectColumns`) is within `T` times the abstract budget
at any rate above the word rate of the plan and three cubes of the word rate
plus twice the address width and two (`Hier.runDirectColumns_le_budget`),
since that conversion is within a quarter of the row rate
(`Hier.directConversionBudget_le`); its residue at the modulus 4 is 0 too.
With the layout of both routes the shared reduction of the stored strips is
charged per stored entry at the cheaper laid cube (`Hier.laidSharedColumns`,
`Hier.laidSharedColumns_cube_le`), within a quarter of the row rate per prime
at any rate above two cubes of the word rate and twice the address width plus
two (`Hier.laidSharedColumns_direct_le`), and the run with that layout
(`Hier.runLaidColumns`, `Hier.runLaidColumns_le`) stays within `T` times the
abstract budget at the larger of that price and the plan's word rate
(`Hier.runLaidColumns_le_budget`, `Hier.signed_schedule_words_budget_laid`). -/
example : DyadicRank.Hier.primeCountBound 3 5 2 = 12 := by decide
example : DyadicRank.Hier.primeCountBound 0 0 0 = 2 := by decide
example : DyadicRank.Hier.residueColumns 4 ⟨[false, true], by decide, by decide⟩
    (fun _ : Bool => []) ([] : List (Hier.Weights Bool)) 1 1 4 (fun _ => 0) (fun _ => 0) = 0 := by decide
example : DyadicRank.Hier.conversionBudget 4 ⟨[false, true], by decide, by decide⟩
    ([] : List (Hier.Weights Bool)) 1 = 0 := by decide
example : DyadicRank.Hier.residueDirectColumns 4 3 ⟨[false, true], by decide, by decide⟩
    (fun _ : Bool => []) ([] : List (Hier.Weights Bool)) 1 1 4 (fun _ => 0) (fun _ => 0) = 0 := by
  decide
example : DyadicRank.Hier.directConversionBudget 4 3 ⟨[false, true], by decide, by decide⟩
    ([] : List (Hier.Weights Bool)) 1 = 0 := by decide
#check DyadicRank.Hier.planColumnsOf
#check DyadicRank.Hier.planColumnsOf_le
#check DyadicRank.Hier.conversionBudget
#check DyadicRank.Hier.residueBudget
#check DyadicRank.Hier.residueBudget_nonneg
#check DyadicRank.Hier.perCube_le_opColumns
#check DyadicRank.Hier.primeCountBound_two
#check DyadicRank.Hier.residueColumns
#check DyadicRank.Hier.residueColumns_le
#check DyadicRank.Hier.residueColumns_sum_le
#check DyadicRank.Hier.sharedColumns
#check DyadicRank.Hier.sharedColumns_cube_le
#check DyadicRank.Hier.sharedColumns_le
#check DyadicRank.Hier.sharedColumns_direct_le
#check DyadicRank.Hier.rowRate_pos
#check DyadicRank.Hier.runColumns
#check DyadicRank.Hier.runColumns_le
#check DyadicRank.Hier.conversionBudget_le
#check DyadicRank.Hier.runColumns_le_budget
#check DyadicRank.Hier.runColumns_le_budget_tree
#check DyadicRank.Hier.primeCountBound_pos
#check DyadicRank.Hier.signed_schedule_words
#check DyadicRank.Hier.signed_schedule_words_budget
#check DyadicRank.Hier.signed_schedule_words_budget_tree
#check DyadicRank.Hier.pathPart
#check DyadicRank.Hier.pathPart_nonneg
#check DyadicRank.Hier.laidColumns
#check DyadicRank.Hier.laidColumns_le
#check DyadicRank.Hier.directConversionBudget
#check DyadicRank.Hier.residueDirectBudget
#check DyadicRank.Hier.residueDirectBudget_nonneg
#check DyadicRank.Hier.residueDirectColumns
#check DyadicRank.Hier.residueDirectColumns_le
#check DyadicRank.Hier.residueDirectColumns_sum_le
#check DyadicRank.Hier.runDirectColumns
#check DyadicRank.Hier.runDirectColumns_le
#check DyadicRank.Hier.directConversionBudget_le
#check DyadicRank.Hier.runDirectColumns_le_budget
#check DyadicRank.Hier.signed_schedule_direct_budget
#check DyadicRank.Hier.laidSharedColumns
#check DyadicRank.Hier.laidSharedColumns_cube_le
#check DyadicRank.Hier.laidSharedColumns_direct_le
#check DyadicRank.Hier.runLaidColumns
#check DyadicRank.Hier.runLaidColumns_le
#check DyadicRank.Hier.runLaidColumns_le_budget
#check DyadicRank.Hier.signed_schedule_words_budget_laid
#print axioms DyadicRank.Hier.planColumnsOf
#print axioms DyadicRank.Hier.planColumnsOf_le
#print axioms DyadicRank.Hier.conversionBudget
#print axioms DyadicRank.Hier.residueBudget
#print axioms DyadicRank.Hier.residueBudget_nonneg
#print axioms DyadicRank.Hier.perCube_le_opColumns
#print axioms DyadicRank.Hier.primeCountBound_two
#print axioms DyadicRank.Hier.residueColumns
#print axioms DyadicRank.Hier.residueColumns_le
#print axioms DyadicRank.Hier.residueColumns_sum_le
#print axioms DyadicRank.Hier.sharedColumns
#print axioms DyadicRank.Hier.sharedColumns_cube_le
#print axioms DyadicRank.Hier.sharedColumns_le
#print axioms DyadicRank.Hier.sharedColumns_direct_le
#print axioms DyadicRank.Hier.rowRate_pos
#print axioms DyadicRank.Hier.runColumns
#print axioms DyadicRank.Hier.runColumns_le
#print axioms DyadicRank.Hier.conversionBudget_le
#print axioms DyadicRank.Hier.runColumns_le_budget
#print axioms DyadicRank.Hier.runColumns_le_budget_tree
#print axioms DyadicRank.Hier.primeCountBound_pos
#print axioms DyadicRank.Hier.signed_schedule_words
#print axioms DyadicRank.Hier.signed_schedule_words_budget
#print axioms DyadicRank.Hier.signed_schedule_words_budget_tree
#print axioms DyadicRank.Hier.pathPart
#print axioms DyadicRank.Hier.pathPart_nonneg
#print axioms DyadicRank.Hier.laidColumns
#print axioms DyadicRank.Hier.laidColumns_le
#print axioms DyadicRank.Hier.directConversionBudget
#print axioms DyadicRank.Hier.residueDirectBudget
#print axioms DyadicRank.Hier.residueDirectBudget_nonneg
#print axioms DyadicRank.Hier.residueDirectColumns
#print axioms DyadicRank.Hier.residueDirectColumns_le
#print axioms DyadicRank.Hier.residueDirectColumns_sum_le
#print axioms DyadicRank.Hier.runDirectColumns
#print axioms DyadicRank.Hier.runDirectColumns_le
#print axioms DyadicRank.Hier.directConversionBudget_le
#print axioms DyadicRank.Hier.runDirectColumns_le_budget
#print axioms DyadicRank.Hier.signed_schedule_direct_budget
#print axioms DyadicRank.Hier.laidSharedColumns
#print axioms DyadicRank.Hier.laidSharedColumns_cube_le
#print axioms DyadicRank.Hier.laidSharedColumns_direct_le
#print axioms DyadicRank.Hier.runLaidColumns
#print axioms DyadicRank.Hier.runLaidColumns_le
#print axioms DyadicRank.Hier.runLaidColumns_le_budget
#print axioms DyadicRank.Hier.signed_schedule_words_budget_laid

/- An implemented determinant on residue words. The sign of the exponent 3 at
the prime 7 is the word 6, and of the exponent 4 the word 1. The zero test of
the words 5 and 0 on 3 bits is false and true in 3 columns each; the pivot
scan on 3 bits of the words [0, 5] finds the second pivot in 6 columns, of
the words [0, 0] finds none in 6 columns, and of the words [5, 0] finds the
first pivot in 3 columns. The negated reciprocal of 3 modulo 5 on words of 3
bits is the word 3 in 336 columns, and the step of the determinant at the
pivot word 3 with the empty minor and a search of 3 columns takes 435
columns, the level `detCost` of dimension 1; the level of dimension 2 is
542, so `detCost` at 1 and 2 is 435 and 977. -/
example : DyadicRank.Bits.signWord 7 3 = 6 := by decide
example : DyadicRank.Bits.signWord 7 4 = 1 := by decide
example : DyadicRank.Bits.zeroTest 3 5 = (false, 3) := by decide
example : DyadicRank.Bits.zeroTest 3 0 = (true, 3) := by decide
example : DyadicRank.Bits.pivotScan 3 [0, 1] (fun i => if i = 0 then 0 else 5) = (some 1, 6) := by
  decide
example : DyadicRank.Bits.pivotScan 3 [0, 1] (fun _ => 0) = (none, 6) := by decide
example : DyadicRank.Bits.pivotScan 3 [0, 1] (fun _ => 5) = (some 0, 3) := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Bits.negRecip 3 5 3 = (3, 7 * 48) := by decide +kernel
set_option maxRecDepth 8000 in
example : DyadicRank.Bits.detStep 3 5 0
    (DyadicRank.Bits.words (Matrix.of fun _ _ : Fin 1 => (3 : ZMod 5))) 0 (3 * 1)
    (DyadicRank.Bits.negRecip 3 5 3) (1, 0) = (3, 435) := by decide +kernel
set_option maxRecDepth 8000 in
example : DyadicRank.Bits.detW 3 5 0 (Matrix.of fun _ _ : Fin 0 => (0 : ℕ)) = (1, 0) := by
  decide +kernel
example : DyadicRank.Bits.detCost 3 1 = 435 := by decide
example : DyadicRank.Bits.detCost 3 2 = 977 := by decide
#check DyadicRank.Bits.words_apply
#check DyadicRank.Bits.signWord_val
#check DyadicRank.Bits.plus_cost
#check DyadicRank.Bits.times_cost
#check DyadicRank.Bits.cell_cost
#check DyadicRank.Bits.zeroTest
#check DyadicRank.Bits.zeroTest_spec
#check DyadicRank.Bits.pivotScan
#check DyadicRank.Bits.pivotScan_value
#check DyadicRank.Bits.pivotScan_cost_le
#check DyadicRank.Bits.pivotScan_mem
#check DyadicRank.Bits.negRecip_spec
#check DyadicRank.Bits.clearedWords_cost
#check DyadicRank.Bits.clearedWords_spec
#check DyadicRank.Bits.cleared_det
#check DyadicRank.Bits.det_eq_cleared
#check DyadicRank.Bits.detW_spec
#check DyadicRank.Bits.detCost_succ
#check DyadicRank.Bits.productCost_le_perCube
#check DyadicRank.Bits.detCost_le
#print axioms DyadicRank.Bits.words_apply
#print axioms DyadicRank.Bits.signWord_val
#print axioms DyadicRank.Bits.plus_cost
#print axioms DyadicRank.Bits.times_cost
#print axioms DyadicRank.Bits.cell_cost
#print axioms DyadicRank.Bits.zeroTest
#print axioms DyadicRank.Bits.zeroTest_spec
#print axioms DyadicRank.Bits.pivotScan
#print axioms DyadicRank.Bits.pivotScan_value
#print axioms DyadicRank.Bits.pivotScan_cost_le
#print axioms DyadicRank.Bits.pivotScan_mem
#print axioms DyadicRank.Bits.negRecip_spec
#print axioms DyadicRank.Bits.clearedWords_cost
#print axioms DyadicRank.Bits.clearedWords_spec
#print axioms DyadicRank.Bits.cleared_det
#print axioms DyadicRank.Bits.det_eq_cleared
#print axioms DyadicRank.Bits.detW_spec
#print axioms DyadicRank.Bits.detCost_succ
#print axioms DyadicRank.Bits.productCost_le_perCube
#print axioms DyadicRank.Bits.detCost_le

/- The inverse on words. On words of 3 bits a step at two rows takes 608
columns, 192 for the scaled row and 416 for the cleared row, and at one row 96;
the inverse cost at two rows is 1228 and at one row 99. Over `ZMod 5` the
matrix [[1, 2], [3, 4]] has determinant 3 and inverse [[3, 1], [4, 2]]: the
run on the rows [0, 1] returns the inverse in `3·1 + 608 + 3·1 + 608 = 1222`
columns, each row finding its pivot at the first pending column it tests; the
permutation matrix [[0, 1], [1, 0]] is its own inverse through a pivot in the
second column; and the singular matrix of ones stops after one step with the
words [1, 1 | 1, 0] and [0, 0 | 4, 1] in `3·1 + 608 + 3·1` columns. The
inverse of [2] over `ZMod 5` is [3]. -/
private def matA2 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun x y => if x = 0 then (if y = 0 then 1 else 2) else (if y = 0 then 3 else 4)

private def matS2 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun _ _ => (1 : ZMod 5)

private def matP2 : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun x y => if x = y then (0 : ZMod 5) else 1

private def matA2i : Matrix (Fin 2) (Fin 2) (ZMod 5) :=
  Matrix.of fun x y => if x = 0 then (if y = 0 then 3 else 1) else (if y = 0 then 4 else 2)

private def wordsS1 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℕ :=
  Matrix.of fun x y =>
    if x = 0 then
      (match y with
      | .inl 0 => 1 | .inl 1 => 1 | .inr 0 => 1 | .inr 1 => 0)
    else
      (match y with
      | .inl 0 => 0 | .inl 1 => 0 | .inr 0 => 4 | .inr 1 => 1)

example : DyadicRank.Bits.gjStepCost 3 2 = 192 + 416 := by decide
example : DyadicRank.Bits.gjStepCost 3 1 = 96 := by decide
example : DyadicRank.Bits.invertCost 3 2 = 12 + 2 * 608 := by decide
example : DyadicRank.Bits.invertCost 3 1 = 3 + 96 := by decide
example : matA2.det = (3 : ZMod 5) := by decide
set_option maxRecDepth 40000 in
example : (DyadicRank.Bits.gjW 3 5 [0, 1] [0, 1]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words matA2)) id).2 =
    3 * 1 + 608 + 3 * 1 + 608 := by decide +kernel
set_option maxRecDepth 40000 in
example : DyadicRank.Bits.gjOutW (DyadicRank.Bits.gjW 3 5 [0, 1] [0, 1]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words matA2)) id).1 = DyadicRank.Bits.words matA2i := by
  decide +kernel
set_option maxRecDepth 40000 in
example : DyadicRank.Bits.gjOutW (DyadicRank.Bits.gjW 3 5 [0, 1] [0, 1]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words matP2)) id).1 = DyadicRank.Bits.words matP2 := by
  decide +kernel
set_option maxRecDepth 40000 in
example : (DyadicRank.Bits.gjW 3 5 [0, 1] [0, 1]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words matS2)) id).1 = ((wordsS1, id, [1])) := by
  decide +kernel
set_option maxRecDepth 40000 in
example : (DyadicRank.Bits.gjW 3 5 [0, 1] [0, 1]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words matS2)) id).2 = 3 * 1 + 608 + 3 * 1 := by
  decide +kernel
set_option maxRecDepth 40000 in
example : DyadicRank.Bits.gjOutW (DyadicRank.Bits.gjW 3 5 [0] [0]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words (Matrix.of fun _ _ : Fin 1 => (2 : ZMod 5)))) id).1 =
    DyadicRank.Bits.words (Matrix.of fun _ _ : Fin 1 => (3 : ZMod 5)) := by
  decide +kernel
set_option maxRecDepth 40000 in
example : (DyadicRank.Bits.gjW 3 5 [0] [0]
    (DyadicRank.Bits.augWords (DyadicRank.Bits.words (Matrix.of fun _ _ : Fin 1 => (2 : ZMod 5)))) id).2 =
    3 + 96 := by decide +kernel
#check DyadicRank.Bits.gjStep_apply
#check DyadicRank.Bits.gjStep_det
#check DyadicRank.Bits.gjStep_prod
#check DyadicRank.Bits.augment_inv
#check DyadicRank.Bits.GJInv.pivot
#check DyadicRank.Bits.GJInv.step
#check DyadicRank.Bits.gj_inv
#check DyadicRank.Bits.GJInv.out
#check DyadicRank.Bits.gj_out
#check DyadicRank.Bits.gjStepW_columns
#check DyadicRank.Bits.gjStepW_spec
#check DyadicRank.Bits.gjW_spec
#check DyadicRank.Bits.gjW_cost
#check DyadicRank.Bits.invertCost_le
#check DyadicRank.Bits.invert_cost
#check DyadicRank.Bits.invert_val
#print axioms DyadicRank.Bits.gjStep_apply
#print axioms DyadicRank.Bits.gjStep_det
#print axioms DyadicRank.Bits.gjStep_prod
#print axioms DyadicRank.Bits.augment_inv
#print axioms DyadicRank.Bits.GJInv.pivot
#print axioms DyadicRank.Bits.GJInv.step
#print axioms DyadicRank.Bits.gj_inv
#print axioms DyadicRank.Bits.GJInv.out
#print axioms DyadicRank.Bits.gj_out
#print axioms DyadicRank.Bits.gjStepW_columns
#print axioms DyadicRank.Bits.gjStepW_spec
#print axioms DyadicRank.Bits.gjW_spec
#print axioms DyadicRank.Bits.gjW_cost
#print axioms DyadicRank.Bits.invertCost_le
#print axioms DyadicRank.Bits.invert_cost
#print axioms DyadicRank.Bits.invert_val

/- The adjugates on words. The width parameter of the plan of size 6 is 12.
On words of 3 bits with three magnitude bits the adjugate cost is 598 at one
row, 16 for the reduced Gram entry, 435 for the determinant, 99 for the inverse
and 48 for the scaling, and 2461 at two rows; with one magnitude bit it is
2589 at two rows. Over `ZMod 5` the reduced Gram entry of a one-vertex host is
the word 1 in 48 columns, and the Gram matrix of the row {0} on the basis of
both rows of a two-vertex host is [[1, 1], [1, 2]]; scaling the words of [1]
by the word 3 gives the words of [3] in 48 columns. -/
example : DyadicRank.Bits.planWidth 6 = 12 := by decide
example : DyadicRank.Bits.adjugateCost 3 1 1 = 16 + 435 + 99 + 48 := by decide
example : DyadicRank.Bits.adjugateCost 3 1 2 = 64 + 977 + 1228 + 192 := by decide
example : DyadicRank.Bits.adjugateCost 3 3 2 = 192 + 977 + 1228 + 192 := by decide
example : (DyadicRank.Bits.gramWords 3 3 5 (by decide)
    (fun _i : Fin 1 => (Finset.univ : Finset (Fin 1))) Finset.univ).2 = 48 := by decide
example : (DyadicRank.Bits.gramWords 3 3 5 (by decide)
    (fun _i : Fin 1 => (Finset.univ : Finset (Fin 1))) Finset.univ).1 =
    DyadicRank.Bits.words
      (Matrix.of fun _x _y : ↥(Finset.univ : Finset (Fin 1)) => (1 : ZMod 5)) := by decide
example : (DyadicRank.Bits.gramWords 3 3 5 (by decide)
    (fun i : Fin 2 => if i = 0 then ({0} : Finset (Fin 2)) else Finset.univ) Finset.univ).1 =
    DyadicRank.Bits.words (Matrix.of fun i j : ↥(Finset.univ : Finset (Fin 2)) =>
      if (i : Fin 2) = 1 ∧ (j : Fin 2) = 1 then (2 : ZMod 5) else 1) := by decide
example : DyadicRank.Bits.scaleWords 3 5 3
    (DyadicRank.Bits.words (Matrix.of fun _x _y : Fin 1 => (1 : ZMod 5))) =
    (DyadicRank.Bits.words (Matrix.of fun _x _y : Fin 1 => (3 : ZMod 5)), 48) := by decide
#check DyadicRank.Bits.adjugate_eq_det_smul_inv
#check DyadicRank.Bits.planWidth
#check DyadicRank.Bits.searchLimit_mono
#check DyadicRank.Bits.moduli_zero
#check DyadicRank.Bits.moduli_prime
#check DyadicRank.Bits.prime_fits_det
#check DyadicRank.Bits.gram_lt
#check DyadicRank.Bits.gramWords_spec
#check DyadicRank.Bits.gramDetWords_spec
#check DyadicRank.Bits.gramInvWords_spec
#check DyadicRank.Bits.scaleWords_spec
#check DyadicRank.Bits.adjugateWords_spec
#check DyadicRank.Bits.adjugateCost_le
#check DyadicRank.Bits.feed_columns
#check DyadicRank.Bits.feed_adjugateWords
#check DyadicRank.Bits.cofactorW_spec
#check DyadicRank.Bits.cofactorWords_spec
#check DyadicRank.Bits.gramCofactorWords_spec
#check DyadicRank.Bits.feed_gramCofactorWords
#check DyadicRank.Bits.characteristic_le
#check DyadicRank.Bits.projectWords_le
#check DyadicRank.Sparse.reconstruction_count
#check DyadicRank.Sparse.adjugatePrice_le
#check DyadicRank.Sparse.factorPrice_le
#check DyadicRank.Sparse.factorElim_le
#check DyadicRank.Sparse.factorWords_spec
#check DyadicRank.Sparse.cutElim_le
#check DyadicRank.Sparse.pricesWords_le
#check DyadicRank.Sparse.probesColumns_le_plan
#check DyadicRank.Hier.pricesWords_line
#check DyadicRank.Hier.runColumns_le_budget
#check DyadicRank.Hier.signed_schedule_words
#print axioms DyadicRank.Bits.adjugate_eq_det_smul_inv
#print axioms DyadicRank.Bits.planWidth
#print axioms DyadicRank.Bits.searchLimit_mono
#print axioms DyadicRank.Bits.moduli_zero
#print axioms DyadicRank.Bits.moduli_prime
#print axioms DyadicRank.Bits.prime_fits_det
#print axioms DyadicRank.Bits.gram_lt
#print axioms DyadicRank.Bits.gramWords_spec
#print axioms DyadicRank.Bits.gramDetWords_spec
#print axioms DyadicRank.Bits.gramInvWords_spec
#print axioms DyadicRank.Bits.scaleWords_spec
#print axioms DyadicRank.Bits.adjugateWords_spec
#print axioms DyadicRank.Bits.adjugateCost_le
#print axioms DyadicRank.Bits.feed_columns
#print axioms DyadicRank.Bits.feed_adjugateWords
#print axioms DyadicRank.Bits.cofactorW_spec
#print axioms DyadicRank.Bits.adj_relation
#print axioms DyadicRank.Bits.singular_outer
#print axioms DyadicRank.Bits.gj_stops
#print axioms DyadicRank.Bits.dependencyW_spec
#print axioms DyadicRank.Bits.dependencyW_cost
#print axioms DyadicRank.Bits.outerW_spec
#print axioms DyadicRank.Bits.singularW_spec
#print axioms DyadicRank.Bits.uniformAdjW_spec
#print axioms DyadicRank.Hier.singletonLaidColumns_le_budget
#print axioms DyadicRank.Bits.cofactorWords_spec
#print axioms DyadicRank.Bits.gramCofactorWords_spec
#print axioms DyadicRank.Bits.feed_gramCofactorWords
#print axioms DyadicRank.Bits.characteristic_le
#print axioms DyadicRank.Bits.projectWords_le
#print axioms DyadicRank.Sparse.reconstruction_count
#print axioms DyadicRank.Sparse.adjugatePrice_le
#print axioms DyadicRank.Sparse.factorPrice_le
#print axioms DyadicRank.Sparse.factorElim_le
#print axioms DyadicRank.Sparse.factorWords_spec
#print axioms DyadicRank.Sparse.cutElim_le
#print axioms DyadicRank.Sparse.pricesWords_le
#print axioms DyadicRank.Sparse.probesColumns_le_plan
#print axioms DyadicRank.Hier.pricesWords_line
#print axioms DyadicRank.Hier.runColumns_le_budget
#print axioms DyadicRank.Hier.signed_schedule_words

/- The value of the projection in words. The projection `Bits.projectWords`
returns, with its columns, the pairs of each reconstruction prime and the
words fed at it; `Bits.projectWords_residue` proves that the fed words are the
residues of the integer numerator, and `Bits.wordTable_eq` that the signed CRT
of these residues over the reconstruction characteristics is the stored
integer table of the plan (`Bits.wordTable_table`, `Sparse.cutWordTable_eq`).
The columns split into the tile products, the adjugates and the reconstruction
of the stored table from the fed words (`Sparse.factorWords_columns`,
`Sparse.cutWords_columns`), bounded separately by the projection price, by the
adjugate price and by the CRT price, once per factor. The reconstruction of
one entry is the mixed-radix signed CRT of Section 17 over the fed words
(`Bits.entryTable`, `Bits.tableWords`), the stored table at a plan
(`Bits.tableWords_val`, `Sparse.cutTableWords`), at `23ℓ² + 25ℓ + 1` cubes of
the plan's rate for `ℓ` characteristics (`Bits.tableEntryColumns_le`), within
the CRT price (`Bits.projectWords_tables_le`); over two characteristics on
words of 3 bits at the width 7, one step costs 12·4·7 + 4·4 + 8·48 + 2·7·3 +
7 + 2·7·4 = 841 columns and one entry 2·841 + 7 = 1689. On an explicit
list of pairs, the residue at the prime of a pair is the word of the first
pair at that prime, and zero at a prime without a pair. The accesses of the
reconstruction are charged as in Section 24: per characteristic the read of
the fed word and the read and the write of the partial residue, then the
write of the entry (`Bits.tableLog`, `Bits.tableLog_sum`,
`Bits.tableLog_length`), so that one laid entry over two characteristics on
words of 3 bits costs 1689 + 41 + 35 = 1765 columns at an address width of 4
(`Bits.tableEntryLaid`), at most twice the columns of its steps and decode
plus an address and a control step per access (`Bits.tableEntryLaid_le`), and
the laid reconstruction of a stored table stays within twice the CRT price
times the word rate of the plan plus the addresses and the control of its
accesses (`Bits.tableWordsLaid`, `Bits.crtAddressPrice`,
`Bits.projectWords_tables_laid_le`). -/
example : DyadicRank.Radix.fee 3 7 = 12 * 4 * 7 + 4 * 4 + 8 * 48 + 2 * 7 * 3 + 7 + 2 * 7 * 4 := by
  decide
example : DyadicRank.Bits.tableEntryColumns 3 2 = 2 * 841 + 7 := by decide
example : DyadicRank.Bits.tableLog 3 7 2 = [3, 7, 7, 3, 7, 7, 7] := by decide
example : DyadicRank.Bits.tableEntryLaid 3 2 4 = 1689 + 41 + 35 := by decide
example : DyadicRank.Bits.entryResidue (s := (Finset.univ : Finset (Fin 1))) 0 ⟨0, by decide⟩
    [(5, Matrix.of fun (_x : Fin 1) (_y : ↥(Finset.univ : Finset (Fin 1))) => 3),
      (7, Matrix.of fun _ _ => 2)] 5 = ((3 : ℕ) : ZMod 5) := by decide
example : DyadicRank.Bits.entryResidue (s := (Finset.univ : Finset (Fin 1))) 0 ⟨0, by decide⟩
    [(5, Matrix.of fun (_x : Fin 1) (_y : ↥(Finset.univ : Finset (Fin 1))) => 3),
      (7, Matrix.of fun _ _ => 2)] 7 = ((2 : ℕ) : ZMod 7) := by decide
example : DyadicRank.Bits.entryResidue (s := (Finset.univ : Finset (Fin 1))) 0 ⟨0, by decide⟩
    [(5, Matrix.of fun (_x : Fin 1) (_y : ↥(Finset.univ : Finset (Fin 1))) => 3)] 11 =
      (0 : ZMod 11) := by decide
#check DyadicRank.Bits.characteristics
#check DyadicRank.Bits.characteristics_length
#check DyadicRank.Bits.characteristics_mem
#check DyadicRank.Bits.charWords
#check DyadicRank.Bits.WordProjection
#check DyadicRank.Bits.WordProjection.columns
#check DyadicRank.Bits.projectWords
#check DyadicRank.Bits.projectWords_mem
#check DyadicRank.Bits.projectWords_exists
#check DyadicRank.Bits.projectWords_residue
#check DyadicRank.Bits.charWords_le
#check DyadicRank.Bits.characteristic_le
#check DyadicRank.Bits.projectWords_feeds_le
#check DyadicRank.Bits.projectWords_adjugates_le
#check DyadicRank.Bits.projectWords_tables_le
#check DyadicRank.Bits.projectWords_le
#check DyadicRank.Bits.recover_columns
#check DyadicRank.Bits.tableEntryColumns
#check DyadicRank.Bits.tableEntryColumns_le
#check DyadicRank.Bits.entryTable
#check DyadicRank.Bits.entryTable_cost
#check DyadicRank.Bits.entryTable_value
#check DyadicRank.Bits.tableWords
#check DyadicRank.Bits.tableWords_cost
#check DyadicRank.Bits.tableWords_val
#check DyadicRank.Bits.tableLog
#check DyadicRank.Bits.tableLog_sum
#check DyadicRank.Bits.tableLog_length
#check DyadicRank.Bits.tableEntryLaid
#check DyadicRank.Bits.tableEntryLaid_eq
#check DyadicRank.Bits.tableEntryLaid_le
#check DyadicRank.Bits.tableWordsLaid
#check DyadicRank.Bits.tableWordsLaid_table
#check DyadicRank.Bits.tableWordsLaid_le
#check DyadicRank.Bits.crtAddressPrice
#check DyadicRank.Bits.crtAddressPrice_nonneg
#check DyadicRank.Bits.projectWords_tables_laid_le
#check DyadicRank.Sparse.crtPrice
#check DyadicRank.Sparse.crtPrice_le
#check DyadicRank.Sparse.cutTableWords
#check DyadicRank.Bits.entryResidue
#check DyadicRank.Bits.entryResidue_eq
#check DyadicRank.Bits.wordTable
#check DyadicRank.Bits.wordTable_eq
#check DyadicRank.Bits.wordTable_table
#check DyadicRank.Sparse.factorWords_columns
#check DyadicRank.Sparse.factorWords_feeds_le
#check DyadicRank.Sparse.factorWords_adjugates_le
#check DyadicRank.Sparse.cutWordTable_eq
#check DyadicRank.Sparse.cutWords_columns
#check DyadicRank.Hier.planColumnsOf
#check DyadicRank.Hier.planColumnsOf_le
#print axioms DyadicRank.Bits.characteristics
#print axioms DyadicRank.Bits.characteristics_length
#print axioms DyadicRank.Bits.characteristics_mem
#print axioms DyadicRank.Bits.charWords
#print axioms DyadicRank.Bits.WordProjection
#print axioms DyadicRank.Bits.WordProjection.columns
#print axioms DyadicRank.Bits.projectWords
#print axioms DyadicRank.Bits.projectWords_mem
#print axioms DyadicRank.Bits.projectWords_exists
#print axioms DyadicRank.Bits.projectWords_residue
#print axioms DyadicRank.Bits.charWords_le
#print axioms DyadicRank.Bits.characteristic_le
#print axioms DyadicRank.Bits.projectWords_feeds_le
#print axioms DyadicRank.Bits.projectWords_adjugates_le
#print axioms DyadicRank.Bits.projectWords_tables_le
#print axioms DyadicRank.Bits.projectWords_le
#print axioms DyadicRank.Bits.recover_columns
#print axioms DyadicRank.Bits.tableEntryColumns
#print axioms DyadicRank.Bits.tableEntryColumns_le
#print axioms DyadicRank.Bits.entryTable
#print axioms DyadicRank.Bits.entryTable_cost
#print axioms DyadicRank.Bits.entryTable_value
#print axioms DyadicRank.Bits.tableWords
#print axioms DyadicRank.Bits.tableWords_cost
#print axioms DyadicRank.Bits.tableWords_val
#print axioms DyadicRank.Bits.tableLog
#print axioms DyadicRank.Bits.tableLog_sum
#print axioms DyadicRank.Bits.tableLog_length
#print axioms DyadicRank.Bits.tableEntryLaid
#print axioms DyadicRank.Bits.tableEntryLaid_eq
#print axioms DyadicRank.Bits.tableEntryLaid_le
#print axioms DyadicRank.Bits.tableWordsLaid
#print axioms DyadicRank.Bits.tableWordsLaid_table
#print axioms DyadicRank.Bits.tableWordsLaid_le
#print axioms DyadicRank.Bits.crtAddressPrice
#print axioms DyadicRank.Bits.crtAddressPrice_nonneg
#print axioms DyadicRank.Bits.projectWords_tables_laid_le
#print axioms DyadicRank.Sparse.crtPrice
#print axioms DyadicRank.Sparse.crtPrice_le
#print axioms DyadicRank.Sparse.cutTableWords
#print axioms DyadicRank.Bits.entryResidue
#print axioms DyadicRank.Bits.entryResidue_eq
#print axioms DyadicRank.Bits.wordTable
#print axioms DyadicRank.Bits.wordTable_eq
#print axioms DyadicRank.Bits.wordTable_table
#print axioms DyadicRank.Sparse.factorWords_columns
#print axioms DyadicRank.Sparse.factorWords_feeds_le
#print axioms DyadicRank.Sparse.factorWords_adjugates_le
#print axioms DyadicRank.Sparse.cutWordTable_eq
#print axioms DyadicRank.Sparse.cutWords_columns
#print axioms DyadicRank.Hier.planColumnsOf
#print axioms DyadicRank.Hier.planColumnsOf_le

/- The stored strips as words. The magnitude bits at rank bound r are the
ceiling log of the radius at r plus one, 6 at r = 2 for a host of at most two
vertices, whose radius is 32. Over `ZMod 5`, on words of 3 bits, the entry
word of the stored entry −3 formed from its residue 3 at that prime and the
reciprocal 3 of the determinant 2 is the word 1 in 96 columns, two products;
the reciprocal word of the determinant 2 at two magnitude bits is the word 3
in 320 columns. The words of the strips of a hierarchy at depth 0 cost
nothing, and the stored entries of a hierarchy at depth 0 number 0. The
direct reduction on words of 3 bits of the entry −3 of 6 magnitude bits at
the primes 5 and 7 has the words [3, 3] of its magnitude, the sign true, in
2 times 96 columns, one pass of 4(b+1) = 16 columns over the 6 magnitude
bits per prime, and 96 is within one cube of the word rate at that magnitude.
One remainder tree over 12 moduli of 4 bits and an entry of 6 magnitude bits
costs, at most, the framed rate at 55 plus twelve times the framed rate at
110, above the 12 cubes of the direct reduction; so the cheaper cube of 12
primes is 12 times 96, and the shared reduction of the entry 3 at the primes
5 and 7 takes the direct route. The remainder tree itself is run by the
framed recursions and is not evaluated here. The layout of the direct
reduction reads the magnitude of 6 bits and writes the word of 3 bits per
prime, so the entry −3 at the primes 5 and 7 is laid out in 192 columns plus
18 bits of traffic plus two addresses of 4 bits and two control steps per
prime, 230 in all, and the laid reduction of a hierarchy at depth 0 is 0. The
tree route is laid out too: per entry the read of the magnitude of 6 bits
and, per modulus, the read of the modulus of 4 bits and the write of its
residue word of 3 bits (`Sparse.treeLog`, `Sparse.treeLog_sum`,
`Sparse.treeLog_length`), so that over two moduli its laid cube is the tree
plus 20 bits of traffic and five accesses, 1860229236 + 20 + 25
(`Sparse.treeLaidCube`), against 230 for the laid direct route
(`Sparse.directLaidCube`); the cheaper laid cube is therefore 230
(`Sparse.laidCube`) and the laid shared reduction of the entry −3 at the
primes 5 and 7 takes the direct route (`Sparse.entrySharedLaid`), with the
laid reduction of a hierarchy at depth 0 again 0
(`Sparse.laidSharedColumnsOf`). -/
example : DyadicRank.Sparse.entryBits Bool 2 = 6 := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.inverseWord 3 2 5 (by decide) 2 = (3, 32 + 288) := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.entryWordOf 3 5 (by decide) (-3) 3 3 = (1, 96) := by decide
example : DyadicRank.Sparse.stripEntries (fun _ : Bool => [true]) 0 [false, true] = 0 := by
  decide
example : DyadicRank.Sparse.stripColumns 3 2 (fun _ : Bool => [true]) 0 [false, true] = 0 := by
  decide
example : DyadicRank.Sparse.treeCube 3 6 12 =
    DyadicRank.Newton.framedRate DyadicRank.Fermat.framedRate (6 + (12 * 4 + 1)) +
      12 * DyadicRank.Newton.framedRate DyadicRank.Fermat.framedRate (2 * (12 * 4 + 1)) := by
  decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.directWord 3 6 5 (-3) = 3 := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.entryDirect 3 6 [5, 7] (-3) = ([3, 3], true, 192) := by decide
example : DyadicRank.Sparse.reduceCube 3 6 = 96 := by decide
example : DyadicRank.Sparse.sharedCube 3 6 12 = 12 * 96 := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.entryShared 3 6 [5, 7] 3 = ([3, 3], false, 192) := by decide
example : DyadicRank.Sparse.directLog 3 6 [5, 7] = [6, 3, 6, 3] := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.entryLaid 3 6 4 [5, 7] (-3) = ([3, 3], true, 192 + 18 + 20) := by
  decide
example : DyadicRank.Sparse.laidColumnsOf 3 6 4 [5] (fun _ : Bool => [true]) 0 [false, true] = 0 := by
  decide
example : DyadicRank.Sparse.treeLog 3 6 2 = [6, 4, 3, 4, 3] := by decide
example : DyadicRank.Sparse.directLaidCube 3 6 4 2 = 230 := by decide
example : DyadicRank.Sparse.treeLaidCube 3 6 4 2 = DyadicRank.Sparse.treeCube 3 6 2 + 20 + 25 := by
  decide
example : DyadicRank.Sparse.laidCube 3 6 4 2 = 230 := by decide
set_option maxRecDepth 8000 in
example : DyadicRank.Sparse.entrySharedLaid 3 6 4 [5, 7] (-3) = ([3, 3], true, 230) := by decide
example : DyadicRank.Sparse.laidSharedColumnsOf 3 6 4 [5] (fun _ : Bool => [true]) 0
    [false, true] = 0 := by decide
example : DyadicRank.Sparse.sharedColumnsOf 3 6 [5] (fun _ : Bool => [true]) 0 [false, true] = 0 := by
  decide
#check DyadicRank.Sparse.entryBits
#check DyadicRank.Sparse.radius_mono
#check DyadicRank.Sparse.entryBits_mono
#check DyadicRank.Sparse.numerator_lt_entryBits
#check DyadicRank.Sparse.det_lt_entryBits
#check DyadicRank.Sparse.int_cast_ne_zero
#check DyadicRank.Sparse.inverseWord
#check DyadicRank.Sparse.inverseWord_spec
#check DyadicRank.Sparse.inverseWord_columns
#check DyadicRank.Sparse.entryWordOf
#check DyadicRank.Sparse.entryWordOf_spec
#check DyadicRank.Sparse.entryWordOf_columns
#check DyadicRank.Sparse.entryResidues
#check DyadicRank.Sparse.entryResidues_words
#check DyadicRank.Sparse.entryResidues_sign
#check DyadicRank.Sparse.entryResidues_columns
#check DyadicRank.Sparse.treeCube
#check DyadicRank.Sparse.treeCube_pos
#check DyadicRank.Sparse.treeCube_mono
#check DyadicRank.Sparse.entryResidues_le
#check DyadicRank.Sparse.reduceCube
#check DyadicRank.Sparse.reduceCube_le_perCube
#check DyadicRank.Sparse.directWord
#check DyadicRank.Sparse.directWord_eq
#check DyadicRank.Sparse.entryDirect
#check DyadicRank.Sparse.entryDirect_words
#check DyadicRank.Sparse.entryDirect_sign
#check DyadicRank.Sparse.entryDirect_columns
#check DyadicRank.Sparse.sharedCube
#check DyadicRank.Sparse.sharedCube_le_tree
#check DyadicRank.Sparse.sharedCube_le_direct
#check DyadicRank.Sparse.sharedCube_le_cube
#check DyadicRank.Sparse.sharedCube_mono
#check DyadicRank.Sparse.entryShared
#check DyadicRank.Sparse.entryShared_words
#check DyadicRank.Sparse.entryShared_sign
#check DyadicRank.Sparse.entryShared_le
#check DyadicRank.Sparse.residueAt
#check DyadicRank.Sparse.residueAt_eq
#check DyadicRank.Sparse.entryWordAt
#check DyadicRank.Sparse.entryWordAt_columns
#check DyadicRank.Sparse.asStrip_entry
#check DyadicRank.Sparse.asStrip_entry_words
#check DyadicRank.Sparse.directLog
#check DyadicRank.Sparse.directLog_sum
#check DyadicRank.Sparse.directLog_length
#check DyadicRank.Sparse.entryLaid
#check DyadicRank.Sparse.entryLaid_words
#check DyadicRank.Sparse.entryLaid_sign
#check DyadicRank.Sparse.entryLaid_columns
#check DyadicRank.Sparse.entryLaid_le
#check DyadicRank.Sparse.cutLaidColumns
#check DyadicRank.Sparse.cutLaidColumns_le
#check DyadicRank.Sparse.laidColumnsOf
#check DyadicRank.Sparse.laidColumnsOf_le
#check DyadicRank.Sparse.treeLog
#check DyadicRank.Sparse.treeLog_sum
#check DyadicRank.Sparse.treeLog_length
#check DyadicRank.Sparse.treeLaidCube
#check DyadicRank.Sparse.directLaidCube
#check DyadicRank.Sparse.laidCube
#check DyadicRank.Sparse.laidCube_le_tree
#check DyadicRank.Sparse.laidCube_le_direct
#check DyadicRank.Sparse.laidCube_le_cube
#check DyadicRank.Sparse.treeLaidCube_mono
#check DyadicRank.Sparse.directLaidCube_mono
#check DyadicRank.Sparse.laidCube_mono
#check DyadicRank.Sparse.entryTreeLaid
#check DyadicRank.Sparse.entryTreeLaid_words
#check DyadicRank.Sparse.entryTreeLaid_sign
#check DyadicRank.Sparse.entryTreeLaid_le
#check DyadicRank.Sparse.entrySharedLaid
#check DyadicRank.Sparse.entrySharedLaid_words
#check DyadicRank.Sparse.entrySharedLaid_sign
#check DyadicRank.Sparse.entrySharedLaid_le
#check DyadicRank.Sparse.cutLaidSharedColumns
#check DyadicRank.Sparse.cutLaidSharedColumns_le
#check DyadicRank.Sparse.laidSharedColumnsOf
#check DyadicRank.Sparse.laidSharedColumnsOf_le
#check DyadicRank.Sparse.laidSharedColumnsOf_le_cube
#check DyadicRank.Sparse.laidSharedColumnsOf_le_tree
#check DyadicRank.Sparse.cut_basis_le
#check DyadicRank.Sparse.stripEntries
#check DyadicRank.Sparse.stripEntries_le
#check DyadicRank.Sparse.cutResidues
#check DyadicRank.Sparse.cutSharedColumns
#check DyadicRank.Sparse.cutSharedColumns_le
#check DyadicRank.Sparse.sharedColumnsOf
#check DyadicRank.Sparse.sharedColumnsOf_le
#check DyadicRank.Sparse.sharedColumnsOf_le_tree
#check DyadicRank.Sparse.sharedColumnsOf_le_cube
#check DyadicRank.Sparse.cutStripColumns
#check DyadicRank.Sparse.cutStripColumns_le
#check DyadicRank.Sparse.stripColumns
#check DyadicRank.Sparse.stripColumns_le
#check DyadicRank.Sparse.cutEntriesColumns_le
#check DyadicRank.Sparse.entriesColumnsOf_le
#print axioms DyadicRank.Sparse.entryBits
#print axioms DyadicRank.Sparse.radius_mono
#print axioms DyadicRank.Sparse.entryBits_mono
#print axioms DyadicRank.Sparse.numerator_lt_entryBits
#print axioms DyadicRank.Sparse.det_lt_entryBits
#print axioms DyadicRank.Sparse.int_cast_ne_zero
#print axioms DyadicRank.Sparse.inverseWord
#print axioms DyadicRank.Sparse.inverseWord_spec
#print axioms DyadicRank.Sparse.inverseWord_columns
#print axioms DyadicRank.Sparse.entryWordOf
#print axioms DyadicRank.Sparse.entryWordOf_spec
#print axioms DyadicRank.Sparse.entryWordOf_columns
#print axioms DyadicRank.Sparse.entryResidues
#print axioms DyadicRank.Sparse.entryResidues_words
#print axioms DyadicRank.Sparse.entryResidues_sign
#print axioms DyadicRank.Sparse.entryResidues_columns
#print axioms DyadicRank.Sparse.treeCube
#print axioms DyadicRank.Sparse.treeCube_pos
#print axioms DyadicRank.Sparse.treeCube_mono
#print axioms DyadicRank.Sparse.entryResidues_le
#print axioms DyadicRank.Sparse.reduceCube
#print axioms DyadicRank.Sparse.reduceCube_le_perCube
#print axioms DyadicRank.Sparse.directWord
#print axioms DyadicRank.Sparse.directWord_eq
#print axioms DyadicRank.Sparse.entryDirect
#print axioms DyadicRank.Sparse.entryDirect_words
#print axioms DyadicRank.Sparse.entryDirect_sign
#print axioms DyadicRank.Sparse.entryDirect_columns
#print axioms DyadicRank.Sparse.sharedCube
#print axioms DyadicRank.Sparse.sharedCube_le_tree
#print axioms DyadicRank.Sparse.sharedCube_le_direct
#print axioms DyadicRank.Sparse.sharedCube_le_cube
#print axioms DyadicRank.Sparse.sharedCube_mono
#print axioms DyadicRank.Sparse.entryShared
#print axioms DyadicRank.Sparse.entryShared_words
#print axioms DyadicRank.Sparse.entryShared_sign
#print axioms DyadicRank.Sparse.entryShared_le
#print axioms DyadicRank.Sparse.residueAt
#print axioms DyadicRank.Sparse.residueAt_eq
#print axioms DyadicRank.Sparse.entryWordAt
#print axioms DyadicRank.Sparse.entryWordAt_columns
#print axioms DyadicRank.Sparse.asStrip_entry
#print axioms DyadicRank.Sparse.asStrip_entry_words
#print axioms DyadicRank.Sparse.directLog
#print axioms DyadicRank.Sparse.directLog_sum
#print axioms DyadicRank.Sparse.directLog_length
#print axioms DyadicRank.Sparse.entryLaid
#print axioms DyadicRank.Sparse.entryLaid_words
#print axioms DyadicRank.Sparse.entryLaid_sign
#print axioms DyadicRank.Sparse.entryLaid_columns
#print axioms DyadicRank.Sparse.entryLaid_le
#print axioms DyadicRank.Sparse.cutLaidColumns
#print axioms DyadicRank.Sparse.cutLaidColumns_le
#print axioms DyadicRank.Sparse.laidColumnsOf
#print axioms DyadicRank.Sparse.laidColumnsOf_le
#print axioms DyadicRank.Sparse.treeLog
#print axioms DyadicRank.Sparse.treeLog_sum
#print axioms DyadicRank.Sparse.treeLog_length
#print axioms DyadicRank.Sparse.treeLaidCube
#print axioms DyadicRank.Sparse.directLaidCube
#print axioms DyadicRank.Sparse.laidCube
#print axioms DyadicRank.Sparse.laidCube_le_tree
#print axioms DyadicRank.Sparse.laidCube_le_direct
#print axioms DyadicRank.Sparse.laidCube_le_cube
#print axioms DyadicRank.Sparse.treeLaidCube_mono
#print axioms DyadicRank.Sparse.directLaidCube_mono
#print axioms DyadicRank.Sparse.laidCube_mono
#print axioms DyadicRank.Sparse.entryTreeLaid
#print axioms DyadicRank.Sparse.entryTreeLaid_words
#print axioms DyadicRank.Sparse.entryTreeLaid_sign
#print axioms DyadicRank.Sparse.entryTreeLaid_le
#print axioms DyadicRank.Sparse.entrySharedLaid
#print axioms DyadicRank.Sparse.entrySharedLaid_words
#print axioms DyadicRank.Sparse.entrySharedLaid_sign
#print axioms DyadicRank.Sparse.entrySharedLaid_le
#print axioms DyadicRank.Sparse.cutLaidSharedColumns
#print axioms DyadicRank.Sparse.cutLaidSharedColumns_le
#print axioms DyadicRank.Sparse.laidSharedColumnsOf
#print axioms DyadicRank.Sparse.laidSharedColumnsOf_le
#print axioms DyadicRank.Sparse.laidSharedColumnsOf_le_cube
#print axioms DyadicRank.Sparse.laidSharedColumnsOf_le_tree
#print axioms DyadicRank.Sparse.cut_basis_le
#print axioms DyadicRank.Sparse.stripEntries
#print axioms DyadicRank.Sparse.stripEntries_le
#print axioms DyadicRank.Sparse.cutResidues
#print axioms DyadicRank.Sparse.cutSharedColumns
#print axioms DyadicRank.Sparse.cutSharedColumns_le
#print axioms DyadicRank.Sparse.sharedColumnsOf
#print axioms DyadicRank.Sparse.sharedColumnsOf_le
#print axioms DyadicRank.Sparse.sharedColumnsOf_le_tree
#print axioms DyadicRank.Sparse.sharedColumnsOf_le_cube
#print axioms DyadicRank.Sparse.cutStripColumns
#print axioms DyadicRank.Sparse.cutStripColumns_le
#print axioms DyadicRank.Sparse.stripColumns
#print axioms DyadicRank.Sparse.stripColumns_le
#print axioms DyadicRank.Sparse.cutEntriesColumns_le
#print axioms DyadicRank.Sparse.entriesColumnsOf_le

#print axioms DyadicRank.PanelDet.pivot
#print axioms DyadicRank.PanelDet.compute_ok
#print axioms DyadicRank.PanelDet.detW_ok
#print axioms DyadicRank.PanelDet.analyze_ok
#print axioms DyadicRank.PanelDet.odd_ok
#print axioms DyadicRank.PanelDet.allCost_le

#print axioms DyadicRank.PanelVote.trial_ok
#print axioms DyadicRank.PanelVote.rational
#print axioms DyadicRank.PanelVote.flags_eq
#print axioms DyadicRank.PanelVote.flags_cost
#print axioms DyadicRank.PanelVote.compareRows_ok
#print axioms DyadicRank.PanelDet.halves_spec
#print axioms DyadicRank.PanelDet.shuffle_sign
#print axioms DyadicRank.PanelDet.combined_le
#print axioms DyadicRank.PanelVote.run_ok
#print axioms DyadicRank.Cache.slotVote_spec
#print axioms DyadicRank.Cache.panelTree_basis
#print axioms DyadicRank.Cache.Slots.store_spec

#print axioms DyadicRank.Bits.divisorRun_spec
#print axioms DyadicRank.Cache.Slots.chosenRun_spec

#print axioms DyadicRank.Cache.Slots.formProduct_spec
#print axioms DyadicRank.Cache.Slots.formAndScreen_spec

#print axioms DyadicRank.MomentWire.digits_size
#print axioms DyadicRank.MomentWire.fetch_digits

#print axioms DyadicRank.MomentWire.stream_size
#print axioms DyadicRank.MomentWire.pull_count
#print axioms DyadicRank.MomentWire.pull_stream
#print axioms DyadicRank.MomentWire.dump_size
#print axioms DyadicRank.MomentWire.load_count
#print axioms DyadicRank.MomentWire.load_dump

#print axioms DyadicRank.MomentWire.probe_eq
#print axioms DyadicRank.MomentWire.sample_cost
#print axioms DyadicRank.MomentWire.sample_image
#print axioms DyadicRank.MomentWire.stamp_eq
#print axioms DyadicRank.MomentWire.stamp_length

#print axioms DyadicRank.MomentWire.frame_width
#print axioms DyadicRank.MomentWire.readBank_size

#print axioms DyadicRank.MomentWire.dimensions
#print axioms DyadicRank.MomentWire.image_size
#print axioms DyadicRank.MomentWire.reload_image

#print axioms DyadicRank.MomentWire.openBank_eq
#print axioms DyadicRank.MomentWire.exchange_eq

#print axioms DyadicRank.MomentWire.feed_good

#print axioms DyadicRank.MomentWire.feed_more
#print axioms DyadicRank.MomentWire.recover_spec
#print axioms DyadicRank.MomentWire.staged_spec

#print axioms DyadicRank.MomentWire.flush_eq

#print axioms DyadicRank.MomentWire.serve_spec

#print axioms DyadicRank.MomentWire.length_eq
#print axioms DyadicRank.MomentWire.test_eq
#print axioms DyadicRank.MomentWire.test_cost
#print axioms DyadicRank.MomentWire.run_iff
#print axioms DyadicRank.MomentWire.refused

#print axioms DyadicRank.MomentWire.space_le
#print axioms DyadicRank.MomentWire.port_le
#print axioms DyadicRank.MomentWire.passes_le

#print axioms DyadicRank.MomentWire.preparation
#print axioms DyadicRank.MomentWire.need_le
#print axioms DyadicRank.MomentWire.run_spec

#print axioms DyadicRank.MomentObstruction.gather_length
#print axioms DyadicRank.MomentObstruction.member_length
#print axioms DyadicRank.MomentObstruction.full_slates
#print axioms DyadicRank.MomentObstruction.root_split
#print axioms DyadicRank.MomentObstruction.root_length

#print axioms DyadicRank.MomentObstruction.partners
#print axioms DyadicRank.MomentObstruction.singleton_row
#print axioms DyadicRank.MomentObstruction.alphabet_size

#print axioms DyadicRank.MomentObstruction.cut_rows
#print axioms DyadicRank.MomentObstruction.half_bounds
#print axioms DyadicRank.MomentObstruction.paired_rank
#print axioms DyadicRank.MomentObstruction.matching

#print axioms DyadicRank.MomentObstruction.size_cells
#print axioms DyadicRank.MomentObstruction.traffic_two
#print axioms DyadicRank.MomentObstruction.size_fee
#print axioms DyadicRank.MomentObstruction.size_charge

#print axioms DyadicRank.MomentObstruction.scale_le
#print axioms DyadicRank.MomentObstruction.power_gap
#print axioms DyadicRank.MomentObstruction.matching_gap

#print axioms DyadicRank.MomentLocal.letters_pos
#print axioms DyadicRank.MomentLocal.mass_pos
#print axioms DyadicRank.MomentLocal.mass_mono
#print axioms DyadicRank.MomentLocal.budget_pos
#print axioms DyadicRank.MomentLocal.budget_mono

#print axioms DyadicRank.MomentLocal.growth_step
#print axioms DyadicRank.MomentLocal.budget_step

#print axioms DyadicRank.MomentLocal.branch

#print axioms DyadicRank.MomentLocal.gather_sum
#print axioms DyadicRank.MomentLocal.build_size

#print axioms DyadicRank.MomentLocal.letters_le
#print axioms DyadicRank.MomentLocal.degree_pred
#print axioms DyadicRank.MomentLocal.mass_width
#print axioms DyadicRank.MomentLocal.budget_width

#print axioms DyadicRank.MomentLocal.program_size
#print axioms DyadicRank.MomentLocal.width_bound

#print axioms DyadicRank.MomentLocal.quota_base
#print axioms DyadicRank.MomentLocal.size_for
#print axioms DyadicRank.MomentLocal.factor_size
#print axioms DyadicRank.MomentLocal.factor_limit
#print axioms DyadicRank.MomentLocal.power_bits
#print axioms DyadicRank.MomentLocal.factor_digits

#print axioms DyadicRank.MomentLocal.key_eq
#print axioms DyadicRank.MomentLocal.key_le

#print axioms DyadicRank.MomentLocal.work_le
#print axioms DyadicRank.MomentLocal.io_le
#print axioms DyadicRank.MomentLocal.tapes_le
#print axioms DyadicRank.MomentLocal.linear

#print axioms DyadicRank.MomentLocal.combined_mono
#print axioms DyadicRank.MomentLocal.rank_price

#print axioms DyadicRank.MomentLocal.run_fast
#print axioms DyadicRank.MomentLocal.rank_space

#print axioms DyadicRank.MomentLocal.mass_blank
#print axioms DyadicRank.MomentLocal.mass_quiet
#print axioms DyadicRank.MomentLocal.mass_band

#print axioms DyadicRank.MomentLocal.volume_le
#print axioms DyadicRank.MomentLocal.tax_le
#print axioms DyadicRank.MomentLocal.band_iff
#print axioms DyadicRank.MomentLocal.band_fits
#print axioms DyadicRank.MomentLocal.band_rank
#print axioms DyadicRank.MomentLocal.band_vc

#print axioms DyadicRank.MomentLocal.filtered_eq
#print axioms DyadicRank.MomentLocal.filtered_iff
#print axioms DyadicRank.MomentLocal.price_mono

#print axioms DyadicRank.MomentLocal.filtered_fast

#print axioms DyadicRank.MomentLocal.low_reduced
#print axioms DyadicRank.MomentLocal.no_letters
#print axioms DyadicRank.MomentLocal.no_arcs
#print axioms DyadicRank.MomentLocal.low_root

#print axioms DyadicRank.MomentLocal.matching_low
#print axioms DyadicRank.MomentLocal.filtered_low
#print axioms DyadicRank.MomentLocal.filtered_matching

#print axioms DyadicRank.MomentDense.degree
#print axioms DyadicRank.MomentDense.entries
#print axioms DyadicRank.MomentDense.loopless
#print axioms DyadicRank.MomentDense.incoming

#print axioms DyadicRank.MomentDense.across
#print axioms DyadicRank.MomentDense.count
#print axioms DyadicRank.MomentDense.nonblank
#print axioms DyadicRank.MomentDense.palette

#print axioms DyadicRank.MomentDense.kept
#print axioms DyadicRank.MomentDense.unchanged

#print axioms DyadicRank.MomentDense.size_run
#print axioms DyadicRank.MomentDense.gap

#print axioms DyadicRank.MomentDense.filtered_gap

#print axioms DyadicRank.MomentReuse.Keeps.refl
#print axioms DyadicRank.MomentReuse.Keeps.chain
#print axioms DyadicRank.MomentReuse.Keeps.step
#print axioms DyadicRank.MomentReuse.drop_overwrite
#print axioms DyadicRank.MomentReuse.replaced

#print axioms DyadicRank.MomentReuse.feed_keeps
#print axioms DyadicRank.MomentReuse.sweep_keeps

#print axioms DyadicRank.MomentReuse.stage_data
#print axioms DyadicRank.MomentReuse.stage_keeps

#print axioms DyadicRank.MomentReuse.flush_stored
#print axioms DyadicRank.MomentReuse.serve_spec

#print axioms DyadicRank.MomentReuse.run_iff
#print axioms DyadicRank.MomentReuse.refused
#print axioms DyadicRank.MomentReuse.probe_saving

#print axioms DyadicRank.MomentReuse.run_spec

#print axioms DyadicRank.MomentReuse.capacity_le
#print axioms DyadicRank.MomentReuse.run_fast

#print axioms DyadicRank.MomentFloor.active_count
#print axioms DyadicRank.MomentFloor.split_count
#print axioms DyadicRank.MomentFloor.repeat_le

#print axioms DyadicRank.MomentFloor.pair_le
#print axioms DyadicRank.MomentFloor.lower_sum

#print axioms DyadicRank.MomentFloor.build_lower
#print axioms DyadicRank.MomentFloor.program_lower
#print axioms DyadicRank.MomentFloor.sandwich

#print axioms DyadicRank.MomentFloor.request_lower
#print axioms DyadicRank.MomentFloor.charge_lower

#print axioms DyadicRank.MomentTransfer.expand_bound
#print axioms DyadicRank.MomentTransfer.row_mem
#print axioms DyadicRank.MomentTransfer.alphabet_subset
#print axioms DyadicRank.MomentTransfer.letters_bound

#print axioms DyadicRank.MomentTransfer.cut_eq
#print axioms DyadicRank.MomentTransfer.restricted
#print axioms DyadicRank.MomentTransfer.triple_rank
#print axioms DyadicRank.MomentTransfer.bounded_prune

#print axioms DyadicRank.MomentTransfer.mass_le
#print axioms DyadicRank.MomentTransfer.root_le
#print axioms DyadicRank.MomentTransfer.length_le

#print axioms DyadicRank.MomentChoice.clip_sum
#print axioms DyadicRank.MomentChoice.clip_mul
#print axioms DyadicRank.MomentChoice.joinRow_eq

#print axioms DyadicRank.MomentChoice.keys
#print axioms DyadicRank.MomentChoice.read_row
#print axioms DyadicRank.MomentChoice.table_correct
#print axioms DyadicRank.MomentChoice.measure_eq

#print axioms DyadicRank.MomentChoice.walks_bound
#print axioms DyadicRank.MomentChoice.walks_digits
#print axioms DyadicRank.MomentChoice.entry_le
#print axioms DyadicRank.MomentChoice.key_bound
#print axioms DyadicRank.MomentChoice.product_digits

#print axioms DyadicRank.MomentChoice.nodes_eq
#print axioms DyadicRank.MomentChoice.choose_iff
#print axioms DyadicRank.MomentChoice.survey_bound

#print axioms DyadicRank.MomentChoice.walk_iff
#print axioms DyadicRank.MomentChoice.walk_spec

#print axioms DyadicRank.MomentChoice.key_spec
#print axioms DyadicRank.MomentChoice.perRow_size
#print axioms DyadicRank.MomentChoice.perRow_le
#print axioms DyadicRank.MomentChoice.perRow_digits

#print axioms DyadicRank.MomentChoice.walk_bound
#print axioms DyadicRank.MomentChoice.stretch_pos
#print axioms DyadicRank.MomentChoice.key_bound_price

#print axioms DyadicRank.MomentChoice.branch_iff
#print axioms DyadicRank.MomentChoice.branch_spec

#print axioms DyadicRank.MomentChoice.affine
#print axioms DyadicRank.MomentChoice.front_bound

#print axioms DyadicRank.MomentChoice.run_eq
#print axioms DyadicRank.MomentChoice.run_iff
#print axioms DyadicRank.MomentChoice.run_spec

#print axioms DyadicRank.MomentChoice.probe_le
#print axioms DyadicRank.MomentChoice.space_le

#print axioms DyadicRank.MomentChoice.window_le
#print axioms DyadicRank.MomentChoice.units_walk
#print axioms DyadicRank.MomentChoice.units_local
#print axioms DyadicRank.MomentChoice.units_original
#print axioms DyadicRank.MomentChoice.units_covered

#print axioms DyadicRank.MomentChoice.of_units
#print axioms DyadicRank.MomentChoice.fast
#print axioms DyadicRank.MomentChoice.all_lists
#print axioms DyadicRank.MomentChoice.half

#print axioms DyadicRank.MomentChoice.root_power
#print axioms DyadicRank.MomentChoice.dense_choice
#print axioms DyadicRank.MomentChoice.bypass

#print axioms DyadicRank.MomentFusion.sound
#print axioms DyadicRank.MomentFusion.volume
#print axioms DyadicRank.MomentFusion.labels_le
#print axioms DyadicRank.MomentFusion.score_eq
#print axioms DyadicRank.MomentFusion.test_iff
#print axioms DyadicRank.MomentFusion.count_le

#print axioms DyadicRank.MomentFusion.rectangle_iff
#print axioms DyadicRank.MomentFusion.rectangle_spec

#print axioms DyadicRank.MomentFusion.setup_bound
#print axioms DyadicRank.MomentFusion.rectangle_bound

#print axioms DyadicRank.MomentFusion.run_iff
#print axioms DyadicRank.MomentFusion.run_spec

#print axioms DyadicRank.MomentFusion.space_le
#print axioms DyadicRank.MomentFusion.of_classes
#print axioms DyadicRank.MomentFusion.count_bound
#print axioms DyadicRank.MomentFusion.fast

#print axioms DyadicRank.MomentFusion.scale_gap

#print axioms DyadicRank.MomentFusion.key_lower
#print axioms DyadicRank.MomentFusion.gap

#print axioms DyadicRank.MomentPost.encode_size
#print axioms DyadicRank.MomentPost.pack_field
#print axioms DyadicRank.MomentPost.combine_eq

#print axioms DyadicRank.MomentPost.park_eq
#print axioms DyadicRank.MomentPost.drop_slot
#print axioms DyadicRank.MomentPost.restore

#print axioms DyadicRank.MomentPost.fits_iff
#print axioms DyadicRank.MomentPost.dimensions

#print axioms DyadicRank.MomentPost.finish_eq

#print axioms DyadicRank.MomentPost.visit_spec

#print axioms DyadicRank.MomentPost.exact_fit
#print axioms DyadicRank.MomentPost.scan_spec
#print axioms DyadicRank.MomentPost.block_le
#print axioms DyadicRank.MomentPost.space_le
#print axioms DyadicRank.MomentPost.traffic

#print axioms DyadicRank.MomentPost.depth_growth
#print axioms DyadicRank.MomentPost.depth_bound
#print axioms DyadicRank.MomentPost.fields_le
#print axioms DyadicRank.MomentPost.digits_le
#print axioms DyadicRank.MomentPost.overlay

#print axioms DyadicRank.MomentRediscover.sound
#print axioms DyadicRank.MomentRediscover.volume
#print axioms DyadicRank.MomentRediscover.prefer_iff
#print axioms DyadicRank.MomentRediscover.units_le
#print axioms DyadicRank.MomentRediscover.base

#print axioms DyadicRank.MomentRediscover.price_affine
#print axioms DyadicRank.MomentRediscover.extra_bound
#print axioms DyadicRank.MomentRediscover.variable_bound

#print axioms DyadicRank.MomentRediscover.deliver_iff
#print axioms DyadicRank.MomentRediscover.deliver_spec

#print axioms DyadicRank.MomentRediscover.on_open
#print axioms DyadicRank.MomentRediscover.fallback
#print axioms DyadicRank.MomentRediscover.solve_iff

#print axioms DyadicRank.MomentRediscover.open_le
#print axioms DyadicRank.MomentRediscover.fallback_eq
#print axioms DyadicRank.MomentRediscover.solve_spec
#print axioms DyadicRank.MomentRediscover.request_le

#print axioms DyadicRank.MomentRediscover.short
#print axioms DyadicRank.MomentRediscover.proceed
#print axioms DyadicRank.MomentRediscover.port_le
#print axioms DyadicRank.MomentRediscover.stack_le
#print axioms DyadicRank.MomentRediscover.run_iff

#print axioms DyadicRank.MomentRediscover.carry
#print axioms DyadicRank.MomentRediscover.fee_le
#print axioms DyadicRank.MomentRediscover.run_spec
#print axioms DyadicRank.MomentRediscover.joint

#print axioms DyadicRank.MomentRediscover.columns
#print axioms DyadicRank.MomentRediscover.left_count
#print axioms DyadicRank.MomentRediscover.right_count
#print axioms DyadicRank.MomentRediscover.visible_mem

#print axioms DyadicRank.MomentRediscover.class_counts
#print axioms DyadicRank.MomentRediscover.Covers.visible
#print axioms DyadicRank.MomentRediscover.pool_bound

#print axioms DyadicRank.MomentRediscover.power_le
#print axioms DyadicRank.MomentRediscover.volume_le
#print axioms DyadicRank.MomentRediscover.trace_price
#print axioms DyadicRank.MomentRediscover.cover_price

#print axioms DyadicRank.MomentRediscover.Across.outgoing
#print axioms DyadicRank.MomentRediscover.Across.incoming
#print axioms DyadicRank.MomentRediscover.cut_count
#print axioms DyadicRank.MomentRediscover.cut_price

#print axioms DyadicRank.MomentRediscover.Blocks.vc
#print axioms DyadicRank.MomentRediscover.Blocks.transpose

#print axioms DyadicRank.MomentRediscover.Blocks.minor
#print axioms DyadicRank.MomentRediscover.Blocks.alphabet_le

#print axioms DyadicRank.MomentRediscover.open_units
#print axioms DyadicRank.MomentRediscover.of_units
#print axioms DyadicRank.MomentRediscover.inherited
#print axioms DyadicRank.MomentRediscover.fast
#print axioms DyadicRank.MomentRediscover.blocks
#print axioms DyadicRank.MomentRediscover.covered

#print axioms DyadicRank.MomentRediscover.symmetric_volume
#print axioms DyadicRank.MomentRediscover.block_budget
#print axioms DyadicRank.MomentRediscover.bypass

#print axioms DyadicRank.MomentRediscover.keyed
#print axioms DyadicRank.MomentRediscover.separation
#print axioms DyadicRank.MomentRediscover.gap

#print axioms DyadicRank.MomentDomain.product
#print axioms DyadicRank.MomentDomain.restricted

#print axioms DyadicRank.MomentResident.first_eq
#print axioms DyadicRank.MomentResident.encode_size
#print axioms DyadicRank.MomentResident.decode
#print axioms DyadicRank.MomentResident.read_eq

#print axioms DyadicRank.MomentResident.fits_iff

#print axioms DyadicRank.MomentTicket.witness

#print axioms DyadicRank.MomentDomain.present
#print axioms DyadicRank.MomentDomain.sum_piece
#print axioms DyadicRank.MomentDomain.value_eq
#print axioms DyadicRank.MomentDomain.adjoints

#print axioms DyadicRank.MomentResident.decode_one
#print axioms DyadicRank.MomentResident.top_eq
#print axioms DyadicRank.MomentResident.combine_eq

#print axioms DyadicRank.MomentTicket.tickets_le
#print axioms DyadicRank.MomentTicket.volume_issues
#print axioms DyadicRank.MomentTicket.issues_le
#print axioms DyadicRank.MomentTicket.issues_walks
#print axioms DyadicRank.MomentTicket.volume_le
#print axioms DyadicRank.MomentTicket.volume_walks

#print axioms DyadicRank.MomentDomain.dimensions
#print axioms DyadicRank.MomentDomain.part_fee
#print axioms DyadicRank.MomentDomain.sum_fee
#print axioms DyadicRank.MomentDomain.sweep_spec

#print axioms DyadicRank.MomentResident.put
#print axioms DyadicRank.MomentResident.merge_spec

#print axioms DyadicRank.MomentTicket.emit_length
#print axioms DyadicRank.MomentTicket.emit_toFinset
#print axioms DyadicRank.MomentTicket.restore_record
#print axioms DyadicRank.MomentTicket.wire_length
#print axioms DyadicRank.MomentTicket.read_wire

#print axioms DyadicRank.MomentTicket.incoming_eq
#print axioms DyadicRank.MomentTicket.count_eq
#print axioms DyadicRank.MomentTicket.digits
#print axioms DyadicRank.MomentTicket.meter_eq

#print axioms DyadicRank.MomentTicket.incoming_le
#print axioms DyadicRank.MomentTicket.outgoing_le
#print axioms DyadicRank.MomentTicket.rows_cap
#print axioms DyadicRank.MomentTicket.rank_rows
#print axioms DyadicRank.MomentTicket.rank_cap
#print axioms DyadicRank.MomentTicket.block_rows
#print axioms DyadicRank.MomentTicket.blocks

#print axioms DyadicRank.MomentDomain.feed_good

#print axioms DyadicRank.MomentResident.visit_spec

#print axioms DyadicRank.MomentTicket.local_image_le
#print axioms DyadicRank.MomentTicket.mixed_counts
#print axioms DyadicRank.MomentTicket.mixed_issues
#print axioms DyadicRank.MomentTicket.cap_of_valid
#print axioms DyadicRank.MomentTicket.mixed_cap

#print axioms DyadicRank.MomentTicket.fits
#print axioms DyadicRank.MomentTicket.send_spec

#print axioms DyadicRank.MomentDomain.profile_spec
#print axioms DyadicRank.MomentDomain.write_spec

#print axioms DyadicRank.MomentResident.exact_fit
#print axioms DyadicRank.MomentResident.scan_spec

#print axioms DyadicRank.MomentTicket.collect_spec
#print axioms DyadicRank.MomentTicket.build_spec

#print axioms DyadicRank.MomentTicket.across
#print axioms DyadicRank.MomentTicket.incident_union
#print axioms DyadicRank.MomentTicket.incident_full

#print axioms DyadicRank.MomentDomain.affine
#print axioms DyadicRank.MomentDomain.charge_bound

#print axioms DyadicRank.MomentResident.overlay
#print axioms DyadicRank.MomentResident.block_le
#print axioms DyadicRank.MomentResident.space_le
#print axioms DyadicRank.MomentResident.traffic

#print axioms DyadicRank.MomentTicket.path
#print axioms DyadicRank.MomentTicket.order_cap

#print axioms DyadicRank.MomentDomain.output_eq

#print axioms DyadicRank.MomentResident.short
#print axioms DyadicRank.MomentResident.proceed
#print axioms DyadicRank.MomentResident.stack_le
#print axioms DyadicRank.MomentResident.run_iff
#print axioms DyadicRank.MomentResident.same_admission

#print axioms DyadicRank.MomentDomain.deliver_iff
#print axioms DyadicRank.MomentDomain.deliver_spec

#print axioms DyadicRank.MomentResident.run_spec
#print axioms DyadicRank.MomentResident.joint
#print axioms DyadicRank.MomentResident.of_units

#print axioms DyadicRank.MomentFive.prefer_iff
#print axioms DyadicRank.MomentFive.interval
#print axioms DyadicRank.MomentFive.base
#print axioms DyadicRank.MomentFive.units_le
#print axioms DyadicRank.MomentFive.selected
#print axioms DyadicRank.MomentFive.fallback

#print axioms DyadicRank.MomentFive.local_eq
#print axioms DyadicRank.MomentFive.old_eq
#print axioms DyadicRank.MomentFive.solve_iff

#print axioms DyadicRank.MomentFive.variable_le
#print axioms DyadicRank.MomentFive.solve_spec
#print axioms DyadicRank.MomentFive.request_le

#print axioms DyadicRank.MomentFive.short
#print axioms DyadicRank.MomentFive.proceed
#print axioms DyadicRank.MomentFive.stack_le
#print axioms DyadicRank.MomentFive.run_iff

#print axioms DyadicRank.MomentFive.front_bound
#print axioms DyadicRank.MomentFive.fee_le
#print axioms DyadicRank.MomentFive.run_spec
#print axioms DyadicRank.MomentFive.joint
#print axioms DyadicRank.MomentFive.of_units

#print axioms DyadicRank.MomentFive.priced
#print axioms DyadicRank.MomentFive.inherited
#print axioms DyadicRank.MomentFive.count_le
#print axioms DyadicRank.MomentFive.cap_price
#print axioms DyadicRank.MomentFive.rank_price
#print axioms DyadicRank.MomentFive.neighborhood

#print axioms DyadicRank.MomentFive.one
#print axioms DyadicRank.MomentFive.block_records
#print axioms DyadicRank.MomentFive.blocks
#print axioms DyadicRank.MomentFive.bypass

#print axioms DyadicRank.MomentFive.dyadic
#print axioms DyadicRank.MomentFive.dyadic_vc
#print axioms DyadicRank.MomentFive.dyadic_cover

#print axioms DyadicRank.MomentFive.local_lower
#print axioms DyadicRank.MomentFive.floor
#print axioms DyadicRank.MomentFive.forced

#print axioms DyadicRank.MomentFive.separation
#print axioms DyadicRank.MomentFive.gap

#print axioms DyadicRank.MomentIsland.test_iff
#print axioms DyadicRank.MomentIsland.mem_part
#print axioms DyadicRank.MomentIsland.loopless
#print axioms DyadicRank.MomentIsland.entries

#print axioms DyadicRank.MomentShelter.detects_zero
#print axioms DyadicRank.MomentShelter.tag_ne
#print axioms DyadicRank.MomentShelter.nonblank_le

#print axioms DyadicRank.MomentSplice.copy_eq

#print axioms DyadicRank.MomentIsland.sources_part
#print axioms DyadicRank.MomentIsland.masks_part
#print axioms DyadicRank.MomentIsland.keep_part
#print axioms DyadicRank.MomentIsland.filtered
#print axioms DyadicRank.MomentIsland.closed_reduced

#print axioms DyadicRank.MomentIsland.closed_aug
#print axioms DyadicRank.MomentIsland.mixed_local
#print axioms DyadicRank.MomentIsland.mixed_part

#print axioms DyadicRank.MomentIsland.colour
#print axioms DyadicRank.MomentIsland.summand_eq
#print axioms DyadicRank.MomentIsland.entry_eq

#print axioms DyadicRank.MomentIsland.rank_part
#print axioms DyadicRank.MomentIsland.bounded_part
#print axioms DyadicRank.MomentIsland.blank_rank
#print axioms DyadicRank.MomentIsland.bounded_blank
#print axioms DyadicRank.MomentIsland.bounded_right

#print axioms DyadicRank.MomentIsland.undirected
#print axioms DyadicRank.MomentIsland.row_of_mem
#print axioms DyadicRank.MomentIsland.blocks

#print axioms DyadicRank.MomentShelter.of_width
#print axioms DyadicRank.MomentShelter.of_rank
#print axioms DyadicRank.MomentShelter.merged
#print axioms DyadicRank.MomentShelter.letters_le

#print axioms DyadicRank.MomentSplice.image_cons
#print axioms DyadicRank.MomentSplice.weave_eq
#print axioms DyadicRank.MomentSplice.dump_eq

#print axioms DyadicRank.MomentIsland.side_iff
#print axioms DyadicRank.MomentIsland.side_cost
#print axioms DyadicRank.MomentIsland.side_left
#print axioms DyadicRank.MomentIsland.side_right
#print axioms DyadicRank.MomentIsland.side_test_iff
#print axioms DyadicRank.MomentIsland.side_rows
#print axioms DyadicRank.MomentIsland.side_rank

#print axioms DyadicRank.MomentShelter.mass_le
#print axioms DyadicRank.MomentShelter.root_active
#print axioms DyadicRank.MomentShelter.root_rank
#print axioms DyadicRank.MomentShelter.original

#print axioms DyadicRank.MomentSplice.sample_take
#print axioms DyadicRank.MomentSplice.join_size
#print axioms DyadicRank.MomentSplice.weave_dump
#print axioms DyadicRank.MomentSplice.read_eq

#print axioms DyadicRank.MomentShelter.trace_part
#print axioms DyadicRank.MomentShelter.letters_part
#print axioms DyadicRank.MomentShelter.mass_part
#print axioms DyadicRank.MomentShelter.root_part

#print axioms DyadicRank.MomentShelter.units_root
#print axioms DyadicRank.MomentShelter.units_width
#print axioms DyadicRank.MomentShelter.units_rank
#print axioms DyadicRank.MomentShelter.units_unchanged

#print axioms DyadicRank.MomentSplice.fields_eq
#print axioms DyadicRank.MomentSplice.selected
#print axioms DyadicRank.MomentSplice.pins

#print axioms DyadicRank.MomentSplice.restore
#print axioms DyadicRank.MomentSplice.layout
#print axioms DyadicRank.MomentSplice.merged

#print axioms DyadicRank.MomentDuo.decline
#print axioms DyadicRank.MomentDuo.accept
#print axioms DyadicRank.MomentDuo.five

#print axioms DyadicRank.MomentDuo.fits
#print axioms DyadicRank.MomentDuo.saving
#print axioms DyadicRank.MomentDuo.pair_spec

#print axioms DyadicRank.MomentDuo.base

#print axioms DyadicRank.MomentDuo.answer_le
#print axioms DyadicRank.MomentDuo.saved
#print axioms DyadicRank.MomentDuo.route_spec

#print axioms DyadicRank.MomentShelter.half_bound
#print axioms DyadicRank.MomentShelter.half_original
#print axioms DyadicRank.MomentShelter.half_rank

#print axioms DyadicRank.MomentDuo.front_le
#print axioms DyadicRank.MomentDuo.price_le
#print axioms DyadicRank.MomentDuo.priced
#print axioms DyadicRank.MomentDuo.run_spec

#print axioms DyadicRank.MomentDuo.left_units
#print axioms DyadicRank.MomentDuo.combine
#print axioms DyadicRank.MomentDuo.separated
#print axioms DyadicRank.MomentDuo.stable

#print axioms DyadicRank.MomentDuo.target
#print axioms DyadicRank.MomentDuo.restrict_valid
#print axioms DyadicRank.MomentDuo.rectangle
#print axioms DyadicRank.MomentDuo.sources_le
#print axioms DyadicRank.MomentDuo.targets_le
#print axioms DyadicRank.MomentDuo.walks_le

#print axioms DyadicRank.MomentDuo.image_le
#print axioms DyadicRank.MomentDuo.local_counts
#print axioms DyadicRank.MomentDuo.records_le

#print axioms DyadicRank.MomentDuo.kept
#print axioms DyadicRank.MomentDuo.unchanged

#print axioms DyadicRank.MomentDuo.baseline
#print axioms DyadicRank.MomentDuo.absorbed
#print axioms DyadicRank.MomentDuo.fixed_right
#print axioms DyadicRank.MomentDuo.variable_right

#print axioms DyadicRank.MomentDuo.previous_le
#print axioms DyadicRank.MomentDuo.compare
#print axioms DyadicRank.MomentDuo.inherit_bound

#print axioms DyadicRank.MomentDuo.pay
#print axioms DyadicRank.MomentDuo.stair_units
#print axioms DyadicRank.MomentDuo.stair
#print axioms DyadicRank.MomentDuo.stair_all

#print axioms DyadicRank.MomentDuo.sharpen
#print axioms DyadicRank.MomentDuo.sharpen_live
#print axioms DyadicRank.MomentDuo.stair_half

#print axioms DyadicRank.MomentDuo.old
#print axioms DyadicRank.MomentDuo.bypass
#print axioms DyadicRank.MomentDuo.crossing

#print axioms DyadicRank.MomentDuo.reordered

#print axioms DyadicRank.MomentDuo.five_request
#print axioms DyadicRank.MomentDuo.reach
#print axioms DyadicRank.MomentDuo.short_pair
#print axioms DyadicRank.MomentDuo.tail

#print axioms DyadicRank.MomentDuo.batch_le
#print axioms DyadicRank.MomentDuo.records_sum
#print axioms DyadicRank.MomentDuo.walks_sum

#print axioms DyadicRank.MomentDuo.local_units
#print axioms DyadicRank.MomentDuo.sum_min
#print axioms DyadicRank.MomentDuo.additive

#print axioms DyadicRank.MomentPeel.labels_eq
#print axioms DyadicRank.MomentPeel.same_iff
#print axioms DyadicRank.MomentPeel.flags_iff
#print axioms DyadicRank.MomentPeel.peel_iff

#print axioms DyadicRank.MomentPeel.copy
#print axioms DyadicRank.MomentPeel.propagate
#print axioms DyadicRank.MomentPeel.closed
#print axioms DyadicRank.MomentPeel.peeled

#print axioms DyadicRank.MomentPeel.eligible
#print axioms DyadicRank.MomentPeel.uniform_of_block
#print axioms DyadicRank.MomentPeel.maximum
#print axioms DyadicRank.MomentPeel.residual

#print axioms DyadicRank.MomentPeel.nested
#print axioms DyadicRank.MomentPeel.residual_cut
#print axioms DyadicRank.MomentPeel.residual_rank

#print axioms DyadicRank.MomentPeel.residual_slack
#print axioms DyadicRank.MomentPeel.residual_units
#print axioms DyadicRank.MomentPeel.competitive

#print axioms DyadicRank.MomentPeel.decode
#print axioms DyadicRank.MomentPeel.transfer_spec

#print axioms DyadicRank.MomentPeel.read_digit
#print axioms DyadicRank.MomentPeel.switches_spec
#print axioms DyadicRank.MomentPeel.flags_fit
#print axioms DyadicRank.MomentPeel.overlay

#print axioms DyadicRank.MomentPeel.within
#print axioms DyadicRank.MomentPeel.scan_spec

#print axioms DyadicRank.MomentPeel.live_iff
#print axioms DyadicRank.MomentPeel.both_iff
#print axioms DyadicRank.MomentPeel.idle
#print axioms DyadicRank.MomentPeel.unsplit

#print axioms DyadicRank.MomentPeel.base
#print axioms DyadicRank.MomentPeel.split_le

#print axioms DyadicRank.MomentPeel.reach
#print axioms DyadicRank.MomentPeel.span_le
#print axioms DyadicRank.MomentPeel.route_spec

#print axioms DyadicRank.MomentPeel.short
#print axioms DyadicRank.MomentPeel.proceed

#print axioms DyadicRank.MomentPeel.moves_le
#print axioms DyadicRank.MomentPeel.front_le
#print axioms DyadicRank.MomentPeel.total_le

#print axioms DyadicRank.MomentPeel.priced
#print axioms DyadicRank.MomentPeel.run_spec
#print axioms DyadicRank.MomentPeel.tail

#print axioms DyadicRank.MomentPeel.optimal_rank
#print axioms DyadicRank.MomentPeel.optimal_units
#print axioms DyadicRank.MomentPeel.compete
#print axioms DyadicRank.MomentPeel.triple
#print axioms DyadicRank.MomentPeel.witness

#print axioms DyadicRank.MomentPeel.compare
#print axioms DyadicRank.MomentPeel.additive

#print axioms DyadicRank.MomentPeel.uniform_part
#print axioms DyadicRank.MomentPeel.retained
#print axioms DyadicRank.MomentPeel.same_colour
#print axioms DyadicRank.MomentPeel.same_residual

#print axioms DyadicRank.MomentPeel.triangle
#print axioms DyadicRank.MomentPeel.differs
#print axioms DyadicRank.MomentPeel.single
#print axioms DyadicRank.MomentPeel.unchanged
#print axioms DyadicRank.MomentPeel.charged

#print axioms DyadicRank.MomentPeel.no_diff
#print axioms DyadicRank.MomentPeel.blocked_iff
#print axioms DyadicRank.MomentPeel.exhausted

#print axioms DyadicRank.MomentPeel.ranked
#print axioms DyadicRank.MomentPeel.blank
#print axioms DyadicRank.MomentPeel.junction
#print axioms DyadicRank.MomentPeel.covered

#print axioms DyadicRank.MomentPeel.estimate
#print axioms DyadicRank.MomentPeel.filtered_bound
#print axioms DyadicRank.MomentPeel.unchanged_bound

#print axioms DyadicRank.MomentPeel.absorbed
#print axioms DyadicRank.MomentPeel.fixed_rank
#print axioms DyadicRank.MomentPeel.variable_rank

#print axioms DyadicRank.MomentPeel.strip
#print axioms DyadicRank.MomentPeel.quarters
#print axioms DyadicRank.MomentPeel.quarter_cost

#print axioms DyadicRank.MomentPeel.stair
#print axioms DyadicRank.MomentPeel.stair_unchanged
#print axioms DyadicRank.MomentPeel.bypass

#print axioms DyadicRank.MomentPeel.scale
#print axioms DyadicRank.MomentPeel.gap
#print axioms DyadicRank.MomentLink.start_good
#print axioms DyadicRank.MomentLink.paint_spec
#print axioms DyadicRank.MomentLink.splice_tag
#print axioms DyadicRank.MomentLink.splice_moves
#print axioms DyadicRank.MomentLink.splice_good
#print axioms DyadicRank.MomentLink.size_le
#print axioms DyadicRank.MomentLink.size_sum
#print axioms DyadicRank.MomentLink.total_size
#print axioms DyadicRank.MomentLink.doubles
#print axioms DyadicRank.MomentLink.fund
#print axioms DyadicRank.MomentLink.initial
#print axioms DyadicRank.MomentLink.gain
#print axioms DyadicRank.MomentLink.splice_paid
#print axioms DyadicRank.MomentLink.splice_joined
#print axioms DyadicRank.MomentLink.step_joined
#print axioms DyadicRank.MomentLink.scan_spec
#print axioms DyadicRank.MomentLink.arcs_length
#print axioms DyadicRank.MomentLink.mem_arcs
#print axioms DyadicRank.MomentLink.edge
#print axioms DyadicRank.MomentLink.respects
#print axioms DyadicRank.MomentLink.moves_paid
#print axioms DyadicRank.MomentLink.moves_le
#print axioms DyadicRank.MomentLink.stable
#print axioms DyadicRank.MomentLink.trail_spec
#print axioms DyadicRank.MomentLink.boot_holds
#print axioms DyadicRank.MomentLink.separate
#print axioms DyadicRank.MomentLink.patch_sizes
#print axioms DyadicRank.MomentLink.patch_spec
#print axioms DyadicRank.MomentLink.occupied
#print axioms DyadicRank.MomentLink.visit_spec
#print axioms DyadicRank.MomentLink.sweep_spec
#print axioms DyadicRank.MomentLink.store_spec
#print axioms DyadicRank.MomentLink.pointer_address
#print axioms DyadicRank.MomentLink.getRow_eq
#print axioms DyadicRank.MomentLink.decode_eq
#print axioms DyadicRank.MomentLink.image_length
#print axioms DyadicRank.MomentLink.reload_image
#print axioms DyadicRank.MomentLink.fields_fit
#print axioms DyadicRank.MomentLink.fits
#print axioms DyadicRank.MomentLink.send_spec
#print axioms DyadicRank.MomentLink.deliver_spec
#print axioms DyadicRank.MomentScatter.sum_total
#print axioms DyadicRank.MomentScatter.total_le
#print axioms DyadicRank.MomentScatter.push_spec
#print axioms DyadicRank.MomentScatter.pending_cons
#print axioms DyadicRank.MomentScatter.fold_spec
#print axioms DyadicRank.MomentScatter.collect_bins
#print axioms DyadicRank.MomentScatter.collect_spec
#print axioms DyadicRank.MomentScout.units_eq
#print axioms DyadicRank.MomentScout.walks_le
#print axioms DyadicRank.MomentScout.score_le
#print axioms DyadicRank.MomentScout.digits
#print axioms DyadicRank.MomentScout.minimum_eq
#print axioms DyadicRank.MomentScout.front_le
#print axioms DyadicRank.MomentScout.moves_le
#print axioms DyadicRank.MomentScout.read_spec
#print axioms DyadicRank.MomentTrial.charge_eq
#print axioms DyadicRank.MomentTrial.single
#print axioms DyadicRank.MomentTrial.charge_le
#print axioms DyadicRank.MomentTrial.score_lt
#print axioms DyadicRank.MomentTrial.charge_lt
#print axioms DyadicRank.MomentTrial.choose_value
#print axioms DyadicRank.MomentTrial.actual
#print axioms DyadicRank.MomentTrial.baseline
#print axioms DyadicRank.MomentTrial.tested
#print axioms DyadicRank.MomentTrial.ties
#print axioms DyadicRank.MomentTrial.sends
#print axioms DyadicRank.MomentTrial.Runs.next
#print axioms DyadicRank.MomentTrial.Runs.raise
#print axioms DyadicRank.MomentTrial.switches
#print axioms DyadicRank.MomentTrial.read
#print axioms DyadicRank.MomentTrial.quote_spec
#print axioms DyadicRank.MomentTrial.check_spec
#print axioms DyadicRank.MomentTrial.compete_spec
#print axioms DyadicRank.MomentTrial.loop_spec
#print axioms DyadicRank.MomentDensity.closed
#print axioms DyadicRank.MomentDensity.side_iff
#print axioms DyadicRank.MomentDensity.contains
#print axioms DyadicRank.MomentDensity.decreasing
#print axioms DyadicRank.MomentDensity.order_bound
#print axioms DyadicRank.MomentDensity.arcs_lt
#print axioms DyadicRank.MomentDensity.records_lt
#print axioms DyadicRank.MomentDensity.group
#print axioms DyadicRank.MomentDensity.spent
#print axioms DyadicRank.MomentDensity.residual_score
#print axioms DyadicRank.MomentDensity.cut_lt
#print axioms DyadicRank.MomentDensity.product_lt
#print axioms DyadicRank.MomentDensity.test_eq
#print axioms DyadicRank.MomentDensity.choices_eq
#print axioms DyadicRank.MomentDensity.fits
#print axioms DyadicRank.MomentDensity.panel_spec
#print axioms DyadicRank.MomentDensity.deliver
#print axioms DyadicRank.MomentDensity.batches_eq
#print axioms DyadicRank.MomentDensity.agrees
#print axioms DyadicRank.MomentDensity.select_spec
#print axioms DyadicRank.MomentDensity.reach
#print axioms DyadicRank.MomentDensity.span_le
#print axioms DyadicRank.MomentDensity.units_eq
#print axioms DyadicRank.MomentDensity.no_loss
#print axioms DyadicRank.MomentDensity.tie
#print axioms DyadicRank.MomentDensity.route_spec
#print axioms DyadicRank.MomentDensity.setup_le
#print axioms DyadicRank.MomentDensity.traffic_le
#print axioms DyadicRank.MomentDensity.fixed_le
#print axioms DyadicRank.MomentDensity.short
#print axioms DyadicRank.MomentDensity.exact_run
#print axioms DyadicRank.MomentDensity.priced
#print axioms DyadicRank.MomentDensity.run_spec
#print axioms DyadicRank.MomentDensity.tail
#print axioms DyadicRank.MomentDensity.local_bound
#print axioms DyadicRank.MomentDensity.pointwise
#print axioms DyadicRank.MomentDensity.light
#print axioms DyadicRank.MomentDensity.blocks
#print axioms DyadicRank.MomentDensity.at_scale
#print axioms DyadicRank.MomentDensity.distinct
#print axioms DyadicRank.MomentDensity.tested
#print axioms DyadicRank.MomentDensity.raise_limit
#print axioms DyadicRank.MomentDensity.rounded
#print axioms DyadicRank.MomentDensity.witness
#print axioms DyadicRank.MomentDensity.representative
#print axioms DyadicRank.MomentDensity.eligible
#print axioms DyadicRank.MomentDensity.optimal_rank
#print axioms DyadicRank.MomentDensity.optimal_score
#print axioms DyadicRank.MomentDensity.residual_mono
#print axioms DyadicRank.MomentDensity.roof
#print axioms DyadicRank.MomentDensity.cover
#print axioms DyadicRank.MomentDensity.unfiltered
#print axioms DyadicRank.MomentDensity.absorb
#print axioms DyadicRank.MomentDensity.ranked
#print axioms DyadicRank.MomentDensity.local_rank
#print axioms DyadicRank.MomentDensity.two_ranks
#print axioms DyadicRank.MomentDensity.part_rows
#print axioms DyadicRank.MomentDensity.multipartite
#print axioms DyadicRank.MomentDensity.pay
#print axioms DyadicRank.MomentDensity.two
#print axioms DyadicRank.MomentDensity.stair
#print axioms DyadicRank.MomentDensity.stair_live
#print axioms DyadicRank.MomentDensity.bypass
#print axioms DyadicRank.MomentDensity.hub
#print axioms DyadicRank.MomentDensity.idle
#print axioms DyadicRank.MomentDensity.unchanged
#print axioms DyadicRank.MomentDensity.floor
#print axioms DyadicRank.MomentDensity.scale
#print axioms DyadicRank.MomentDensity.gap
#print axioms DyadicRank.MomentPacked.keep
#print axioms DyadicRank.MomentPacked.edit_spec
#print axioms DyadicRank.MomentPacked.seed_spec
#print axioms DyadicRank.MomentPacked.probes
#print axioms DyadicRank.MomentPacked.tagged_edit
#print axioms DyadicRank.MomentPacked.linked_edit
#print axioms DyadicRank.MomentPacked.putTag_spec
#print axioms DyadicRank.MomentPacked.putHead_spec
#print axioms DyadicRank.MomentPacked.putLink_spec
#print axioms DyadicRank.MomentPacked.putSize_spec
#print axioms DyadicRank.MomentPacked.start_spec
#print axioms DyadicRank.MomentPacked.follow_spec
#print axioms DyadicRank.MomentPacked.finish_spec
#print axioms DyadicRank.MomentPacked.splice_spec
#print axioms DyadicRank.MomentPacked.patch_columns
#print axioms DyadicRank.MomentPacked.joined
#print axioms DyadicRank.MomentPacked.visit_spec
#print axioms DyadicRank.MomentPacked.sweep_spec
#print axioms DyadicRank.MomentPacked.scan_spec
#print axioms DyadicRank.MomentPacked.name_keep
#print axioms DyadicRank.MomentPacked.bump_spec
#print axioms DyadicRank.MomentPacked.fold_spec
#print axioms DyadicRank.MomentPacked.scatter_spec
#print axioms DyadicRank.MomentPacked.limit_eq
#print axioms DyadicRank.MomentPacked.fitsScan
#print axioms DyadicRank.MomentPacked.degree_lt
#print axioms DyadicRank.MomentPacked.prepare_spec
#print axioms DyadicRank.MomentPacked.space
#print axioms DyadicRank.MomentPacked.lower
#print axioms DyadicRank.MomentPacked.slack
#print axioms DyadicRank.MomentPacked.fits
#print axioms DyadicRank.MomentPacked.outside
#print axioms DyadicRank.MomentPacked.inside
#print axioms DyadicRank.MomentPacked.Ready.retain
#print axioms DyadicRank.MomentPacked.flags_eq
#print axioms DyadicRank.MomentPacked.read_room
#print axioms DyadicRank.MomentPacked.quote_room
#print axioms DyadicRank.MomentPacked.check_room
#print axioms DyadicRank.MomentPacked.duel_spec
#print axioms DyadicRank.MomentPacked.loop_spec
#print axioms DyadicRank.MomentPacked.address_bound
#print axioms DyadicRank.MomentPacked.address_lt
#print axioms DyadicRank.MomentPacked.scan_le
#print axioms DyadicRank.MomentPacked.probes_le
#print axioms DyadicRank.MomentPacked.columns_le
#print axioms DyadicRank.MomentPacked.fee_le
#print axioms DyadicRank.MomentPacked.room_le
#print axioms DyadicRank.MomentPacked.select_spec
#print axioms DyadicRank.MomentPacked.bill_le
#print axioms DyadicRank.MomentPacked.rest_le
#print axioms DyadicRank.MomentPacked.short
#print axioms DyadicRank.MomentPacked.exact_run
#print axioms DyadicRank.MomentPacked.priced
#print axioms DyadicRank.MomentPacked.run_spec
#print axioms DyadicRank.MomentDensity.recover_one
#print axioms DyadicRank.MomentDensity.common_columns
#print axioms DyadicRank.MomentDensity.common_bound
#print axioms DyadicRank.MomentDensity.common_linear
#print axioms DyadicRank.MomentDensity.average
#print axioms DyadicRank.MomentDensity.neighbour_linear
#print axioms DyadicRank.MomentDensity.average_rank
#print axioms DyadicRank.MomentDensity.linear_limit
#print axioms DyadicRank.MomentDensity.square_tail
#print axioms DyadicRank.MomentDensity.exceptions
#print axioms DyadicRank.MomentDensity.power_test
#print axioms DyadicRank.MomentDensity.ceiling_price
#print axioms DyadicRank.MomentDensity.rounded_limit
#print axioms DyadicRank.MomentDensity.positive_factor
#print axioms DyadicRank.MomentDensity.covered_units
#print axioms DyadicRank.MomentDensity.average_units
#print axioms DyadicRank.MomentDensity.exception_units
#print axioms DyadicRank.MomentDensity.row_allowance
#print axioms DyadicRank.MomentDensity.dyadic_allowance
#print axioms DyadicRank.MomentDensity.rank_allowance
#print axioms DyadicRank.MomentDensity.sharp_ranks
#print axioms DyadicRank.MomentPacked.tail
#print axioms DyadicRank.MomentPacked.covered
#print axioms DyadicRank.MomentPacked.two_ranks
#print axioms DyadicRank.MomentJoint.test_iff
#print axioms DyadicRank.MomentJoint.mem_part
#print axioms DyadicRank.MomentJoint.loopless
#print axioms DyadicRank.MomentJoint.row_lengths
#print axioms DyadicRank.MomentJoint.entries
#print axioms DyadicRank.MomentJoint.opposite
#print axioms DyadicRank.MomentJoint.undirected
#print axioms DyadicRank.MomentJoint.sumWord_eq
#print axioms DyadicRank.MomentJoint.sum_columns
#print axioms DyadicRank.MomentJoint.read_sum
#print axioms DyadicRank.MomentJoint.zip_image
#print axioms DyadicRank.MomentJoint.sum_size
#print axioms DyadicRank.MomentJoint.zip_dump
#print axioms DyadicRank.MomentJoint.readFee_le
#print axioms DyadicRank.MomentJoint.readSum_eq
#print axioms DyadicRank.MomentJoint.avoids
#print axioms DyadicRank.MomentJoint.colours
#print axioms DyadicRank.MomentJoint.valid_iff
#print axioms DyadicRank.MomentJoint.summand_part
#print axioms DyadicRank.MomentJoint.summand_eq
#print axioms DyadicRank.MomentJoint.entry_eq
#print axioms DyadicRank.MomentJoint.product_le
#print axioms DyadicRank.MomentJoint.entry_lt
#print axioms DyadicRank.MomentJoint.at_pin
#print axioms DyadicRank.MomentJoint.sum_pins
#print axioms DyadicRank.MomentJoint.merged
#print axioms DyadicRank.MomentJoint.pair_spec
#print axioms DyadicRank.MomentJoint.full_iff
#print axioms DyadicRank.MomentJoint.found
#print axioms DyadicRank.MomentJoint.missing
#print axioms DyadicRank.MomentJoint.unique_hub
#print axioms DyadicRank.MomentJoint.joined
#print axioms DyadicRank.MomentJoint.mem_puncture
#print axioms DyadicRank.MomentJoint.fewer
#print axioms DyadicRank.MomentJoint.symmetric
#print axioms DyadicRank.MomentJoint.puncture_closed
#print axioms DyadicRank.MomentJoint.colour_closed
#print axioms DyadicRank.MomentJoint.valid_choice
#print axioms DyadicRank.MomentJoint.proposed_pins
#print axioms DyadicRank.MomentJoint.exception
#print axioms DyadicRank.MomentJoint.records
#print axioms DyadicRank.MomentJoint.first_arcs
#print axioms DyadicRank.MomentJoint.first
#print axioms DyadicRank.MomentJoint.restore
#print axioms DyadicRank.MomentJoint.extend
#print axioms DyadicRank.MomentJoint.light_after
#print axioms DyadicRank.MomentJoint.split
#print axioms DyadicRank.MomentJoint.estimate
#print axioms DyadicRank.MomentJoint.right_rank
#print axioms DyadicRank.MomentJoint.two_sides
#print axioms DyadicRank.MomentJoint.shared_cost
#print axioms DyadicRank.MomentJoint.right_cost
#print axioms DyadicRank.MomentJoint.stair
#print axioms DyadicRank.MomentJoint.bypass
#print axioms DyadicRank.MomentJoint.exact_colour
#print axioms DyadicRank.MomentJoint.recovered
#print axioms DyadicRank.MomentJoint.multipartite
#print axioms DyadicRank.MomentJoint.detected
#print axioms DyadicRank.MomentJoint.bid_eq
#print axioms DyadicRank.MomentJoint.bid_lt
#print axioms DyadicRank.MomentJoint.coefficient_eq
#print axioms DyadicRank.MomentJoint.base_le
#print axioms DyadicRank.MomentJoint.measured
#print axioms DyadicRank.MomentJoint.one_le
#print axioms DyadicRank.MomentJoint.send_spec
#print axioms DyadicRank.MomentJoint.select_spec
#print axioms DyadicRank.MomentJoint.span_le
#print axioms DyadicRank.MomentJoint.route_spec
#print axioms DyadicRank.MomentJoint.traffic_le
#print axioms DyadicRank.MomentJoint.total_le
#print axioms DyadicRank.MomentJoint.short
#print axioms DyadicRank.MomentJoint.exact_run
#print axioms DyadicRank.MomentJoint.priced
#print axioms DyadicRank.MomentJoint.no_loss
#print axioms DyadicRank.MomentJoint.at_hub
#print axioms DyadicRank.MomentJoint.allowance
#print axioms DyadicRank.MomentJoint.auto_price
#print axioms DyadicRank.MomentJoint.execute_spec
#print axioms DyadicRank.MomentJoint.ranked
#print axioms DyadicRank.MomentJoint.light_rank
#print axioms DyadicRank.MomentJoint.inherited
#print axioms DyadicRank.MomentJoint.proposed
#print axioms DyadicRank.MomentJoint.connected
#print axioms DyadicRank.MomentJoint.tail
#print axioms DyadicRank.MomentJoint.whole
#print axioms DyadicRank.MomentJoint.rival
#print axioms DyadicRank.MomentJoint.second
#print axioms DyadicRank.MomentJoint.unchanged
#print axioms DyadicRank.MomentJoint.scale
#print axioms DyadicRank.MomentJoint.floor
#print axioms DyadicRank.MomentJoint.gap
#print axioms DyadicRank.MomentPacked.Cursor.index_eq
#print axioms DyadicRank.MomentPacked.Cursor.seek_eq
#print axioms DyadicRank.MomentPacked.Cursor.step_eq
#print axioms DyadicRank.MomentPacked.Cursor.columns_le
#print axioms DyadicRank.MomentPacked.Cursor.pull_eq
#print axioms DyadicRank.MomentPacked.Cursor.push_eq
#print axioms DyadicRank.MomentPacked.Cursor.get_eq
#print axioms DyadicRank.MomentPacked.Cursor.set_eq
#print axioms DyadicRank.MomentPacked.Cursor.access
#print axioms DyadicRank.MomentPacked.Cursor.Bill.next
#print axioms DyadicRank.MomentPacked.Cursor.Bill.cost
#print axioms DyadicRank.MomentPacked.Cursor.free
#print axioms DyadicRank.MomentPacked.Cursor.positive
#print axioms DyadicRank.MomentPacked.Cursor.read_bill
#print axioms DyadicRank.MomentPacked.Cursor.write_bill
#print axioms DyadicRank.MomentPacked.Cursor.fill_bill
#print axioms DyadicRank.MomentPacked.Cursor.seed_bill
#print axioms DyadicRank.MomentPacked.Cursor.bounds
#print axioms DyadicRank.MomentPacked.Cursor.boot_bill
#print axioms DyadicRank.MomentPacked.Cursor.walk_bill
#print axioms DyadicRank.MomentPacked.Cursor.close_bill
#print axioms DyadicRank.MomentPacked.Cursor.merge_bill
#print axioms DyadicRank.MomentPacked.Cursor.compare_bill
#print axioms DyadicRank.MomentPacked.Cursor.arc_bill
#print axioms DyadicRank.MomentPacked.Cursor.traverse_bill
#print axioms DyadicRank.MomentPacked.Cursor.discover_bill
#print axioms DyadicRank.MomentPacked.Cursor.increment_bill
#print axioms DyadicRank.MomentPacked.Cursor.increments_bill
#print axioms DyadicRank.MomentPacked.Cursor.accumulate_bill
#print axioms DyadicRank.MomentPacked.Cursor.sum_bounds
#print axioms DyadicRank.MomentPacked.Cursor.build_bill
#print axioms DyadicRank.MomentPacked.Cursor.ready
#print axioms DyadicRank.MomentPacked.Cursor.flag_bill
#print axioms DyadicRank.MomentPacked.Cursor.panel_bill
#print axioms DyadicRank.MomentPacked.Cursor.replay_bill
#print axioms DyadicRank.MomentPacked.Cursor.trial_bill
#print axioms DyadicRank.MomentPacked.Cursor.trial_le
#print axioms DyadicRank.MomentPacked.Cursor.execute_eq
#print axioms DyadicRank.MomentPacked.Cursor.priced
#print axioms DyadicRank.MomentPacked.Cursor.flags_two
#print axioms DyadicRank.MomentPacked.Cursor.once_spec
#print axioms DyadicRank.MomentSep.mem_star
#print axioms DyadicRank.MomentSep.mem_side
#print axioms DyadicRank.MomentSep.star_le
#print axioms DyadicRank.MomentSep.side_le
#print axioms DyadicRank.MomentSep.star_loopless
#print axioms DyadicRank.MomentSep.side_loopless
#print axioms DyadicRank.MomentSep.star_symm
#print axioms DyadicRank.MomentSep.side_symm
#print axioms DyadicRank.MomentSep.closed_iff
#print axioms DyadicRank.MomentSep.between_hubs
#print axioms DyadicRank.MomentSep.across
#print axioms DyadicRank.MomentSep.from_hub
#print axioms DyadicRank.MomentSep.from_outer
#print axioms DyadicRank.MomentSep.small_box
#print axioms DyadicRank.MomentSep.full_box
#print axioms DyadicRank.MomentSep.on_box
#print axioms DyadicRank.MomentSep.entry_box
#print axioms DyadicRank.MomentSep.partition_all
#print axioms DyadicRank.MomentSep.partition_away
#print axioms DyadicRank.MomentSep.partition_inner
#print axioms DyadicRank.MomentSep.adds_of
#print axioms DyadicRank.MomentSep.split_source
#print axioms DyadicRank.MomentSep.split_target
#print axioms DyadicRank.MomentSep.sum_pins
#print axioms DyadicRank.MomentSep.merged
#print axioms DyadicRank.MomentSep.pair_spec
#print axioms DyadicRank.MomentSep.tally_eq
#print axioms DyadicRank.MomentSep.quote_leaf
#print axioms DyadicRank.MomentSep.combine_eq
#print axioms DyadicRank.MomentSep.call_good
#print axioms DyadicRank.MomentSep.restrict_good
#print axioms DyadicRank.MomentSep.join_bill
#print axioms DyadicRank.MomentSep.join_good
#print axioms DyadicRank.MomentSep.central_good
#print axioms DyadicRank.MomentSep.lateral_good
#print axioms DyadicRank.MomentSep.seven_good
#print axioms DyadicRank.MomentSep.seven_bill
#print axioms DyadicRank.MomentSep.count
#print axioms DyadicRank.MomentSep.need_bound
#print axioms DyadicRank.MomentSep.poll_call
#print axioms DyadicRank.MomentSep.poll_join
#print axioms DyadicRank.MomentSep.poll_seven
#print axioms DyadicRank.MomentSep.leaf_le
#print axioms DyadicRank.MomentSep.seven_le
#print axioms DyadicRank.MomentSep.fits_width
#print axioms DyadicRank.MomentSep.pick_units
#print axioms DyadicRank.MomentSep.pick_good
#print axioms DyadicRank.MomentSep.test_spec
#print axioms DyadicRank.MomentSep.measure_spec
#print axioms DyadicRank.MomentSep.mem_hubs
#print axioms DyadicRank.MomentSep.closed
#print axioms DyadicRank.MomentSep.recovered
#print axioms DyadicRank.MomentSep.winner_good
#print axioms DyadicRank.MomentSep.select_spec
#print axioms DyadicRank.MomentSep.short
#print axioms DyadicRank.MomentSep.exact_run
#print axioms DyadicRank.MomentSep.traffic_le
#print axioms DyadicRank.MomentSep.fixed_le
#print axioms DyadicRank.MomentSep.best_bill
#print axioms DyadicRank.MomentSep.priced
#print axioms DyadicRank.MomentSep.no_loss
#print axioms DyadicRank.MomentSep.automatic
#print axioms DyadicRank.MomentSep.tail
#print axioms DyadicRank.MomentSep.star_row
#print axioms DyadicRank.MomentSep.star_volume
#print axioms DyadicRank.MomentSep.star_units
#print axioms DyadicRank.MomentSep.penalty_le
#print axioms DyadicRank.MomentSep.collect
#print axioms DyadicRank.MomentSep.records
#print axioms DyadicRank.MomentSep.side_budget
#print axioms DyadicRank.MomentSep.side_units
#print axioms DyadicRank.MomentSep.augmented_counts
#print axioms DyadicRank.MomentSep.augmented_batch
#print axioms DyadicRank.MomentSep.hub_row
#print axioms DyadicRank.MomentSep.ordinary_row
#print axioms DyadicRank.MomentSep.row_pool
#print axioms DyadicRank.MomentSep.restored_batch
#print axioms DyadicRank.MomentSep.restored_records
#print axioms DyadicRank.MomentSep.restored_units
#print axioms DyadicRank.MomentSep.parts_units
#print axioms DyadicRank.MomentSep.side_rows
#print axioms DyadicRank.MomentSep.side_volume
#print axioms DyadicRank.MomentSep.global_units
#print axioms DyadicRank.MomentSep.group_rows
#print axioms DyadicRank.MomentSep.grouped_units
#print axioms DyadicRank.MomentSep.restore_entry
#print axioms DyadicRank.MomentSep.outer_step
#print axioms DyadicRank.MomentSep.restore_cut
#print axioms DyadicRank.MomentSep.restore_rank
#print axioms DyadicRank.MomentSep.erased_symm
#print axioms DyadicRank.MomentSep.group_local
#print axioms DyadicRank.MomentSep.discover
#print axioms DyadicRank.MomentSep.right_units
#print axioms DyadicRank.MomentSep.estimate
#print axioms DyadicRank.MomentSep.global_bound
#print axioms DyadicRank.MomentSep.local_bound
#print axioms DyadicRank.MomentSep.offered
#print axioms DyadicRank.MomentSep.quota_le
#print axioms DyadicRank.MomentSep.ranked
#print axioms DyadicRank.MomentSep.left_price
#print axioms DyadicRank.MomentSep.right_price
#print axioms DyadicRank.MomentSep.scale
#print axioms DyadicRank.MomentSep.staircase
#print axioms DyadicRank.MomentSep.automatic_stair
#print axioms DyadicRank.MomentSep.old_score
#print axioms DyadicRank.MomentSep.bypass
#print axioms DyadicRank.MomentSep.two_iff
#print axioms DyadicRank.MomentSep.inherited
#print axioms DyadicRank.MomentSep.plan_stair
#print axioms DyadicRank.MomentSep.include_search
#print axioms DyadicRank.MomentSep.dispatch_spec
#print axioms DyadicRank.MomentSep.previous
#print axioms DyadicRank.MomentSep.two_rows
#print axioms DyadicRank.MomentSep.row_lengths
#print axioms DyadicRank.MomentSep.sides
#print axioms DyadicRank.MomentSep.seven_base
#print axioms DyadicRank.MomentSep.seven_units
#print axioms DyadicRank.MomentSep.price_iff
#print axioms DyadicRank.MomentSep.exact_min
#print axioms DyadicRank.MomentSep.keep
#print axioms DyadicRank.MomentSep.Marks.blank
#print axioms DyadicRank.MomentSep.Marks.peek_set
#print axioms DyadicRank.MomentSep.Marks.mark
#print axioms DyadicRank.MomentSep.Marks.cleared
#print axioms DyadicRank.MomentSep.Marks.reuse
#print axioms DyadicRank.MomentSep.Marks.count_lt
#print axioms DyadicRank.MomentSep.Marks.bump
#print axioms DyadicRank.MomentSep.Marks.distinct
#print axioms DyadicRank.MomentSep.Marks.same_eq
#print axioms DyadicRank.MomentSep.Marks.row_eq
#print axioms DyadicRank.MomentSep.Marks.sweep_eq
#print axioms DyadicRank.MomentSep.Marks.collect_eq
#print axioms DyadicRank.MomentSep.Marks.fee_le
#print axioms DyadicRank.MomentSep.Marks.many_iff
#print axioms DyadicRank.MomentSep.Marks.first
#print axioms DyadicRank.MomentSep.Marks.hit_set
#print axioms DyadicRank.MomentSep.Marks.hit_many
#print axioms DyadicRank.MomentSep.Marks.route_eq
#print axioms DyadicRank.MomentSep.Marks.run_eq
#print axioms DyadicRank.MomentSep.Marks.input_le
#print axioms DyadicRank.MomentSep.Marks.priced
#print axioms DyadicRank.MomentSep.Marks.previous
#print axioms DyadicRank.MomentSep.Marks.two_rows
#print axioms DyadicRank.MomentStream.begin_row
#print axioms DyadicRank.MomentStream.stamp
#print axioms DyadicRank.MomentStream.count_lt
#print axioms DyadicRank.MomentStream.count_step
#print axioms DyadicRank.MomentStream.touch_eq
#print axioms DyadicRank.MomentStream.decode_eq
#print axioms DyadicRank.MomentStream.readWord_eq
#print axioms DyadicRank.MomentStream.row_spec
#print axioms DyadicRank.MomentStream.empty_valid
#print axioms DyadicRank.MomentStream.add_valid
#print axioms DyadicRank.MomentStream.members_eq
#print axioms DyadicRank.MomentStream.finish_step
#print axioms DyadicRank.MomentStream.fold
#print axioms DyadicRank.MomentStream.fill_cost
#print axioms DyadicRank.MomentStream.boot_spec
#print axioms DyadicRank.MomentStream.fits
#print axioms DyadicRank.MomentStream.raw_eq
#print axioms DyadicRank.MomentStream.scan_spec
#print axioms DyadicRank.MomentStream.length_eq
#print axioms DyadicRank.MomentStream.reads_of_fields
#print axioms DyadicRank.MomentStream.exists_image
#print axioms DyadicRank.MomentStream.choose_eq
#print axioms DyadicRank.MomentStream.run_eq
#print axioms DyadicRank.MomentStream.cost_le
#print axioms DyadicRank.MomentStream.priced
#print axioms DyadicRank.MomentStream.two_rows
#print axioms DyadicRank.StoredJet.restrict_merge
#print axioms DyadicRank.StoredJet.eliminate_eq
#print axioms DyadicRank.StoredJet.restricted_product
#print axioms DyadicRank.StoredJet.pair
#print axioms DyadicRank.StoredJet.literal
#print axioms DyadicRank.StoredJet.step
#print axioms DyadicRank.StoredJet.leaf_eq
#print axioms DyadicRank.StoredJet.contract_eq
#print axioms DyadicRank.StoredJet.pin
#print axioms DyadicRank.StoredJet.paths_le
#print axioms DyadicRank.StoredJet.leafCost_le
#print axioms DyadicRank.StoredJet.accumulate_le
#print axioms DyadicRank.StoredJet.cap_scale
#print axioms DyadicRank.StoredJet.charge_le
#print axioms DyadicRank.StoredJet.reference_length
#print axioms DyadicRank.StoredJet.reference_ok
#print axioms DyadicRank.StoredJet.scaled
#print axioms DyadicRank.StoredJet.evaluate_spec
#print axioms DyadicRank.StoredJet.good
#print axioms DyadicRank.StoredJet.screen_eq
#print axioms DyadicRank.StoredJet.screen_fit
#print axioms DyadicRank.StoredJet.screen_spec
#print axioms DyadicRank.StoredJet.profile_spec
#print axioms DyadicRank.StoredJet.reference_ready
#print axioms DyadicRank.StoredJet.reference_profile
#print axioms DyadicRank.StoredDag.distinct
#print axioms DyadicRank.StoredDag.input_ne
#print axioms DyadicRank.StoredDag.cell_ne
#print axioms DyadicRank.StoredDag.source_ne
#print axioms DyadicRank.StoredDag.once_length
#print axioms DyadicRank.StoredDag.after_node
#print axioms DyadicRank.StoredDag.after_lit
#print axioms DyadicRank.StoredDag.length
#print axioms DyadicRank.StoredDag.Valid.read
#print axioms DyadicRank.StoredDag.Valid.push
#print axioms DyadicRank.StoredDag.valid_emit
#print axioms DyadicRank.StoredDag.compile_length
#print axioms DyadicRank.StoredDag.compile_eq
#print axioms DyadicRank.StoredDag.program_eq
#print axioms DyadicRank.StoredDag.keys_le
#print axioms DyadicRank.StoredDag.collect_le
#print axioms DyadicRank.StoredDag.pool_le
#print axioms DyadicRank.StoredDag.cover
#print axioms DyadicRank.StoredDag.length_le
#print axioms DyadicRank.StoredDag.implements
#print axioms DyadicRank.StoredDag.ready
#print axioms DyadicRank.StoredDag.all_sites
#print axioms DyadicRank.StoredDag.pairs_eq
#print axioms DyadicRank.StoredDag.mass_eq
#print axioms DyadicRank.StoredDag.local_budget
#print axioms DyadicRank.StoredDag.simple_once
#print axioms DyadicRank.StoredDag.simple_body
#print axioms DyadicRank.StoredDag.simple_compile
#print axioms DyadicRank.StoredDag.simple_sites
#print axioms DyadicRank.StoredDag.keys_collect
#print axioms DyadicRank.StoredDag.injective
#print axioms DyadicRank.StoredDag.pair_floor
#print axioms DyadicRank.StoredDag.no_loops
#print axioms DyadicRank.StoredDag.entries
#print axioms DyadicRank.StoredDag.cut_two
#print axioms DyadicRank.StoredDag.rank_two
#print axioms DyadicRank.StoredDag.eligible_outer
#print axioms DyadicRank.StoredDag.quadratic
#print axioms DyadicRank.StoredDag.gap
#print axioms DyadicRank.StoredRam.stage_spec
#print axioms DyadicRank.StoredRam.execute_spec
#print axioms DyadicRank.StoredRam.run_correct
#print axioms DyadicRank.StoredRam.run_spec
#print axioms DyadicRank.StoredRam.good_correct
#print axioms DyadicRank.StoredRam.good
#print axioms DyadicRank.StoredRam.profile_spec
#print axioms DyadicRank.StoredRam.fee_mono
#print axioms DyadicRank.StoredRam.register_bound
#print axioms DyadicRank.StoredRam.ports
#print axioms DyadicRank.StoredRam.bounded_profile
#print axioms DyadicRank.StoredRam.local_profile
#print axioms DyadicRank.StoredRam.direct_correct
#print axioms DyadicRank.StoredRam.direct_spec
#print axioms DyadicRank.StoredRam.fee_eq
#print axioms DyadicRank.StoredRam.affine
#print axioms DyadicRank.StoredRam.budget_le
#print axioms DyadicRank.StoredRam.incidences_lt
#print axioms DyadicRank.StoredRam.excess_le
#print axioms DyadicRank.StoredRam.rate_bound
#print axioms DyadicRank.StoredRam.ranked
#print axioms DyadicRank.StoredBatch.Packed.stride_eq
#print axioms DyadicRank.StoredBatch.Packed.readback
#print axioms DyadicRank.StoredBatch.Packed.copy_eq
#print axioms DyadicRank.StoredBatch.Packed.load_spec
#print axioms DyadicRank.StoredBatch.Packed.guard_eq
#print axioms DyadicRank.StoredBatch.Packed.peek_spec
#print axioms DyadicRank.StoredBatch.Packed.replace_spec
#print axioms DyadicRank.StoredBatch.affine_eq
#print axioms DyadicRank.StoredBatch.affine
#print axioms DyadicRank.StoredBatch.Packed.fetch_spec
#print axioms DyadicRank.StoredBatch.Packed.rise_spec
#print axioms DyadicRank.StoredBatch.Packed.frame_spec
#print axioms DyadicRank.StoredBatch.Packed.lower_spec
#print axioms DyadicRank.StoredBatch.Packed.execute_eq
#print axioms DyadicRank.StoredBatch.Packed.execute_spec
#print axioms DyadicRank.StoredBatch.of_formula
#print axioms DyadicRank.StoredBatch.ports
#print axioms DyadicRank.StoredBatch.good
#print axioms DyadicRank.StoredBatch.profile_spec
#print axioms DyadicRank.StoredBatch.additive_bound
#print axioms DyadicRank.StoredBatch.rate_bound
#print axioms DyadicRank.StoredBatch.ranked_add
#print axioms DyadicRank.StoredBatch.ranked
#print axioms DyadicRank.StoredBatch.Packed.extra_mono
#print axioms DyadicRank.StoredBatch.Packed.fits
#print axioms DyadicRank.StoredBatch.Packed.compare
#print axioms DyadicRank.StoredBatch.Packed.good
#print axioms DyadicRank.StoredBatch.Packed.overhead_eq
#print axioms DyadicRank.StoredBatch.Packed.profile_spec
#print axioms DyadicRank.StoredBatch.Packed.surcharge_eq
#print axioms DyadicRank.StoredBatch.Packed.price_bound
#print axioms DyadicRank.StoredBatch.Packed.ranked
#print axioms DyadicRank.StoredCut.Can.mono
#print axioms DyadicRank.StoredCut.Can.raise
#print axioms DyadicRank.StoredCut.Can.paid
#print axioms DyadicRank.StoredCut.Can.release
#print axioms DyadicRank.StoredCut.Can.binary
#print axioms DyadicRank.StoredCut.Can.add
#print axioms DyadicRank.StoredCut.Can.mul
#print axioms DyadicRank.StoredCut.input
#print axioms DyadicRank.StoredCut.lit
#print axioms DyadicRank.StoredCut.zero
#print axioms DyadicRank.StoredCut.one
#print axioms DyadicRank.StoredCut.Can.sub
#print axioms DyadicRank.StoredDigit.numeral_eq
#print axioms DyadicRank.StoredDigit.simple
#print axioms DyadicRank.StoredDigit.twice_bound
#print axioms DyadicRank.StoredDigit.bound
#print axioms DyadicRank.StoredCut.total
#print axioms DyadicRank.StoredCut.times
#print axioms DyadicRank.StoredCut.pool
#print axioms DyadicRank.StoredCut.stock
#print axioms DyadicRank.StoredCut.constant
#print axioms DyadicRank.StoredCut.Low.restrict
#print axioms DyadicRank.StoredCut.Low.add
#print axioms DyadicRank.StoredCut.Low.widen
#print axioms DyadicRank.StoredCut.Low.congr
#print axioms DyadicRank.StoredCut.Low.blank
#print axioms DyadicRank.StoredCut.in_total
#print axioms DyadicRank.StoredCut.price_total
#print axioms DyadicRank.StoredCut.price_base
#print axioms DyadicRank.StoredCut.sparse_sum
#print axioms DyadicRank.StoredCut.forward_eq
#print axioms DyadicRank.StoredCut.backward_eq
#print axioms DyadicRank.StoredCut.source_part
#print axioms DyadicRank.StoredCut.target_part
#print axioms DyadicRank.StoredCut.host_low
#print axioms DyadicRank.StoredCut.split_host
#print axioms DyadicRank.StoredCut.split_walk
#print axioms DyadicRank.StoredCut.tail_walk
#print axioms DyadicRank.StoredCut.descend
#print axioms DyadicRank.StoredCut.across
#print axioms DyadicRank.StoredCut.top
#print axioms DyadicRank.StoredCut.rowStock
#print axioms DyadicRank.StoredCut.shoreStock
#print axioms DyadicRank.StoredCut.bothStock
#print axioms DyadicRank.StoredCut.factorPoint
#print axioms DyadicRank.StoredCut.expand
#print axioms DyadicRank.StoredCut.directShore
#print axioms DyadicRank.StoredCut.directDot
#print axioms DyadicRank.StoredCut.directPoint
#print axioms DyadicRank.StoredCut.directStock
#print axioms DyadicRank.StoredCut.directLimit
#print axioms DyadicRank.StoredCut.directRect
#print axioms DyadicRank.StoredCut.expandedLimit
#print axioms DyadicRank.StoredCut.hybrid
#print axioms DyadicRank.StoredCut.assemble
#print axioms DyadicRank.StoredCut.orient
#print axioms DyadicRank.StoredCut.split_rect
#print axioms DyadicRank.StoredCut.tree
#print axioms DyadicRank.StoredCut.widths
#print axioms DyadicRank.StoredCut.bills
#print axioms DyadicRank.StoredCut.spend_bound
#print axioms DyadicRank.StoredCut.volume_le
#print axioms DyadicRank.StoredCut.sizes
#print axioms DyadicRank.StoredCut.load_step
#print axioms DyadicRank.StoredCut.load_le
#print axioms DyadicRank.StoredCut.load_root
#print axioms DyadicRank.StoredCut.grow_mono
#print axioms DyadicRank.StoredCut.grow_start
#print axioms DyadicRank.StoredCut.combine_cost
#print axioms DyadicRank.StoredCut.eliminate
#print axioms DyadicRank.StoredCut.leaf_rect
#print axioms DyadicRank.StoredCut.apply_poly
#print axioms DyadicRank.StoredCut.represent
#print axioms DyadicRank.StoredCut.exists_formula
#print axioms DyadicRank.StoredCut.ready
#print axioms DyadicRank.StoredCut.row_bound
#print axioms DyadicRank.StoredCut.key_bound
#print axioms DyadicRank.StoredCut.program_bound
#print axioms DyadicRank.StoredCut.room_of_volume
#print axioms DyadicRank.StoredCut.room_fast
#print axioms DyadicRank.StoredCut.recover
#print axioms DyadicRank.StoredCut.uniform
#print axioms DyadicRank.StoredCut.fast
#print axioms DyadicRank.StoredCut.large_rank
#print axioms DyadicRank.StoredCut.decide_side
#print axioms DyadicRank.StoredCut.coarse_load
#print axioms DyadicRank.StoredCut.coarse_mass
#print axioms DyadicRank.StoredCut.coarse_profile
#print axioms DyadicRank.StoredCut.bipartite
#print axioms DyadicRank.StoredFast.power
#print axioms DyadicRank.StoredFast.sides
#print axioms DyadicRank.StoredFast.scale
#print axioms DyadicRank.StoredFast.tile
#print axioms DyadicRank.StoredFast.gridPad_dot
#print axioms DyadicRank.StoredFast.gridFill_free
#print axioms DyadicRank.StoredFast.gridPad_free
#print axioms DyadicRank.StoredFast.squarePad_free
#print axioms DyadicRank.StoredFast.weight4_sum
#print axioms DyadicRank.StoredFast.contract4
#print axioms DyadicRank.StoredFast.split4
#print axioms DyadicRank.StoredFast.Ready4.mono
#print axioms DyadicRank.StoredFast.buy4
#print axioms DyadicRank.StoredFast.linear4
#print axioms DyadicRank.StoredFast.buyMix4
#print axioms DyadicRank.StoredFast.buyOutput4
#print axioms DyadicRank.StoredFast.squareFee_step
#print axioms DyadicRank.StoredFast.squareFee_eq
#print axioms DyadicRank.StoredFast.squareFee_le
#print axioms DyadicRank.StoredFast.basis4
#print axioms DyadicRank.StoredFast.buildChild4
#print axioms DyadicRank.StoredFast.build4
#print axioms DyadicRank.StoredFast.square
#print axioms DyadicRank.StoredFast.gridTile
#print axioms DyadicRank.StoredFast.gridSum
#print axioms DyadicRank.StoredFast.gridBlocks
#print axioms DyadicRank.StoredFast.grid
#print axioms DyadicRank.StoredFast.tile_bound
#print axioms DyadicRank.StoredFast.grid_upper
#print axioms DyadicRank.StoredFast.tupleFeatures
#print axioms DyadicRank.StoredFast.stripFeatures
#print axioms DyadicRank.StoredFast.stockFeatures
#print axioms DyadicRank.StoredFast.pairTables
#print axioms DyadicRank.StoredFast.momentGridBound
#print axioms DyadicRank.StoredFast.momentTable
#print axioms DyadicRank.StoredFast.moments
#print axioms DyadicRank.StoredFast.paired_bound
#print axioms DyadicRank.StoredFast.priced
#print axioms DyadicRank.StoredFast.short
#print axioms DyadicRank.StoredFast.rectangle
#print axioms DyadicRank.StoredFast.treeStep
#print axioms DyadicRank.StoredFast.orientation
#print axioms DyadicRank.StoredFast.work_step
#print axioms DyadicRank.StoredFast.fieldScan_spec
#print axioms DyadicRank.StoredFast.integerCut_rat
#print axioms DyadicRank.StoredFast.integerCut_entry
#print axioms DyadicRank.StoredFast.field_low
#print axioms DyadicRank.StoredFast.visit
#print axioms DyadicRank.StoredFast.row_room
#print axioms DyadicRank.StoredFast.root_bound
#print axioms DyadicRank.StoredFast.code_bound
#print axioms DyadicRank.StoredFast.literal_correct
#print axioms DyadicRank.StoredFast.good_literal
#print axioms DyadicRank.StoredFast.represent
#print axioms DyadicRank.StoredFast.selected
#print axioms DyadicRank.StoredFast.odd_pos
#print axioms DyadicRank.StoredFast.odd_bits_le
#print axioms DyadicRank.StoredFast.odd_fit
#print axioms DyadicRank.StoredFast.odd_screen
#print axioms DyadicRank.StoredFast.readyAt
#print axioms DyadicRank.StoredFast.profile_spec
#print axioms DyadicRank.StoredFast.affine_eq
#print axioms DyadicRank.StoredFast.price_eq
#print axioms DyadicRank.StoredFast.price_bound
#print axioms DyadicRank.StoredFast.ranked
#print axioms DyadicRank.StoredFast.directFixed_le
#print axioms DyadicRank.StoredFast.direct
#print axioms DyadicRank.StoredFast.output_spec
#print axioms DyadicRank.StoredFast.write_spec
#print axioms DyadicRank.StoredPivot.sample_eq
#print axioms DyadicRank.StoredPivot.update_eq
#print axioms DyadicRank.StoredPivot.clear_column
#print axioms DyadicRank.StoredPivot.scan_spec
#print axioms DyadicRank.StoredPivot.missing
#print axioms DyadicRank.StoredPivot.run_spec
#print axioms DyadicRank.StoredPivot.keep_spec
#print axioms DyadicRank.StoredPivot.join_space
#print axioms DyadicRank.StoredPivot.tree_spec
#print axioms DyadicRank.StoredPivot.value_correct
#print axioms DyadicRank.StoredPivot.value_residual
#print axioms DyadicRank.StoredPivot.correct_step
#print axioms DyadicRank.StoredPivot.replay_spec
#print axioms DyadicRank.StoredPivot.interpolate_spec
#print axioms DyadicRank.StoredPivot.ordered
#print axioms DyadicRank.StoredPivot.order_length
#print axioms DyadicRank.StoredPivot.factor
#print axioms DyadicRank.StoredPivot.modular_rank
#print axioms DyadicRank.StoredPivot.strip_spec
#print axioms DyadicRank.StoredPivot.field_low
#print axioms DyadicRank.StoredPivot.hit_mass
#print axioms DyadicRank.StoredPivot.scan_bound
#print axioms DyadicRank.StoredPivot.batch_bound
#print axioms DyadicRank.StoredPivot.room_split
#print axioms DyadicRank.StoredPivot.tree_bound
#print axioms DyadicRank.StoredPivot.total_bound
#print axioms DyadicRank.StoredPivot.cut_bound
#print axioms DyadicRank.StoredPivot.host_bound
#print axioms DyadicRank.StoredPivot.quota_bound
#print axioms DyadicRank.StoredPivot.rounds_bound
#print axioms DyadicRank.StoredSynth.primal
#print axioms DyadicRank.StoredSynth.sample_spec
#print axioms DyadicRank.StoredSynth.same
#print axioms DyadicRank.StoredSynth.emitTo_eq
#print axioms DyadicRank.StoredSynth.scratch
#print axioms DyadicRank.StoredSynth.target_eq
#print axioms DyadicRank.StoredSynth.target_size
#print axioms DyadicRank.StoredSynth.target_simple
#print axioms DyadicRank.StoredSynth.baseline_eq
#print axioms DyadicRank.StoredSynth.baseline_spec
#print axioms DyadicRank.StoredSynth.mem_sites
#print axioms DyadicRank.StoredSynth.sites_length
#print axioms DyadicRank.StoredSynth.assignments_length
#print axioms DyadicRank.StoredSynth.covered
#print axioms DyadicRank.StoredSynth.mem_points
#print axioms DyadicRank.StoredSynth.registers_mem
#print axioms DyadicRank.StoredSynth.gates_mem
#print axioms DyadicRank.StoredSynth.alphabet_mem
#print axioms DyadicRank.StoredSynth.alphabet_length
#print axioms DyadicRank.StoredSynth.probe_some
#print axioms DyadicRank.StoredSynth.probe_none
#print axioms DyadicRank.StoredSynth.probe_bound
#print axioms DyadicRank.StoredSynth.words_some
#print axioms DyadicRank.StoredSynth.words_none
#print axioms DyadicRank.StoredSynth.words_bound
#print axioms DyadicRank.StoredSynth.table_length
#print axioms DyadicRank.StoredSynth.accepts_iff
#print axioms DyadicRank.StoredSynth.round_some
#print axioms DyadicRank.StoredSynth.round_hit
#print axioms DyadicRank.StoredSynth.round_bound
#print axioms DyadicRank.StoredSynth.search_some
#print axioms DyadicRank.StoredSynth.search_hit
#print axioms DyadicRank.StoredSynth.stable
#print axioms DyadicRank.StoredSynth.search_bound
#print axioms DyadicRank.StoredSynth.witness
#print axioms DyadicRank.StoredSynth.won
#print axioms DyadicRank.StoredSynth.least
#print axioms DyadicRank.StoredSynth.generate_spec
#print axioms DyadicRank.StoredSynth.ready
#print axioms DyadicRank.StoredSynth.mult_pos
#print axioms DyadicRank.StoredSynth.pair_factor
#print axioms DyadicRank.StoredSynth.pairs_fit
#print axioms DyadicRank.StoredSynth.bypass
#print axioms DyadicRank.StoredSynth.limited_eq
#print axioms DyadicRank.StoredSynth.dispatch_ready
#print axioms DyadicRank.StoredSynth.no_search
#print axioms DyadicRank.StoredStage.extend
#print axioms DyadicRank.StoredStage.stream_spec
#print axioms DyadicRank.StoredStage.stage_spec
#print axioms DyadicRank.StoredStage.saved_eq
#print axioms DyadicRank.StoredStage.compare
#print axioms DyadicRank.StoredFile.read_eq
#print axioms DyadicRank.StoredFile.put_spec
#print axioms DyadicRank.StoredFile.init_spec
#print axioms DyadicRank.StoredFile.issue_spec
#print axioms DyadicRank.StoredFile.fetch_spec
#print axioms DyadicRank.StoredFile.rise_spec
#print axioms DyadicRank.StoredFile.inc_spec
#print axioms DyadicRank.StoredFile.propagate_spec
#print axioms DyadicRank.StoredFile.pop_spec
#print axioms DyadicRank.StoredFile.lower_spec
#print axioms DyadicRank.StoredFile.execute_eq
#print axioms DyadicRank.StoredStage.execute_eq
#print axioms DyadicRank.StoredFile.port_mono
#print axioms DyadicRank.StoredFile.fits
#print axioms DyadicRank.StoredFile.compare
#print axioms DyadicRank.StoredFile.good_literal
#print axioms DyadicRank.StoredStage.feed_eq
#print axioms DyadicRank.StoredStage.good_literal
#print axioms DyadicRank.StoredBias.invert_spec
#print axioms DyadicRank.StoredBias.encode_spec
#print axioms DyadicRank.StoredBias.width
#print axioms DyadicRank.StoredBias.slot_spec
#print axioms DyadicRank.StoredBias.seal_spec
#print axioms DyadicRank.StoredBias.collect_spec
#print axioms DyadicRank.StoredBias.row_lt
#print axioms DyadicRank.StoredBias.lower_eq
#print axioms DyadicRank.StoredBias.middle_lt
#print axioms DyadicRank.StoredBias.lane_spec
#print axioms DyadicRank.StoredBias.index_pos
#print axioms DyadicRank.StoredBias.parts_spec
#print axioms DyadicRank.StoredBias.parts_lt
#print axioms DyadicRank.StoredBias.locate_fee
#print axioms DyadicRank.StoredBias.locate_number
#print axioms DyadicRank.StoredBias.store_spec
#print axioms DyadicRank.StoredBias.deliver_spec
#print axioms DyadicRank.StoredBias.odd_spec
#print axioms DyadicRank.StoredFile.add_ports
#print axioms DyadicRank.StoredFile.price_bound
#print axioms DyadicRank.StoredBias.write_spec
#print axioms DyadicRank.StoredStage.write_spec
#print axioms DyadicRank.StoredSynth.write_spec
#print axioms DyadicRank.StoredSynth.survey_bound
#print axioms DyadicRank.StoredSynth.prepare_bound
#print axioms DyadicRank.StoredSynth.trials_mono
#print axioms DyadicRank.StoredSynth.tests_zero
#print axioms DyadicRank.StoredSynth.test_bound
#print axioms DyadicRank.StoredSynth.tests_bound
#print axioms DyadicRank.StoredBias.row_lane
#print axioms DyadicRank.StoredBias.number_locate
#print axioms DyadicRank.StoredBias.label_eq
#print axioms DyadicRank.StoredBias.flatten_eq
#print axioms DyadicRank.StoredBias.offset_eq
#print axioms DyadicRank.StoredBias.read_eq
#print axioms DyadicRank.StoredSynth.visits_zero
#print axioms DyadicRank.StoredSynth.visits_bound
#print axioms DyadicRank.StoredSynth.run_spec
#print axioms DyadicRank.StoredBind.index_le
#print axioms DyadicRank.StoredBind.ascending
#print axioms DyadicRank.StoredBind.listed
#print axioms DyadicRank.StoredBind.mass_eq
#print axioms DyadicRank.StoredBind.separated
#print axioms DyadicRank.StoredBind.stacked_sizes
#print axioms DyadicRank.StoredBind.room
#print axioms DyadicRank.StoredBind.simple_cons
#print axioms DyadicRank.StoredBind.body_spec
#print axioms DyadicRank.StoredBind.body_run
#print axioms DyadicRank.StoredBind.fill_spec
#print axioms DyadicRank.StoredBind.fill_run
#print axioms DyadicRank.StoredBind.program_eq
#print axioms DyadicRank.StoredBind.program_spec
#print axioms DyadicRank.StoredQuot.cache_hit
#print axioms DyadicRank.StoredQuot.index_eq
#print axioms DyadicRank.StoredQuot.labels_eq
#print axioms DyadicRank.StoredQuot.stable
#print axioms DyadicRank.StoredQuot.reps_spec
#print axioms DyadicRank.StoredQuot.restrict_spec
#print axioms DyadicRank.StoredQuot.restrict_length
#print axioms DyadicRank.StoredQuot.turn_set
#print axioms DyadicRank.StoredQuot.count_eq
#print axioms DyadicRank.StoredQuot.count_le
#print axioms DyadicRank.StoredQuot.incoming
#print axioms DyadicRank.StoredQuot.expansion
#print axioms DyadicRank.StoredQuot.bucket_spec'
#print axioms DyadicRank.StoredQuot.touch
#print axioms DyadicRank.StoredQuot.back_spec
#print axioms DyadicRank.StoredQuot.record_mass
#print axioms DyadicRank.StoredQuot.group_mass
#print axioms DyadicRank.StoredQuot.payload_mass
#print axioms DyadicRank.StoredQuot.common
#print axioms DyadicRank.StoredQuot.transport
#print axioms DyadicRank.StoredQuot.empty_middle
#print axioms DyadicRank.StoredQuot.regroup
#print axioms DyadicRank.StoredQuot.subtract_diagonal
#print axioms DyadicRank.StoredQuot.bins_spec
#print axioms DyadicRank.StoredQuot.sums_simple
#print axioms DyadicRank.StoredQuot.row_value
#print axioms DyadicRank.StoredQuot.row_size
#print axioms DyadicRank.StoredQuot.sums_size
#print axioms DyadicRank.StoredQuot.piece_value
#print axioms DyadicRank.StoredQuot.piece_spec
#print axioms DyadicRank.StoredQuot.reduce_rows
#print axioms DyadicRank.StoredQuot.jobs_size
#print axioms DyadicRank.StoredQuot.diagonal_size
#print axioms DyadicRank.StoredQuot.main_size
#print axioms DyadicRank.StoredCover.group_indexed
#print axioms DyadicRank.StoredCover.mem_group
#print axioms DyadicRank.StoredCover.group_nodup
#print axioms DyadicRank.StoredCover.mem_common
#print axioms DyadicRank.StoredCover.bucket_spec'
#print axioms DyadicRank.StoredCover.touch
#print axioms DyadicRank.StoredQuot.jobs_value
#print axioms DyadicRank.StoredQuot.main_value
#print axioms DyadicRank.StoredQuot.generate_eq
#print axioms DyadicRank.StoredQuot.simple
#print axioms DyadicRank.StoredQuot.generate_spec
#print axioms DyadicRank.StoredQuot.fit
#print axioms DyadicRank.StoredCover.total
#print axioms DyadicRank.StoredCover.dense
#print axioms DyadicRank.StoredCover.direct_row_spec
#print axioms DyadicRank.StoredCover.direct_spec
#print axioms DyadicRank.StoredCover.direct_value
#print axioms DyadicRank.StoredCover.reflexive
#print axioms DyadicRank.StoredCover.row
#print axioms DyadicRank.StoredCover.column
#print axioms DyadicRank.StoredCover.inside
#print axioms DyadicRank.StoredCover.outside
#print axioms DyadicRank.StoredCover.separate_cell
#print axioms DyadicRank.StoredCover.indirect_value
#print axioms DyadicRank.StoredCover.absent
#print axioms DyadicRank.StoredCover.choice_value
#print axioms DyadicRank.StoredCover.choice_spec
#print axioms DyadicRank.StoredCover.group_mass
#print axioms DyadicRank.StoredCover.payload_mass
#print axioms DyadicRank.StoredCover.valid
#print axioms DyadicRank.StoredCover.jobs_value
#print axioms DyadicRank.StoredCover.generate_eq
#print axioms DyadicRank.StoredCover.jobs_size
#print axioms DyadicRank.StoredCover.body_spec
#print axioms DyadicRank.StoredCover.generate_spec
#print axioms DyadicRank.StoredQuot.meter_eq
#print axioms DyadicRank.StoredQuot.cube
#print axioms DyadicRank.StoredQuot.volume_le
#print axioms DyadicRank.StoredQuot.over_spec
#print axioms DyadicRank.StoredQuot.attempt_eq
#print axioms DyadicRank.StoredQuot.restrict_bound
#print axioms DyadicRank.StoredQuot.check_bound
#print axioms DyadicRank.StoredQuot.bin_bound
#print axioms DyadicRank.StoredQuot.emit_bound
#print axioms DyadicRank.StoredQuot.setup_bound
#print axioms DyadicRank.StoredQuot.within
#print axioms DyadicRank.StoredQuot.by_walks
#print axioms DyadicRank.StoredQuot.admitted
#print axioms DyadicRank.StoredQuot.ready
#print axioms DyadicRank.StoredSource.expand_end
#print axioms DyadicRank.StoredSource.expand_gate
#print axioms DyadicRank.StoredSource.put_eq
#print axioms DyadicRank.StoredSource.get_eq_word
#print axioms DyadicRank.StoredSource.push_spec
#print axioms DyadicRank.StoredSource.save_spec
#print axioms DyadicRank.StoredSource.scan_spec
#print axioms DyadicRank.StoredSource.stage_spec
#print axioms DyadicRank.StoredSource.execute_eq
#print axioms DyadicRank.StoredSource.fits
#print axioms DyadicRank.StoredSource.feed_eq
#print axioms DyadicRank.StoredSource.good_literal
#print axioms DyadicRank.StoredSource.add_source
#print axioms DyadicRank.StoredSource.write_spec
#print axioms DyadicRank.StoredOnce.stage_eq
#print axioms DyadicRank.StoredOnce.execute_eq
#print axioms DyadicRank.StoredOnce.saved
#print axioms DyadicRank.StoredOnce.fits
#print axioms DyadicRank.StoredOnce.three_fits
#print axioms DyadicRank.StoredOnce.prepare_spec
#print axioms DyadicRank.StoredOnce.feed_eq
#print axioms DyadicRank.StoredOnce.good_literal
#print axioms DyadicRank.StoredOnce.deliver_spec
#print axioms DyadicRank.StoredOnce.write_spec
#print axioms DyadicRank.StoredQuot.refused
#print axioms DyadicRank.StoredQuot.run_spec
#print axioms DyadicRank.StoredCover.select_eq
#print axioms DyadicRank.StoredCover.miss
#print axioms DyadicRank.StoredCover.fits
#print axioms DyadicRank.StoredQuot.sparse_side
#print axioms DyadicRank.StoredQuot.local_products
#print axioms DyadicRank.StoredQuot.one_class
#print axioms DyadicRank.StoredQuot.disjoint_bound
#print axioms DyadicRank.StoredQuot.across_bound
#print axioms DyadicRank.StoredQuot.separation
#print axioms DyadicRank.StoredQuot.complete_rank
#print axioms DyadicRank.StoredQuot.complete_bounded
#print axioms DyadicRank.StoredQuot.complete_count
#print axioms DyadicRank.StoredQuot.gap
#print axioms DyadicRank.StoredQuot.complete_miss
#print axioms DyadicRank.StoredCover.ready
#print axioms DyadicRank.StoredCover.within
#print axioms DyadicRank.StoredCover.complete_le
#print axioms DyadicRank.StoredCover.rescue
#print axioms DyadicRank.StoredCover.entries
#print axioms DyadicRank.StoredCover.emit_bound
#print axioms DyadicRank.StoredCover.second_bound
#print axioms DyadicRank.StoredCover.setup_bound
#print axioms DyadicRank.StoredCover.hit_spec
#print axioms DyadicRank.StoredCover.rank_spec
#print axioms DyadicRank.StoredCover.counts
#print axioms DyadicRank.StoredCover.search_bound
#print axioms DyadicRank.StoredOrder.arc
#print axioms DyadicRank.StoredOrder.loopless
#print axioms DyadicRank.StoredOrder.ordered_cuts
#print axioms DyadicRank.StoredOrder.ordered_bound
#print axioms DyadicRank.StoredOrder.rank_one
#print axioms DyadicRank.StoredOrder.strict_rule
#print axioms DyadicRank.StoredOrder.closed_rule
#print axioms DyadicRank.StoredOrder.Rule.row_le
#print axioms DyadicRank.StoredOrder.Rule.col_le
#print axioms DyadicRank.StoredOrder.Rule.fixed
#print axioms DyadicRank.StoredOrder.Rule.total
#print axioms DyadicRank.StoredOrder.slice_card
#print axioms DyadicRank.StoredOrder.slice_range
#print axioms DyadicRank.StoredOrder.Rule.cubic
#print axioms DyadicRank.StoredOrder.both_counts
#print axioms DyadicRank.StoredOrder.entries_le
#print axioms DyadicRank.StoredOrder.quota_le
#print axioms DyadicRank.StoredOrder.both_miss
#print axioms DyadicRank.StoredOrder.obstruction
#print axioms DyadicRank.StoredChain.Law.missing
#print axioms DyadicRank.StoredChain.Law.inside
#print axioms DyadicRank.StoredChain.Law.interval
#print axioms DyadicRank.StoredChain.difference
#print axioms DyadicRank.StoredChain.arcs
#print axioms DyadicRank.StoredChain.ordered
#print axioms DyadicRank.StoredChain.tournament_law
#print axioms DyadicRank.StoredChain.Peels.mem
#print axioms DyadicRank.StoredChain.Peels.degree_eq
#print axioms DyadicRank.StoredChain.degree_drop
#print axioms DyadicRank.StoredChain.peel_max
#print axioms DyadicRank.StoredChain.extend_row
#print axioms DyadicRank.StoredChain.law_of_peels
#print axioms DyadicRank.StoredChain.degree_fit
#print axioms DyadicRank.StoredChain.census_hit
#print axioms DyadicRank.StoredChain.census_eq
#print axioms DyadicRank.StoredChain.champion_spec
#print axioms DyadicRank.StoredChain.matches_iff
#print axioms DyadicRank.StoredChain.inspect_sound
#print axioms DyadicRank.StoredChain.inspect_complete
#print axioms DyadicRank.StoredChain.test_iff
#print axioms DyadicRank.StoredChain.scanFee_eq
#print axioms DyadicRank.StoredChain.test_bound
#print axioms DyadicRank.StoredChain.rows_root
#print axioms DyadicRank.StoredChain.rows_child
#print axioms DyadicRank.StoredChain.fold_value
#print axioms DyadicRank.StoredChain.branch_weight
#print axioms DyadicRank.StoredChain.branch_simple
#print axioms DyadicRank.StoredChain.rows_spec
#print axioms DyadicRank.StoredChain.fold_spec
#print axioms DyadicRank.StoredChain.at_cell
#print axioms DyadicRank.StoredChain.head_spec
#print axioms DyadicRank.StoredChain.table_simple
#print axioms DyadicRank.StoredChain.diff_value
#print axioms DyadicRank.StoredChain.middle_value
#print axioms DyadicRank.StoredChain.pair_value
#print axioms DyadicRank.StoredChain.body_value
#print axioms DyadicRank.StoredChain.generate_eq
#print axioms DyadicRank.StoredChain.pair_spec
#print axioms DyadicRank.StoredChain.body_simple
#print axioms DyadicRank.StoredChain.line_size
#print axioms DyadicRank.StoredChain.body_size
#print axioms DyadicRank.StoredChain.collect_le
#print axioms DyadicRank.StoredChain.segment_le
#print axioms DyadicRank.StoredChain.side_le
#print axioms DyadicRank.StoredChain.table_size
#print axioms DyadicRank.StoredChain.generate_spec
#print axioms DyadicRank.StoredChain.fit
#print axioms DyadicRank.StoredChain.ready
#print axioms DyadicRank.StoredChain.miss
#print axioms DyadicRank.StoredChain.Gap.arc
#print axioms DyadicRank.StoredChain.Gap.loopless
#print axioms DyadicRank.StoredChain.Gap.rejects
#print axioms DyadicRank.StoredChain.Gap.ordered_cuts
#print axioms DyadicRank.StoredChain.Gap.ordered_bound
#print axioms DyadicRank.StoredChain.Gap.rank_one
#print axioms DyadicRank.StoredChain.Gap.strict_rule
#print axioms DyadicRank.StoredChain.Gap.closed_rule
#print axioms DyadicRank.StoredChain.Gap.Rule.row_le
#print axioms DyadicRank.StoredChain.Gap.Rule.col_le
#print axioms DyadicRank.StoredChain.Gap.Rule.fixed
#print axioms DyadicRank.StoredChain.Gap.Rule.total
#print axioms DyadicRank.StoredChain.Gap.Rule.cubic
#print axioms DyadicRank.StoredChain.Gap.load_floor
#print axioms DyadicRank.StoredChain.Gap.entries_le
#print axioms DyadicRank.StoredChain.Gap.quota_le
#print axioms DyadicRank.StoredChain.Gap.quota_lt
#print axioms DyadicRank.StoredChain.Gap.pair_floor
#print axioms DyadicRank.StoredChain.Gap.outer_card
#print axioms DyadicRank.StoredChain.Gap.outer_paths
#print axioms DyadicRank.StoredChain.Gap.walk_floor
#print axioms DyadicRank.StoredChain.Gap.obstruction
#print axioms DyadicRank.StoredChain.Gap.dispatch_miss
#print axioms DyadicRank.StoredChain.emit_bound
#print axioms DyadicRank.StoredChain.setup_bound
#print axioms DyadicRank.StoredChain.counts
#print axioms DyadicRank.StoredChain.search_bound
#print axioms DyadicRank.StoredChain.rescue
#print axioms DyadicRank.StoredChain.triple_miss
#print axioms DyadicRank.StoredTraffic.pack_spec
#print axioms DyadicRank.StoredTraffic.reduce_eq
#print axioms DyadicRank.StoredTraffic.load_eq
#print axioms DyadicRank.StoredTraffic.feed_eq
#print axioms DyadicRank.StoredTraffic.good_literal
#print axioms DyadicRank.StoredTraffic.add_input
#print axioms DyadicRank.StoredTraffic.write_spec
#print axioms DyadicRank.StoredTraffic.subtotal_next
#print axioms DyadicRank.StoredTraffic.subtotal_full
#print axioms DyadicRank.StoredTraffic.walk_spec
#print axioms DyadicRank.StoredTraffic.full
#print axioms DyadicRank.StoredTraffic.adjust_charge
#print axioms DyadicRank.StoredTraffic.bill_update
#print axioms DyadicRank.StoredTraffic.tally
#print axioms DyadicRank.StoredTraffic.begin_spec
#print axioms DyadicRank.StoredTraffic.step_spec
#print axioms DyadicRank.StoredTraffic.scan_spec
#print axioms DyadicRank.StoredTraffic.sweep_spec
#print axioms DyadicRank.StoredTraffic.observe_eq
#print axioms DyadicRank.StoredTraffic.card
#print axioms DyadicRank.StoredTraffic.finish_spec
#print axioms DyadicRank.StoredTraffic.replace
#print axioms DyadicRank.StoredTraffic.collect_spec
#print axioms DyadicRank.StoredTraffic.odd_spec
#print axioms DyadicRank.StoredTraffic.packed_spec
#print axioms DyadicRank.StoredTraffic.full_source
#print axioms DyadicRank.StoredTraffic.changing_good
#print axioms DyadicRank.StoredTraffic.vary_spec
#print axioms DyadicRank.StoredChain.add_setup
#print axioms DyadicRank.StoredChain.hit_spec
#print axioms DyadicRank.StoredChain.rank_spec
#print axioms DyadicRank.StoredNumber.card
#print axioms DyadicRank.StoredNumber.unplace_place
#print axioms DyadicRank.StoredNumber.place_unplace
#print axioms DyadicRank.StoredNumber.answer
#print axioms DyadicRank.StoredNumber.fits
#print axioms DyadicRank.StoredNumber.base_lt
#print axioms DyadicRank.StoredNumber.label_eq
#print axioms DyadicRank.StoredNumber.index_eq
#print axioms DyadicRank.StoredNumber.word_val
#print axioms DyadicRank.StoredNumber.cut_eq
#print axioms DyadicRank.StoredNumber.test
#print axioms DyadicRank.StoredNumber.low
#print axioms DyadicRank.StoredNumber.offset_lt
#print axioms DyadicRank.StoredNumber.back_eq
#print axioms DyadicRank.StoredNumber.at_perm
#print axioms DyadicRank.StoredNumber.back_perm
#print axioms DyadicRank.StoredNumber.address_eq
#print axioms DyadicRank.StoredNumber.resolve_eq
#print axioms DyadicRank.StoredNumber.roundtrip
#print axioms DyadicRank.StoredNumber.length
#print axioms DyadicRank.StoredNumber.simple
#print axioms DyadicRank.StoredNumber.at_move
#print axioms DyadicRank.StoredNumber.store_move
#print axioms DyadicRank.StoredNumber.run_eq
#print axioms DyadicRank.StoredNumber.unit_eq
#print axioms DyadicRank.StoredNumber.adjoint_eq
#print axioms DyadicRank.StoredNumber.encode_eq
#print axioms DyadicRank.StoredNumber.save_eq
#print axioms DyadicRank.StoredNumber.prepare_spec
#print axioms DyadicRank.StoredNumber.hot_eq
#print axioms DyadicRank.StoredNumber.hot_perm
#print axioms DyadicRank.StoredNumber.init_eq
#print axioms DyadicRank.StoredNumber.reset_eq
#print axioms DyadicRank.StoredNumber.read_eq
#print axioms DyadicRank.StoredNumber.execute_eq
#print axioms DyadicRank.StoredNumber.move_regs
#print axioms DyadicRank.StoredPhysical.play_spec
#print axioms DyadicRank.StoredPhysical.sweep_spec
#print axioms DyadicRank.StoredPhysical.rates
#print axioms DyadicRank.StoredPhysical.once
#print axioms DyadicRank.StoredPhysical.load_spec
#print axioms DyadicRank.StoredPhysical.input_eq
#print axioms DyadicRank.StoredPhysical.input_fee
#print axioms DyadicRank.StoredPhysical.good
#print axioms DyadicRank.StoredPhysical.split_cost
#print axioms DyadicRank.StoredPhysical.budget
#print axioms DyadicRank.StoredPhysical.prepare_spec
#print axioms DyadicRank.StoredPhysical.changing_good
#print axioms DyadicRank.StoredPhysical.deliver
#print axioms DyadicRank.StoredPhysical.append_fee
#print axioms DyadicRank.StoredPhysical.append_reply
#print axioms DyadicRank.StoredPhysical.shared_spec
#print axioms DyadicRank.StoredPhysical.hit_spec
#print axioms DyadicRank.StoredPhysical.rank_spec
#print axioms DyadicRank.StoredBuild.Block.atom_cost
#print axioms DyadicRank.StoredBuild.Block.positive
#print axioms DyadicRank.StoredBuild.direct_limit
#print axioms DyadicRank.StoredBuild.tuple_limit
#print axioms DyadicRank.StoredBuild.digit_size
#print axioms DyadicRank.StoredBuild.factors_spec
#print axioms DyadicRank.StoredBuild.factors_eq
#print axioms DyadicRank.StoredBuild.tuples_sum
#print axioms DyadicRank.StoredBuild.tuples_length
#print axioms DyadicRank.StoredBuild.Block.move_simple
#print axioms DyadicRank.StoredBuild.Block.outside
#print axioms DyadicRank.StoredBuild.Block.restrict_store
#print axioms DyadicRank.StoredBuild.Block.run_move
#print axioms DyadicRank.StoredBuild.pick_spec
#print axioms DyadicRank.StoredBuild.picked
#print axioms DyadicRank.StoredBuild.project_order
#print axioms DyadicRank.StoredBuild.project_spec
#print axioms DyadicRank.StoredBuild.sent
#print axioms DyadicRank.StoredBuild.sieveSum_eval
#print axioms DyadicRank.StoredBuild.sieve_merge
#print axioms DyadicRank.StoredBuild.sieve_eval
#print axioms DyadicRank.StoredBuild.vertex_sum
#print axioms DyadicRank.StoredBuild.bank_at
#print axioms DyadicRank.StoredBuild.Block.shift_injective
#print axioms DyadicRank.StoredBuild.Block.shift_first
#print axioms DyadicRank.StoredBuild.Block.shift_avoids
#print axioms DyadicRank.StoredBuild.prepare_bound
#print axioms DyadicRank.StoredBuild.screen_eq
#print axioms DyadicRank.StoredBuild.row_eq
#print axioms DyadicRank.StoredBuild.sieveSum_spec
#print axioms DyadicRank.StoredBuild.sieve_spec
#print axioms DyadicRank.StoredBuild.project_eq
#print axioms DyadicRank.StoredBuild.out_eq
#print axioms DyadicRank.StoredBuild.in_eq
#print axioms DyadicRank.StoredBuild.part_spec
#print axioms DyadicRank.StoredBuild.bank_simple
#print axioms DyadicRank.StoredBuild.bank_side
#print axioms DyadicRank.StoredBuild.bank_size
#print axioms DyadicRank.StoredBuild.Block.local_spec
#print axioms DyadicRank.StoredBuild.Block.local_run
#print axioms DyadicRank.StoredBuild.addAll_eq
#print axioms DyadicRank.StoredBuild.mulAll_eq
#print axioms DyadicRank.StoredBuild.collect_small
#print axioms DyadicRank.StoredBuild.addAll_small
#print axioms DyadicRank.StoredBuild.mulAll_small
#print axioms DyadicRank.StoredBuild.Small.times
#print axioms DyadicRank.StoredBuild.sieve_literal
#print axioms DyadicRank.StoredBuild.sieve_bound
#print axioms DyadicRank.StoredBuild.Block.emit_spec
#print axioms DyadicRank.StoredBuild.Block.emit_run
#print axioms DyadicRank.StoredBuild.leaf_small
#print axioms DyadicRank.StoredBuild.expand_small
#print axioms DyadicRank.StoredBuild.direct_small
#print axioms DyadicRank.StoredBuild.exchange
#print axioms DyadicRank.StoredBuild.body_eq
#print axioms DyadicRank.StoredBuild.Block.program_eq
#print axioms DyadicRank.StoredBuild.Block.program_spec
#print axioms DyadicRank.StoredBuild.rectangle_eq
#print axioms DyadicRank.StoredBuild.body_spec
#print axioms DyadicRank.StoredBuild.rectangle_spec
#print axioms DyadicRank.StoredBuild.read_append
#print axioms DyadicRank.StoredBuild.Fits.append
#print axioms DyadicRank.StoredBuild.Stock.child_ok
#print axioms DyadicRank.StoredBuild.cross_spec
#print axioms DyadicRank.StoredBuild.split_walk
#print axioms DyadicRank.StoredBuild.tail_walk
#print axioms DyadicRank.StoredBuild.Accurate.project_in
#print axioms DyadicRank.StoredBuild.Outside.descend
#print axioms DyadicRank.StoredBuild.Outside.across
#print axioms DyadicRank.StoredBuild.incoming_eq
#print axioms DyadicRank.StoredBuild.outgoing_eq
#print axioms DyadicRank.StoredBuild.lower_eq
#print axioms DyadicRank.StoredBuild.across_eq
#print axioms DyadicRank.StoredBuild.cross_eq
#print axioms DyadicRank.StoredBuild.pairs_eq
#print axioms DyadicRank.StoredBuild.tree_spec
#print axioms DyadicRank.StoredBuild.tree_eq
#print axioms DyadicRank.StoredBuild.rank_independent
#print axioms DyadicRank.StoredBuild.literal
#print axioms DyadicRank.StoredBuild.build_spec
#print axioms DyadicRank.StoredBuild.limit_eq
#print axioms DyadicRank.StoredBuild.rows_le
#print axioms DyadicRank.StoredBuild.local_bound
#print axioms DyadicRank.StoredBuild.cost_bound
#print axioms DyadicRank.StoredBuild.local_ready
#print axioms DyadicRank.StoredBuild.ready
#print axioms DyadicRank.StoredBuild.compileCuts_eq
#print axioms DyadicRank.StoredBuild.cached_eq
#print axioms DyadicRank.StoredBuild.emissions_bound
#print axioms DyadicRank.StoredBuild.rescan_eq
#print axioms DyadicRank.StoredBuild.scheduled
#print axioms DyadicRank.StoredBuild.Scheduled.affine
#print axioms DyadicRank.StoredBuild.width_le
#print axioms DyadicRank.StoredBuild.visits_bound
#print axioms DyadicRank.StoredBuild.delivery_spec
#print axioms DyadicRank.StoredBuild.visits_root
#print axioms DyadicRank.StoredBuild.inspections_bound
#print axioms DyadicRank.StoredBuild.rankLoss_power
#print axioms DyadicRank.StoredBuild.rankLoss_one
#print axioms DyadicRank.StoredBuild.budget_rank
#print axioms DyadicRank.StoredBuild.budget_one
#print axioms DyadicRank.StoredBuild.budget_threshold
#print axioms DyadicRank.StoredBuild.scaled_limit
#print axioms DyadicRank.StoredBuild.rank_one_limit
#print axioms DyadicRank.StoredBuild.bill_bound
#print axioms DyadicRank.StoredBuild.budget_dense
#print axioms DyadicRank.StoredBuild.budget_direct
#print axioms DyadicRank.StoredBuild.budget_large_rank
#print axioms DyadicRank.StoredBuild.quota_ready
#print axioms DyadicRank.StoredBuild.rank_ready
#print axioms DyadicRank.StoredBuild.rank_one_ready
#print axioms DyadicRank.StoredBuild.admit_mass
#print axioms DyadicRank.StoredBuild.admit_rank
#print axioms DyadicRank.StoredBuild.admit_one
#print axioms DyadicRank.StoredBuild.scaled_delivery
#print axioms DyadicRank.StoredBuild.rank_one_delivery
#print axioms DyadicRank.StoredBuild.reverse_arc
#print axioms DyadicRank.StoredBuild.reverse_arc_delivery
#print axioms DyadicRank.StoredBuild.serve_spec
#print axioms DyadicRank.StoredBuild.gap_depth
#print axioms DyadicRank.StoredBuild.gap_step
#print axioms DyadicRank.StoredBuild.gap_cutoff
#print axioms DyadicRank.StoredBuild.same_limit
#print axioms DyadicRank.StoredBuild.coefficient_mono
#print axioms DyadicRank.StoredBuild.search_cap
#print axioms DyadicRank.StoredBuild.gap_width
#print axioms DyadicRank.StoredBuild.gap_coefficient
#print axioms DyadicRank.StoredBuild.gap_signed
#print axioms DyadicRank.StoredBuild.join_spec
#print axioms DyadicRank.StoredBuild.restart
#print axioms DyadicRank.StoredBuild.freeRows_length
#print axioms DyadicRank.StoredBuild.sieve_congr
#print axioms DyadicRank.StoredBuild.sole
#print axioms DyadicRank.StoredBuild.correction_eq
#print axioms DyadicRank.StoredBuild.join_eq
#print axioms DyadicRank.StoredBuild.short_scale
#print axioms DyadicRank.StoredBuild.short_spend
#print axioms DyadicRank.StoredBuild.short_tree
#print axioms DyadicRank.StoredBuild.correction_spec
#print axioms DyadicRank.StoredBuild.free_rows
#print axioms DyadicRank.StoredBuild.free_eq
#print axioms DyadicRank.StoredBuild.reduce_free
#print axioms DyadicRank.StoredBuild.complete_spec
#print axioms DyadicRank.StoredBuild.cheaper
#print axioms DyadicRank.StoredBuild.fee_limit
#print axioms DyadicRank.StoredPad.old_injective
#print axioms DyadicRank.StoredPad.extra_injective
#print axioms DyadicRank.StoredPad.old_ne_extra
#print axioms DyadicRank.StoredPad.cases_vertex
#print axioms DyadicRank.StoredPad.sum_sides
#print axioms DyadicRank.StoredPad.old_row
#print axioms DyadicRank.StoredPad.extra_row
#print axioms DyadicRank.StoredPad.old_old
#print axioms DyadicRank.StoredPad.old_extra
#print axioms DyadicRank.StoredPad.extra_old
#print axioms DyadicRank.StoredPad.extra_extra
#print axioms DyadicRank.StoredPad.loopless
#print axioms DyadicRank.StoredPad.Computes.relocate
#print axioms DyadicRank.StoredPad.empty_eq
#print axioms DyadicRank.StoredPad.empty_fits
#print axioms DyadicRank.StoredPad.plus_eq
#print axioms DyadicRank.StoredPad.plus_fits
#print axioms DyadicRank.StoredPad.halves
#print axioms DyadicRank.StoredPad.depth_order
#print axioms DyadicRank.StoredPad.pull_cut
#print axioms DyadicRank.StoredPad.map_bound
#print axioms DyadicRank.StoredPad.extend_old
#print axioms DyadicRank.StoredPad.extend_extra
#print axioms DyadicRank.StoredPad.extend_sum
#print axioms DyadicRank.StoredPad.marker_sum
#print axioms DyadicRank.StoredPad.minus_eq
#print axioms DyadicRank.StoredPad.minus_fits
#print axioms DyadicRank.StoredPad.root_cuts
#print axioms DyadicRank.StoredPad.zero_bound
#print axioms DyadicRank.StoredPad.rank_bound
#print axioms DyadicRank.StoredPad.small_zero
#print axioms DyadicRank.StoredPad.extend_small
#print axioms DyadicRank.StoredPad.middle_small
#print axioms DyadicRank.StoredPad.inputs_small
#print axioms DyadicRank.StoredPad.middle_prod
#print axioms DyadicRank.StoredPad.padded_eq
#print axioms DyadicRank.StoredPad.ordered
#print axioms DyadicRank.StoredPad.port_injective
#print axioms DyadicRank.StoredPad.init_small
#print axioms DyadicRank.StoredPad.entries_eq
#print axioms DyadicRank.StoredPad.quota_le
#print axioms DyadicRank.StoredPad.Works.raise
#print axioms DyadicRank.StoredPad.acc_spec
#print axioms DyadicRank.StoredPad.prepare
#print axioms DyadicRank.StoredPad.build_spec
#print axioms DyadicRank.StoredPad.call_eq
#print axioms DyadicRank.StoredPad.call_fits
#print axioms DyadicRank.StoredPad.reduce_spec
#print axioms DyadicRank.StoredPad.reduce_valid
#print axioms DyadicRank.StoredPad.budget_le
#print axioms DyadicRank.StoredPad.valid
#print axioms DyadicRank.StoredPad.coefficient_pos
#print axioms DyadicRank.StoredPad.family_valid
#print axioms DyadicRank.StoredPad.deliver
#print axioms DyadicRank.StoredPad.freePoly_eq
#print axioms DyadicRank.StoredPad.free_can
#print axioms DyadicRank.StoredPad.free_exists
#print axioms DyadicRank.StoredPad.supplies_chosen

#print axioms DyadicRank.StoredNet.Live.weaken
#print axioms DyadicRank.StoredNet.Live.ne
#print axioms DyadicRank.StoredNet.live_slot
#print axioms DyadicRank.StoredNet.Keeps.chain
#print axioms DyadicRank.StoredNet.Sized.chain
#print axioms DyadicRank.StoredNet.Net.seq_cost
#print axioms DyadicRank.StoredNet.Net.seq_eval
#print axioms DyadicRank.StoredNet.Net.Valid.seq
#print axioms DyadicRank.StoredNet.Net.both_cost
#print axioms DyadicRank.StoredNet.Net.both_eval
#print axioms DyadicRank.StoredNet.Net.Valid.both
#print axioms DyadicRank.StoredNet.write_size
#print axioms DyadicRank.StoredNet.write_run
#print axioms DyadicRank.StoredNet.weight_cons
#print axioms DyadicRank.StoredNet.length_le
#print axioms DyadicRank.StoredNet.rows_size
#print axioms DyadicRank.StoredNet.rows_run
#print axioms DyadicRank.StoredNet.table_eval
#print axioms DyadicRank.StoredNet.table_cost
#print axioms DyadicRank.StoredNet.table_valid
#print axioms DyadicRank.StoredNet.table_spec
#print axioms DyadicRank.StoredNet.Net.bind_cost
#print axioms DyadicRank.StoredNet.Net.bind_eval
#print axioms DyadicRank.StoredNet.Net.Valid.bind
#print axioms DyadicRank.StoredNet.scalar_valid
#print axioms DyadicRank.StoredNet.scalar_cost
#print axioms DyadicRank.StoredNet.scalar_eval
#print axioms DyadicRank.StoredNet.plus_valid
#print axioms DyadicRank.StoredNet.plus_cost
#print axioms DyadicRank.StoredNet.plus_eval
#print axioms DyadicRank.StoredNet.mixture_size
#print axioms DyadicRank.StoredNet.mixture_bound
#print axioms DyadicRank.StoredNet.mixture_eq
#print axioms DyadicRank.StoredNet.square_split
#print axioms DyadicRank.StoredNet.preMix_size
#print axioms DyadicRank.StoredNet.postMix_size
#print axioms DyadicRank.StoredNet.square_step
#print axioms DyadicRank.StoredNet.square_eval
#print axioms DyadicRank.StoredNet.squareCharge_le
#print axioms DyadicRank.StoredNet.cell_card
#print axioms DyadicRank.StoredNet.squareCharge_step
#print axioms DyadicRank.StoredNet.square_valid
#print axioms DyadicRank.StoredNet.square_spec
#print axioms DyadicRank.StoredNet.gridFind_loc
#print axioms DyadicRank.StoredNet.gridLoc_injective
#print axioms DyadicRank.StoredNet.gridFind_miss
#print axioms DyadicRank.StoredNet.gridPair_small
#print axioms DyadicRank.StoredNet.gridRow_lift
#print axioms DyadicRank.StoredNet.gridPorts_small
#print axioms DyadicRank.StoredNet.gridSum_small
#print axioms DyadicRank.StoredNet.gridFind_pair
#print axioms DyadicRank.StoredNet.grid_dot
#print axioms DyadicRank.StoredNet.grid_cover
#print axioms DyadicRank.StoredNet.grid_count
#print axioms DyadicRank.StoredNet.grid_price
#print axioms DyadicRank.StoredNet.grid_spec
#print axioms DyadicRank.StoredNet.Moment.feature_sum
#print axioms DyadicRank.StoredNet.Moment.contract
#print axioms DyadicRank.StoredNet.Moment.exchange
#print axioms DyadicRank.StoredNet.Moment.monomial_small
#print axioms DyadicRank.StoredNet.Moment.monomial_eval
#print axioms DyadicRank.StoredNet.Moment.ports_small
#print axioms DyadicRank.StoredNet.Moment.shore_spec
#print axioms DyadicRank.StoredNet.Moment.dot_small
#print axioms DyadicRank.StoredNet.Moment.pair_spec
#print axioms DyadicRank.StoredNet.moments_spec
#print axioms DyadicRank.StoredNet.long_price
#print axioms DyadicRank.StoredNet.short_price
#print axioms DyadicRank.StoredNet.scale_mono
#print axioms DyadicRank.StoredNet.body_spec
#print axioms DyadicRank.StoredNet.twice_row
#print axioms DyadicRank.StoredNet.bank_bound
#print axioms DyadicRank.StoredNet.rectangle_spec
#print axioms DyadicRank.StoredNet.cross_spec
#print axioms DyadicRank.StoredNet.price_step
#print axioms DyadicRank.StoredNet.tree_base
#print axioms DyadicRank.StoredNet.visit
#print axioms DyadicRank.StoredNet.program_spec
#print axioms DyadicRank.StoredNet.compile_eq
#print axioms DyadicRank.StoredNet.terms_eq
#print axioms DyadicRank.StoredNet.root_price
#print axioms DyadicRank.StoredNet.supplies
#print axioms DyadicRank.StoredNet.offset_eq
#print axioms DyadicRank.StoredNet.offset_lt
#print axioms DyadicRank.StoredNet.target_eq
#print axioms DyadicRank.StoredNet.portFee_le
#print axioms DyadicRank.StoredNet.operands_spec
#print axioms DyadicRank.StoredNet.relocate_spec
#print axioms DyadicRank.StoredNet.Shift.bump_eq
#print axioms DyadicRank.StoredNet.Shift.add_fst
#print axioms DyadicRank.StoredNet.Shift.Bound.more
#print axioms DyadicRank.StoredNet.Shift.Bound.negate
#print axioms DyadicRank.StoredNet.Shift.Bound.add
#print axioms DyadicRank.StoredNet.Shift.sum_eq
#print axioms DyadicRank.StoredNet.Shift.sum_bound
#print axioms DyadicRank.StoredNet.Shift.build_eq
#print axioms DyadicRank.StoredNet.Shift.build_bound
#print axioms DyadicRank.StoredNet.wrap_bound
#print axioms DyadicRank.StoredNet.link_bound
#print axioms DyadicRank.StoredNet.invoke_eq
#print axioms DyadicRank.StoredNet.wrap_eq
#print axioms DyadicRank.StoredNet.family_eq
#print axioms DyadicRank.StoredNet.generate_spec
#print axioms DyadicRank.StoredNet.rounds_bound
#print axioms DyadicRank.StoredNet.inspect_once
#print axioms DyadicRank.StoredNet.front_bound
#print axioms DyadicRank.StoredNet.bill_bound
#print axioms DyadicRank.StoredNet.deliver
#print axioms DyadicRank.StoredWord.find_eq
#print axioms DyadicRank.StoredWord.gather_spec
#print axioms DyadicRank.StoredWord.clearCell_spec
#print axioms DyadicRank.StoredWord.advance_spec
#print axioms DyadicRank.StoredWord.accumulate_spec
#print axioms DyadicRank.StoredWord.dot_spec
#print axioms DyadicRank.StoredWord.correct_spec
#print axioms DyadicRank.StoredWord.mac_le
#print axioms DyadicRank.StoredWord.add_le
#print axioms DyadicRank.StoredWord.column_le
#print axioms DyadicRank.StoredWord.success_le
#print axioms DyadicRank.StoredWord.scan_spec
#print axioms DyadicRank.StoredWord.run_spec
#print axioms DyadicRank.StoredWord.keep_spec
#print axioms DyadicRank.StoredWord.tree_spec
#print axioms DyadicRank.StoredWord.plan_spec
#print axioms DyadicRank.StoredWord.replay_spec
#print axioms DyadicRank.StoredWord.correction_le
#print axioms DyadicRank.StoredWord.rows_le
#print axioms DyadicRank.StoredWord.binary
#print axioms DyadicRank.StoredWord.targets_spec
#print axioms DyadicRank.StoredWord.project_spec
#print axioms DyadicRank.StoredWord.bank_eq
#print axioms DyadicRank.StoredWord.factors_spec
#print axioms DyadicRank.StoredWord.compile_spec
#print axioms DyadicRank.StoredWord.build_spec
#print axioms DyadicRank.StoredWord.supplies
#print axioms DyadicRank.StoredWord.generate_eq
#print axioms DyadicRank.StoredWord.family_eq
#print axioms DyadicRank.StoredWord.rounds_eq
#print axioms DyadicRank.StoredWord.columns_le
#print axioms DyadicRank.StoredWord.front_le
#print axioms DyadicRank.StoredWord.bill_bound
#print axioms DyadicRank.StoredWord.deliver
#print axioms DyadicRank.StoredStream.atMost_spec
#print axioms DyadicRank.StoredStream.pick_spec
#print axioms DyadicRank.StoredStream.head_mem
#print axioms DyadicRank.StoredStream.pick_heads
#print axioms DyadicRank.StoredStream.pick_cost
#print axioms DyadicRank.StoredStream.test_le
#print axioms DyadicRank.StoredStream.test_hit
#print axioms DyadicRank.StoredStream.peel_spec
#print axioms DyadicRank.StoredStream.merge_spec
#print axioms DyadicRank.StoredStream.sorted_eq
#print axioms DyadicRank.StoredStream.prepared
#print axioms DyadicRank.StoredStream.enough
#print axioms DyadicRank.StoredStream.stream_spec
#print axioms DyadicRank.StoredStream.test_window
#print axioms DyadicRank.StoredStream.heads_window
#print axioms DyadicRank.StoredStream.tick_spec
#print axioms DyadicRank.StoredStream.frame_spec
#print axioms DyadicRank.StoredStream.walk_eq
#print axioms DyadicRank.StoredStream.indexed_eq
#print axioms DyadicRank.StoredStream.indexed_le
#print axioms DyadicRank.StoredStream.scan_eq
#print axioms DyadicRank.StoredStream.run_eq
#print axioms DyadicRank.StoredStream.comparisons_le
#print axioms DyadicRank.StoredStream.run_spec
#print axioms DyadicRank.StoredStream.prepared_run
#print axioms DyadicRank.StoredStream.batch_le
#print axioms DyadicRank.StoredStream.cut_le
#print axioms DyadicRank.StoredStream.pass_le
#print axioms DyadicRank.StoredStream.rounds_le
#print axioms DyadicRank.StoredStream.clean_eq
#print axioms DyadicRank.StoredStream.pack_keys
#print axioms DyadicRank.StoredStream.panel_keys
#print axioms DyadicRank.StoredStream.bit_eq
#print axioms DyadicRank.StoredStream.transcript_eq
#print axioms DyadicRank.StoredStream.tree_eq
#print axioms DyadicRank.StoredStream.plan_eq
#print axioms DyadicRank.StoredStream.project_eq
#print axioms DyadicRank.StoredStream.factors_eq
#print axioms DyadicRank.StoredStream.readBit_eq
#print axioms DyadicRank.StoredStream.open_le
#print axioms DyadicRank.StoredStream.opens_le
#print axioms DyadicRank.StoredStream.probes_le
#print axioms DyadicRank.StoredStream.requests_le
#print axioms DyadicRank.StoredStream.nodes_le
#print axioms DyadicRank.StoredStream.visits_le
#print axioms DyadicRank.StoredStream.access_le
#print axioms DyadicRank.StoredStream.present
#print axioms DyadicRank.StoredStream.select_eq
#print axioms DyadicRank.StoredStream.select_cost
#print axioms DyadicRank.StoredStream.lower_eq
#print axioms DyadicRank.StoredStream.across_eq
#print axioms DyadicRank.StoredStream.paths_eq
#print axioms DyadicRank.StoredStream.inspection_eq
#print axioms DyadicRank.StoredStream.filters_eq
#print axioms DyadicRank.StoredStream.compile_eq
#print axioms DyadicRank.StoredStream.builder_eq
#print axioms DyadicRank.StoredStream.supplies
#print axioms DyadicRank.StoredStream.routing_le
#print axioms DyadicRank.StoredStream.bill_bound
#print axioms DyadicRank.StoredStream.deliver
#print axioms DyadicRank.StoredHead.write_spec
#print axioms DyadicRank.StoredHead.restore_spec
#print axioms DyadicRank.StoredHead.preserve
#print axioms DyadicRank.StoredHead.lay_spec
#print axioms DyadicRank.StoredHead.Points.read
#print axioms DyadicRank.StoredHead.Points.move
#print axioms DyadicRank.StoredHead.Ready.next
#print axioms DyadicRank.StoredHead.Ready.test_eq
#print axioms DyadicRank.StoredHead.Ready.traffic_eq
#print axioms DyadicRank.StoredHead.Ready.heads_eq
#print axioms DyadicRank.StoredHead.Ready.peel_eq
#print axioms DyadicRank.StoredHead.transit_spec
#print axioms DyadicRank.StoredHead.unfold_sweep
#print axioms DyadicRank.StoredHead.unfold_buffered
#print axioms DyadicRank.StoredHead.buffered_eq
#print axioms DyadicRank.StoredHead.sweep_spec
#print axioms DyadicRank.StoredHead.cells_eq
#print axioms DyadicRank.StoredHead.cells_le
#print axioms DyadicRank.StoredHead.slots_le
#print axioms DyadicRank.StoredHead.packets
#print axioms DyadicRank.StoredHead.scratch_fit
#print axioms DyadicRank.StoredHead.staged_eq
#print axioms DyadicRank.StoredHead.staged_spec
#print axioms DyadicRank.StoredHead.run_spec
#print axioms DyadicRank.StoredHead.arithmetic
#print axioms DyadicRank.StoredHead.pool_space
#print axioms DyadicRank.StoredHead.batch_spec
#print axioms DyadicRank.StoredHead.keep_eq
#print axioms DyadicRank.StoredHead.tree_eq
#print axioms DyadicRank.StoredHead.series_spec
#print axioms DyadicRank.StoredHead.cut_le
#print axioms DyadicRank.StoredHead.pass_le
#print axioms DyadicRank.StoredHead.rounds_le
#print axioms DyadicRank.StoredHead.precision_fit
#print axioms DyadicRank.StoredHead.power_fit
#print axioms DyadicRank.StoredHead.decideBody_eq
#print axioms DyadicRank.StoredHead.project_eq
#print axioms DyadicRank.StoredHead.factors_eq
#print axioms DyadicRank.StoredHead.count_le
#print axioms DyadicRank.StoredHead.rectangle_eq
#print axioms DyadicRank.StoredHead.compile_eq
#print axioms DyadicRank.StoredHead.build_eq
#print axioms DyadicRank.StoredHead.builder_eq
#print axioms DyadicRank.StoredHead.enlarged
#print axioms DyadicRank.StoredHead.family_eq
#print axioms DyadicRank.StoredHead.bill_bound
#print axioms DyadicRank.StoredHead.controls_eq
#print axioms DyadicRank.StoredHead.choices_le
#print axioms DyadicRank.StoredHead.tests_eq
#print axioms DyadicRank.StoredHead.generation_bound
#print axioms DyadicRank.StoredHead.deliver
#print axioms DyadicRank.StoredHit.offsets_length
#print axioms DyadicRank.StoredHit.emit_spec
#print axioms DyadicRank.StoredHit.readRow_spec
#print axioms DyadicRank.StoredHit.selected
#print axioms DyadicRank.StoredHit.column_spec
#print axioms DyadicRank.StoredHit.cost_le
#print axioms DyadicRank.StoredHit.charge_le
#print axioms DyadicRank.StoredHit.rank_charge
#print axioms DyadicRank.StoredHit.sweep_spec
#print axioms DyadicRank.StoredHit.sweep_bound
#print axioms DyadicRank.StoredHit.putColumn_spec
#print axioms DyadicRank.StoredHit.lay_spec
#print axioms DyadicRank.StoredHit.refresh_spec
#print axioms DyadicRank.StoredHit.scan_spec
#print axioms DyadicRank.StoredHit.image_le
#print axioms DyadicRank.StoredHit.total_le
#print axioms DyadicRank.StoredHit.run_spec
#print axioms DyadicRank.StoredHit.width_spec
#print axioms DyadicRank.StoredHit.Fits.next
#print axioms DyadicRank.StoredHit.compress_spec
#print axioms DyadicRank.StoredHit.merge_spec
#print axioms DyadicRank.StoredHit.finish_spec
#print axioms DyadicRank.StoredHit.build_spec
#print axioms DyadicRank.StoredHit.panel_spec
#print axioms DyadicRank.StoredHit.visit_spec
#print axioms DyadicRank.StoredHit.many_spec
#print axioms DyadicRank.StoredHit.moduli_eq
#print axioms DyadicRank.StoredHit.screened
#print axioms DyadicRank.StoredBank.walk_spec
#print axioms DyadicRank.StoredBank.offsets_spec
#print axioms DyadicRank.StoredBank.start_le
#print axioms DyadicRank.StoredBank.probe_le
#print axioms DyadicRank.StoredBank.pivot_le
#print axioms DyadicRank.StoredBank.locate
#print axioms DyadicRank.StoredBank.get_spec
#print axioms DyadicRank.StoredBank.save_spec
#print axioms DyadicRank.StoredBank.reload_spec
#print axioms DyadicRank.StoredBank.rows_spec
#print axioms DyadicRank.StoredBank.routed
#print axioms DyadicRank.StoredBank.run_spec
#print axioms DyadicRank.StoredBank.scan_spec
#print axioms DyadicRank.StoredBank.probe_spec
#print axioms DyadicRank.StoredBank.pivot_spec
#print axioms DyadicRank.StoredBank.localRows_spec
#print axioms DyadicRank.StoredBank.pool_spec
#print axioms DyadicRank.StoredBank.compress_spec
#print axioms DyadicRank.StoredBank.merge_spec
#print axioms DyadicRank.StoredBank.panel_eq
#print axioms DyadicRank.StoredBank.cut_spec
#print axioms DyadicRank.StoredBank.build_spec
#print axioms DyadicRank.StoredBank.bound
#print axioms DyadicRank.StoredBank.finish_spec
#print axioms DyadicRank.StoredBank.directed_spec
#print axioms DyadicRank.StoredBank.stage_spec
#print axioms DyadicRank.StoredBank.heads_spec
#print axioms DyadicRank.StoredBank.visit_spec
#print axioms DyadicRank.StoredBank.paths_le
#print axioms DyadicRank.StoredBank.many_spec
#print axioms DyadicRank.StoredBank.screened
#print axioms DyadicRank.StoredBank.terms_eq
#print axioms DyadicRank.StoredBank.supply_spec
#print axioms DyadicRank.StoredDispatch.scan_length
#print axioms DyadicRank.StoredDispatch.basis_length
#print axioms DyadicRank.StoredDispatch.opens_spec
#print axioms DyadicRank.StoredDispatch.probes_eq
#print axioms DyadicRank.StoredDispatch.probes_le
#print axioms DyadicRank.StoredRelay.read_spec
#print axioms DyadicRank.StoredRelay.relay_spec
#print axioms DyadicRank.StoredRelay.strip_local
#print axioms DyadicRank.StoredRelay.one_spec
#print axioms DyadicRank.StoredRelay.pass_eq
#print axioms DyadicRank.StoredRelay.pass_spec
#print axioms DyadicRank.StoredDispatch.Kept.refl
#print axioms DyadicRank.StoredDispatch.Kept.trans
#print axioms DyadicRank.StoredDispatch.Ready.next
#print axioms DyadicRank.StoredDispatch.relay_spec
#print axioms DyadicRank.StoredDispatch.pull_spec
#print axioms DyadicRank.StoredDispatch.columns_spec
#print axioms DyadicRank.StoredDispatch.count_le
#print axioms DyadicRank.StoredIssue.tally_spec
#print axioms DyadicRank.StoredIssue.rectangle_eq
#print axioms DyadicRank.StoredDispatch.turn_spec
#print axioms DyadicRank.StoredDispatch.compile_spec
#print axioms DyadicRank.StoredDispatch.limit_le
#print axioms DyadicRank.StoredDispatch.start_le
#print axioms DyadicRank.StoredDispatch.start_spec
#print axioms DyadicRank.StoredPackets.same_spec
#print axioms DyadicRank.StoredPackets.miss
#print axioms DyadicRank.StoredPackets.poll_spec
#print axioms DyadicRank.StoredPackets.consume_spec
#print axioms DyadicRank.StoredPackets.mask_eq
#print axioms DyadicRank.StoredPackets.read_spec
#print axioms DyadicRank.StoredPackets.flags_length
#print axioms DyadicRank.StoredPackets.packed_length
#print axioms DyadicRank.StoredPackets.words_le
#print axioms DyadicRank.StoredPackets.words_mass
#print axioms DyadicRank.StoredPackets.words_slots
#print axioms DyadicRank.StoredPackets.bound
#print axioms DyadicRank.StoredPackets.wire_spec
#print axioms DyadicRank.StoredPackets.head_le
#print axioms DyadicRank.StoredPackets.hit_space
#print axioms DyadicRank.StoredPackets.batch_spec
#print axioms DyadicRank.StoredPackets.supply_spec
#print axioms DyadicRank.StoredIssue.feed_good
#print axioms DyadicRank.StoredDispatch.covers
#print axioms DyadicRank.StoredDispatch.launch_le
#print axioms DyadicRank.StoredDispatch.launch_spec
#print axioms DyadicRank.StoredRaw.row_spec
#print axioms DyadicRank.StoredRaw.rows_spec
#print axioms DyadicRank.StoredRaw.read_spec
#print axioms DyadicRank.StoredRaw.write_spec
#print axioms DyadicRank.StoredRaw.roundtrip
#print axioms DyadicRank.StoredDispatch.initial_le
#print axioms DyadicRank.StoredDispatch.issues
#print axioms DyadicRank.StoredIssue.counted_eq
#print axioms DyadicRank.StoredIssue.counted_good
#print axioms DyadicRank.StoredIssue.deliver
#print axioms DyadicRank.StoredIssue.signed
#print axioms DyadicRank.StoredDispatch.add_price
#print axioms DyadicRank.StoredDispatch.deliver
#print axioms DyadicRank.StoredDispatch.fromLists_spec
#print axioms DyadicRank.StoredFlat.read_graft
#print axioms DyadicRank.StoredFlat.put_graft
#print axioms DyadicRank.StoredFlat.mask_eq
#print axioms DyadicRank.StoredFlat.pairs_eq
#print axioms DyadicRank.StoredFlat.fill_size
#print axioms DyadicRank.StoredFlat.panel_size
#print axioms DyadicRank.StoredFlat.route_nodes
#print axioms DyadicRank.StoredFlat.nodes_le
#print axioms DyadicRank.StoredFlat.panels_count
#print axioms DyadicRank.StoredFlat.panels_le
#print axioms DyadicRank.StoredFlat.trees_le
#print axioms DyadicRank.StoredTrie.Cell.preserve
#print axioms DyadicRank.StoredTrie.push_spec
#print axioms DyadicRank.StoredTrie.place_spec
#print axioms DyadicRank.StoredTrie.Image.lt
#print axioms DyadicRank.StoredTrie.Image.preserve
#print axioms DyadicRank.StoredTrie.width_spec
#print axioms DyadicRank.StoredTrie.join_spec
#print axioms DyadicRank.StoredTrie.written
#print axioms DyadicRank.StoredTrie.write_spec
#print axioms DyadicRank.StoredTrie.field_eq
#print axioms DyadicRank.StoredTrie.follow_cell
#print axioms DyadicRank.StoredTrie.follow_spec
#print axioms DyadicRank.StoredTrie.terminal_cell
#print axioms DyadicRank.StoredTrie.terminal_spec
#print axioms DyadicRank.StoredTrie.probe_spec
#print axioms DyadicRank.StoredIndex.forest_spec
#print axioms DyadicRank.StoredIndex.roots_fit
#print axioms DyadicRank.StoredPorts.select_eq
#print axioms DyadicRank.StoredPorts.columns_eq
#print axioms DyadicRank.StoredIndex.present_spec
#print axioms DyadicRank.StoredIndex.edge_spec
#print axioms DyadicRank.StoredIndex.decode_eq
#print axioms DyadicRank.StoredRoots.emit_spec
#print axioms DyadicRank.StoredRoots.write_spec
#print axioms DyadicRank.StoredIndex.end_lt
#print axioms DyadicRank.StoredIndex.install_spec
#print axioms DyadicRank.StoredPorts.send_eq
#print axioms DyadicRank.StoredPorts.receive_eq
#print axioms DyadicRank.StoredPorts.turn_eq
#print axioms DyadicRank.StoredPorts.compile_eq
#print axioms DyadicRank.StoredIndex.increment_cost
#print axioms DyadicRank.StoredIndex.load_fee
#print axioms DyadicRank.StoredIndex.start_spec
#print axioms DyadicRank.StoredIndex.launch_spec
#print axioms DyadicRank.StoredIndex.prepare_spec
#print axioms DyadicRank.StoredIndex.issues
#print axioms DyadicRank.StoredIndex.run_spec
#print axioms DyadicRank.StoredPath.Room.less
#print axioms DyadicRank.StoredPath.Step.refl
#print axioms DyadicRank.StoredPath.Step.more
#print axioms DyadicRank.StoredPath.Step.next
#print axioms DyadicRank.StoredPath.Step.thenDo
#print axioms DyadicRank.StoredPath.tick_spec
#print axioms DyadicRank.StoredPath.emit_spec
#print axioms DyadicRank.StoredPath.Chain.fits
#print axioms DyadicRank.StoredPath.Chain.keep
#print axioms DyadicRank.StoredPath.read_cell
#print axioms DyadicRank.StoredPath.read_spec
#print axioms DyadicRank.StoredPath.Tree.fits
#print axioms DyadicRank.StoredPath.Tree.keep
#print axioms DyadicRank.StoredPath.child
#print axioms DyadicRank.StoredPath.children
#print axioms DyadicRank.StoredPath.parent_spec
#print axioms DyadicRank.StoredPath.insert_spec
#print axioms DyadicRank.StoredPath.blank_stable
#print axioms DyadicRank.StoredPath.image
#print axioms DyadicRank.StoredPath.get_spec
#print axioms DyadicRank.StoredPath.RowAt.keep
#print axioms DyadicRank.StoredPath.stable
#print axioms DyadicRank.StoredPath.empty
#print axioms DyadicRank.StoredPath.test_spec
#print axioms DyadicRank.StoredPath.FilterAt.keep
#print axioms DyadicRank.StoredPath.allow_spec
#print axioms DyadicRank.StoredPath.pair_le
#print axioms DyadicRank.StoredPath.add_spec
#print axioms DyadicRank.StoredPath.extend_spec
#print axioms DyadicRank.StoredPath.mono
#print axioms DyadicRank.StoredPath.pack_spec
#print axioms DyadicRank.StoredPath.fill_spec
#print axioms DyadicRank.StoredPath.panel_spec
#print axioms DyadicRank.StoredPath.forest_keep
#print axioms DyadicRank.StoredPath.forest_fits
#print axioms DyadicRank.StoredPath.forest_append
#print axioms DyadicRank.StoredPath.build_spec
#print axioms DyadicRank.StoredPath.dump_append
#print axioms DyadicRank.StoredPath.dump_spec
#print axioms DyadicRank.StoredPath.stream_eq
#print axioms DyadicRank.StoredPath.lookup_spec
#print axioms DyadicRank.StoredPath.edge_spec
#print axioms DyadicRank.StoredPath.keys_spec
#print axioms DyadicRank.StoredPath.view_eq
#print axioms DyadicRank.StoredPath.split
#print axioms DyadicRank.StoredPath.reads_spec
#print axioms DyadicRank.StoredPath.widths
#print axioms DyadicRank.StoredPath.fits_of_index
#print axioms DyadicRank.StoredPath.install_spec
#print axioms DyadicRank.StoredSink.step
#print axioms DyadicRank.StoredSink.resize
#print axioms DyadicRank.StoredSink.labels_le
#print axioms DyadicRank.StoredSink.pack_eq
#print axioms DyadicRank.StoredSink.drain_append
#print axioms DyadicRank.StoredSink.emit_cons
#print axioms DyadicRank.StoredSink.send_spec
#print axioms DyadicRank.StoredSink.emit_spec
#print axioms DyadicRank.StoredSink.width_le
#print axioms DyadicRank.StoredSink.fits
#print axioms DyadicRank.StoredSink.fee_le
#print axioms DyadicRank.StoredSink.prepare_eq
#print axioms DyadicRank.StoredSink.prepare_spec
#print axioms DyadicRank.StoredSink.Driver.move_comp
#print axioms DyadicRank.StoredSink.Driver.move_id
#print axioms DyadicRank.StoredSink.Driver.init_eq
#print axioms DyadicRank.StoredSink.Driver.close_eq
#print axioms DyadicRank.StoredPath.compile_eq
#print axioms DyadicRank.StoredPath.pool_le
#print axioms DyadicRank.StoredPath.source_le
#print axioms DyadicRank.StoredPath.bit_le
#print axioms DyadicRank.StoredPath.priced_spec
#print axioms DyadicRank.StoredPath.covers
#print axioms DyadicRank.StoredPath.plan_le
#print axioms DyadicRank.StoredPath.plan_spec
#print axioms DyadicRank.StoredPath.launch_le
#print axioms DyadicRank.StoredPath.launch_spec
#print axioms DyadicRank.StoredSink.wrapped_eq
#print axioms DyadicRank.StoredSink.wrapped_spec
#print axioms DyadicRank.StoredSink.Links.append
#print axioms DyadicRank.StoredSink.Links.route
#print axioms DyadicRank.StoredSink.Links.init
#print axioms DyadicRank.StoredSink.Links.call_bound
#print axioms DyadicRank.StoredSink.Links.Bound.raise
#print axioms DyadicRank.StoredSink.Links.Bound.plus
#print axioms DyadicRank.StoredSink.Links.Bound.minus
#print axioms DyadicRank.StoredSink.Links.acc_eq
#print axioms DyadicRank.StoredSink.Links.acc_bound
#print axioms DyadicRank.StoredSink.Links.twice
#print axioms DyadicRank.StoredSink.Links.build_eq
#print axioms DyadicRank.StoredSink.Links.build_bound
#print axioms DyadicRank.StoredSink.Links.count_eq
#print axioms DyadicRank.StoredSink.Links.count_bound
#print axioms DyadicRank.StoredSink.Links.count_spec
#print axioms DyadicRank.StoredSink.Links.bumped_eq
#print axioms DyadicRank.StoredSink.Links.shiftWord_spec
#print axioms DyadicRank.StoredSink.Links.shift_rate
#print axioms DyadicRank.StoredSink.Links.port_rate
#print axioms DyadicRank.StoredSink.Links.plus_size
#print axioms DyadicRank.StoredSink.Links.minus_size
#print axioms DyadicRank.StoredSink.Links.budget
#print axioms DyadicRank.StoredSink.feed_good
#print axioms DyadicRank.StoredSink.signed
#print axioms DyadicRank.StoredPath.initial_le
#print axioms DyadicRank.StoredPath.feed_eq
#print axioms DyadicRank.StoredPath.issues
#print axioms DyadicRank.StoredPath.run_spec
#print axioms DyadicRank.StoredSink.write_eq
#print axioms DyadicRank.StoredSink.rows_eq
#print axioms DyadicRank.StoredSink.complete_eq
#print axioms DyadicRank.StoredSink.complete_spec
#print axioms DyadicRank.StoredSink.build_eq
#print axioms DyadicRank.StoredSink.build_spec
#print axioms DyadicRank.StoredSink.same_reply
#print axioms DyadicRank.StoredSink.savings
#print axioms DyadicRank.StoredSink.index_program
#print axioms DyadicRank.StoredSink.indexed_eq
#print axioms DyadicRank.StoredStack.read_eq
#print axioms DyadicRank.StoredStack.push_spec
#print axioms DyadicRank.StoredStack.parent_credit
#print axioms DyadicRank.StoredStack.parent_paid
#print axioms DyadicRank.StoredStack.insert_credit
#print axioms DyadicRank.StoredStack.ascend_succ
#print axioms DyadicRank.StoredStack.walk_succ
#print axioms DyadicRank.StoredStack.pop_spec
#print axioms DyadicRank.StoredStack.follow_fits
#print axioms DyadicRank.StoredStack.rebuild
#print axioms DyadicRank.StoredStack.walk_spec
#print axioms DyadicRank.StoredStack.run_spec
#print axioms DyadicRank.StoredStack.restored
#print axioms DyadicRank.StoredThread.emit_fee
#print axioms DyadicRank.StoredThread.parent_fee
#print axioms DyadicRank.StoredThread.insert_fee
#print axioms DyadicRank.StoredThread.Covered.refl
#print axioms DyadicRank.StoredThread.Covered.trans
#print axioms DyadicRank.StoredThread.Covered.widen
#print axioms DyadicRank.StoredThread.Covered.next
#print axioms DyadicRank.StoredThread.insert_spec
#print axioms DyadicRank.StoredThread.extend_spec
#print axioms DyadicRank.StoredThread.pack_spec
#print axioms DyadicRank.StoredThread.fill_spec
#print axioms DyadicRank.StoredThread.panel_spec
#print axioms DyadicRank.StoredThread.stream_spec
#print axioms DyadicRank.StoredThread.slots_le
#print axioms DyadicRank.StoredThread.install_spec
#print axioms DyadicRank.StoredThread.plan_spec
#print axioms DyadicRank.StoredThread.launch_spec
#print axioms DyadicRank.StoredThread.generate_spec
#print axioms DyadicRank.StoredThread.run_spec
#print axioms DyadicRank.StoredArena.put_eq
#print axioms DyadicRank.StoredArena.fill_eq
#print axioms DyadicRank.StoredArena.copy_eq
#print axioms DyadicRank.StoredArena.copy_end
#print axioms DyadicRank.StoredArena.chunk_sizes
#print axioms DyadicRank.StoredArena.join_chunks
#print axioms DyadicRank.StoredArena.join_suffix
#print axioms DyadicRank.StoredArena.chunk_at
#print axioms DyadicRank.StoredArena.start_bound
#print axioms DyadicRank.StoredArena.separate
#print axioms DyadicRank.StoredArena.end_bound
#print axioms DyadicRank.StoredArena.divide_eq
#print axioms DyadicRank.StoredArena.allocate_eq
#print axioms DyadicRank.StoredArena.allocate_spec
#print axioms DyadicRank.StoredArena.bundle_spec
#print axioms DyadicRank.StoredArena.prepare_layout
#print axioms DyadicRank.StoredArena.capacity_eq
#print axioms DyadicRank.StoredArena.prepare_size
#print axioms DyadicRank.StoredArena.prepare_spec
#print axioms DyadicRank.StoredOrder.clear_spec
#print axioms DyadicRank.StoredOrder.mark_spec
#print axioms DyadicRank.StoredOrder.scan_spec
#print axioms DyadicRank.StoredOrder.validate_spec
#print axioms DyadicRank.StoredOrder.retreat_eq
#print axioms DyadicRank.StoredOrder.remaining_eq
#print axioms DyadicRank.StoredOrder.smaller
#print axioms DyadicRank.StoredOrder.clearWords_eq
#print axioms DyadicRank.StoredOrder.scanWords_eq
#print axioms DyadicRank.StoredOrder.validateWords_eq
#print axioms DyadicRank.StoredOrder.validateWords_spec
#print axioms DyadicRank.StoredOrder.fromCount_eq
#print axioms DyadicRank.StoredInput.size_le
#print axioms DyadicRank.StoredInput.order_room
#print axioms DyadicRank.StoredInput.preserve
#print axioms DyadicRank.StoredInput.keep_raw
#print axioms DyadicRank.StoredInput.read_spec
#print axioms DyadicRank.StoredInput.write_spec
#print axioms DyadicRank.StoredInput.roundtrip
#print axioms DyadicRank.StoredOrder.parse_spec
#print axioms DyadicRank.StoredOrder.open_spec
#print axioms DyadicRank.StoredOrder.seeded_eq
#print axioms DyadicRank.StoredMeter.pairs_eq
#print axioms DyadicRank.StoredMeter.probes_mono
#print axioms DyadicRank.StoredMeter.both_le
#print axioms DyadicRank.StoredMeter.requests_le
#print axioms DyadicRank.StoredMeter.masks_le
#print axioms DyadicRank.StoredMeter.regroup
#print axioms DyadicRank.StoredMeter.compile_eq
#print axioms DyadicRank.StoredMeter.counters
#print axioms DyadicRank.StoredMeter.charge_le
#print axioms DyadicRank.StoredMeter.read_le
#print axioms DyadicRank.StoredMeter.member
#print axioms DyadicRank.StoredMeter.image
#print axioms DyadicRank.StoredMeter.installed_le
#print axioms DyadicRank.StoredMeter.plan_le
#print axioms DyadicRank.StoredMeter.plan_spec
#print axioms DyadicRank.StoredMeter.launch_le
#print axioms DyadicRank.StoredMeter.launch_spec
#print axioms DyadicRank.StoredMeter.initial_le
#print axioms DyadicRank.StoredMeter.issues
#print axioms DyadicRank.StoredMeter.deliver_spec
#print axioms DyadicRank.StoredInput.run_spec
#print axioms DyadicRank.StoredInput.step
#print axioms DyadicRank.StoredInput.row_fee
#print axioms DyadicRank.StoredInput.read_le
#print axioms DyadicRank.StoredInput.rejected
#print axioms DyadicRank.StoredArena.execute_eq
#print axioms DyadicRank.StoredArena.reject
#print axioms DyadicRank.StoredArena.execute_spec
#print axioms DyadicRank.StoredArena.zeroLoop_eq
#print axioms DyadicRank.StoredArena.zeroFill_eq
#print axioms DyadicRank.StoredArena.zeroBanks_eq
#print axioms DyadicRank.StoredArena.blanks_sizes
#print axioms DyadicRank.StoredArena.join_blanks
#print axioms DyadicRank.StoredArena.fresh_layout
#print axioms DyadicRank.StoredArena.fresh_size
#print axioms DyadicRank.StoredArena.fresh_zero
#print axioms DyadicRank.StoredArena.fresh_saving
#print axioms DyadicRank.StoredArena.freshPrice_le
#print axioms DyadicRank.StoredArena.fresh_spec
#print axioms DyadicRank.StoredArena.run_spec
#print axioms DyadicRank.StoredArena.saving
#print axioms DyadicRank.StoredMeter.pair_cap
#print axioms DyadicRank.StoredMeter.mask_cap
#print axioms DyadicRank.StoredMeter.reserve_le
#print axioms DyadicRank.StoredMeter.portion_lt
#print axioms DyadicRank.StoredMeter.padded_le
#print axioms DyadicRank.StoredMeter.budget_lt
#print axioms DyadicRank.StoredOffset.push_spec
#print axioms DyadicRank.StoredOffset.locate_spec
#print axioms DyadicRank.StoredOffset.root_eq
#print axioms DyadicRank.StoredOffset.compose
#print axioms DyadicRank.StoredOffset.child
#print axioms DyadicRank.StoredOffset.split
#print axioms DyadicRank.StoredOffset.Tree.sound
#print axioms DyadicRank.StoredOffset.layers_pos
#print axioms DyadicRank.StoredOffset.Tree.pushes_le
#print axioms DyadicRank.StoredOffset.Tree.cost_eq
#print axioms DyadicRank.StoredOffset.Tree.cost_le
#print axioms DyadicRank.StoredOffset.Tree.close_eq
#print axioms DyadicRank.StoredOffset.reduce_eq
#print axioms DyadicRank.StoredOffset.family_spec
#print axioms DyadicRank.StoredOffset.save
#print axioms DyadicRank.StoredOffset.restore_eq
#print axioms DyadicRank.StoredOffset.reduce_stack
#print axioms DyadicRank.StoredOffset.Tree.transfers_le
#print axioms DyadicRank.StoredOffset.write_eq
#print axioms DyadicRank.StoredOffset.write_spec
#print axioms DyadicRank.StoredOffset.overhead_le
#print axioms DyadicRank.StoredOffset.issue_spec
#print axioms DyadicRank.StoredOffset.feed_eq
#print axioms DyadicRank.StoredOffset.deliver_spec
#print axioms DyadicRank.StoredOffset.run_spec
#print axioms DyadicRank.StoredOffset.fromLists_spec
#print axioms DyadicRank.StoredLinked.feed_cons
#print axioms DyadicRank.StoredLinked.feed_append
#print axioms DyadicRank.StoredLinked.walk_cell
#print axioms DyadicRank.StoredLinked.walk_eq
#print axioms DyadicRank.StoredLinked.openRow_eq
#print axioms DyadicRank.StoredLinked.rows_eq
#print axioms DyadicRank.StoredLinked.write_eq
#print axioms DyadicRank.StoredLinked.write_spec
#print axioms DyadicRank.StoredLinked.capacity
#print axioms DyadicRank.StoredLinked.run_spec
#print axioms DyadicRank.StoredLinked.Above.fits
#print axioms DyadicRank.StoredLinked.Above.keep
#print axioms DyadicRank.StoredLinked.Above.chain
#print axioms DyadicRank.StoredLinked.emit_fee
#print axioms DyadicRank.StoredLinked.place_spec
#print axioms DyadicRank.StoredLinked.Bundle.keep
#print axioms DyadicRank.StoredLinked.Bundle.length
#print axioms DyadicRank.StoredLinked.Bundle.fits
#print axioms DyadicRank.StoredLinked.Bundle.read
#print axioms DyadicRank.StoredLinked.collect_spec
#print axioms DyadicRank.StoredLinked.widths
#print axioms DyadicRank.StoredLinked.make_spec
#print axioms DyadicRank.StoredLinked.exists_image
#print axioms DyadicRank.StoredLinked.cost_eq
#print axioms DyadicRank.StoredLinked.fromLists_spec
#print axioms DyadicRank.StoredPulse.stay
#print axioms DyadicRank.StoredPulse.rise_eq
#print axioms DyadicRank.StoredPulse.fall_eq
#print axioms DyadicRank.StoredPulse.place_eq
#print axioms DyadicRank.StoredPulse.scan_append
#print axioms DyadicRank.StoredPulse.scan_gates
#print axioms DyadicRank.StoredPulse.scan_script
#print axioms DyadicRank.StoredPulse.write_eq
#print axioms DyadicRank.StoredPulse.same
#print axioms DyadicRank.StoredPulse.sums_le
#print axioms DyadicRank.StoredPulse.length_eq
#print axioms DyadicRank.StoredPulse.columns_append
#print axioms DyadicRank.StoredPulse.columns_gates
#print axioms DyadicRank.StoredPulse.columns_eq
#print axioms DyadicRank.StoredPulse.overhead_le
#print axioms DyadicRank.StoredPulse.saving
#print axioms DyadicRank.StoredPulse.issue_spec
#print axioms DyadicRank.StoredPulse.feed_eq
#print axioms DyadicRank.StoredPulse.deliver_spec
#print axioms DyadicRank.StoredPulse.run_spec
#print axioms DyadicRank.StoredPulse.linked_spec
#print axioms DyadicRank.StoredLayer.install_spec
#print axioms DyadicRank.StoredLayer.fetch_eq
#print axioms DyadicRank.StoredLayer.load_eq
#print axioms DyadicRank.StoredLayer.cursor_val
#print axioms DyadicRank.StoredLayer.up_eq
#print axioms DyadicRank.StoredLayer.down_eq
#print axioms DyadicRank.StoredLayer.scan_append
#print axioms DyadicRank.StoredLayer.scan_tokens
#print axioms DyadicRank.StoredLayer.scan_rows
#print axioms DyadicRank.StoredLayer.advance_eq
#print axioms DyadicRank.StoredLayer.moves_append
#print axioms DyadicRank.StoredLayer.copies_append
#print axioms DyadicRank.StoredLayer.counts
#print axioms DyadicRank.StoredLayer.stream_counts
#print axioms DyadicRank.StoredLayer.source_eq
#print axioms DyadicRank.StoredLayer.overhead_le
#print axioms DyadicRank.StoredLayer.table_spec
#print axioms DyadicRank.StoredLayer.top_le
#print axioms DyadicRank.StoredLayer.unit_le
#print axioms DyadicRank.StoredLayer.bound_le
#print axioms DyadicRank.StoredLayer.table_width
#print axioms DyadicRank.StoredLayer.connect_eq
#print axioms DyadicRank.StoredLayer.join_fee
#print axioms DyadicRank.StoredLayer.grid_capacity
#print axioms DyadicRank.StoredEdge.before_cell
#print axioms DyadicRank.StoredEdge.pair_succ
#print axioms DyadicRank.StoredEdge.cell_succ
#print axioms DyadicRank.StoredEdge.Tape.keep
#print axioms DyadicRank.StoredEdge.back_eq
#print axioms DyadicRank.StoredEdge.pull_eq
#print axioms DyadicRank.StoredEdge.cell_before
#print axioms DyadicRank.StoredEdge.lower
#print axioms DyadicRank.StoredEdge.head_bound
#print axioms DyadicRank.StoredEdge.disjoint
#print axioms DyadicRank.StoredEdge.change_head
#print axioms DyadicRank.StoredEdge.insert_spec
#print axioms DyadicRank.StoredEdge.scan_spec
#print axioms DyadicRank.StoredEdge.clear_spec
#print axioms DyadicRank.StoredEdge.start_spec
#print axioms DyadicRank.StoredEdge.offset_eq
#print axioms DyadicRank.StoredEdge.limits
#print axioms DyadicRank.StoredEdge.setup_eq
#print axioms DyadicRank.StoredEdge.stable
#print axioms DyadicRank.StoredEdge.heads
#print axioms DyadicRank.StoredEdge.image
#print axioms DyadicRank.StoredEdge.unpack_spec
#print axioms DyadicRank.StoredReserve.plan_eq
#print axioms DyadicRank.StoredReserve.plan_at
#print axioms DyadicRank.StoredReserve.checkEnd_eq
#print axioms DyadicRank.StoredReserve.check_spec
#print axioms DyadicRank.StoredReserve.sweepLoop_spec
#print axioms DyadicRank.StoredReserve.sweep_spec
#print axioms DyadicRank.StoredReserve.views_eq
#print axioms DyadicRank.StoredReserve.view_at
#print axioms DyadicRank.StoredReserve.zero_chunk
#print axioms DyadicRank.StoredReserve.zero_chunks
#print axioms DyadicRank.StoredReserve.reject
#print axioms DyadicRank.StoredReserve.install_spec
#print axioms DyadicRank.StoredReserve.reuse
#print axioms DyadicRank.StoredReserve.ready
#print axioms DyadicRank.StoredReserve.run_short
#print axioms DyadicRank.StoredReserve.run_spec
#print axioms DyadicRank.StoredReserve.select_eq
#print axioms DyadicRank.StoredReserve.locate_eq
#print axioms DyadicRank.StoredReserve.readAt_eq
#print axioms DyadicRank.StoredReserve.writeAt_eq
#print axioms DyadicRank.StoredReserve.installed
#print axioms DyadicRank.StoredReserve.Image.replace_word
#print axioms DyadicRank.StoredReserve.absolute_spec
#print axioms DyadicRank.StoredReserve.after_install
#print axioms DyadicRank.StoredReserve.execute_short
#print axioms DyadicRank.StoredReserve.execute_spec
#print axioms DyadicRank.StoredChoice.addTail_eq
#print axioms DyadicRank.StoredChoice.negTail_eq
#print axioms DyadicRank.StoredChoice.Emits.scan_eq
#print axioms DyadicRank.StoredChoice.Emits.write_eq
#print axioms DyadicRank.StoredChoice.Emits.same
#print axioms DyadicRank.StoredChoice.Fits.push
#print axioms DyadicRank.StoredChoice.Fits.space
#print axioms DyadicRank.StoredChoice.edges_eq
#print axioms DyadicRank.StoredChoice.bill_eq
#print axioms DyadicRank.StoredChoice.From.all
#print axioms DyadicRank.StoredChoice.From.next
#print axioms DyadicRank.StoredChoice.loop
#print axioms DyadicRank.StoredChoice.node
#print axioms DyadicRank.StoredChoice.build
#print axioms DyadicRank.StoredChoice.reduce
#print axioms DyadicRank.StoredChoice.tick_one
#print axioms DyadicRank.StoredChoice.Runs.drive_eq
#print axioms DyadicRank.StoredChoice.stream_spec
#print axioms DyadicRank.StoredChoice.Emits.measure
#print axioms DyadicRank.StoredChoice.Emits.cost_le
#print axioms DyadicRank.StoredChoice.issue_spec
#print axioms DyadicRank.StoredChoice.feed_eq
#print axioms DyadicRank.StoredChoice.deliver_spec
#print axioms DyadicRank.StoredLayer.flowCharge_le
#print axioms DyadicRank.StoredLayer.Trace.connect_eq
#print axioms DyadicRank.StoredLayer.flow_add
#print axioms DyadicRank.StoredLayer.shore_passes
#print axioms DyadicRank.StoredLayer.pair_passes
#print axioms DyadicRank.StoredLayer.issue_spec
#print axioms DyadicRank.StoredLayer.field_eq
#print axioms DyadicRank.StoredLayer.field_spec
#print axioms DyadicRank.StoredLayer.fill_floor
#print axioms DyadicRank.StoredLayer.call_floor
#print axioms DyadicRank.StoredLayer.acc_floor
#print axioms DyadicRank.StoredLayer.build_floor
#print axioms DyadicRank.StoredLayer.call_share
#print axioms DyadicRank.StoredLayer.provision_le
#print axioms DyadicRank.StoredLayer.bill_le
#print axioms DyadicRank.StoredLayer.leaf_le
#print axioms DyadicRank.StoredLayer.selected_reduction
#print axioms DyadicRank.StoredLayer.selected_eq
#print axioms DyadicRank.StoredLayer.selected_spec
#print axioms DyadicRank.StoredEdge.replay_le
#print axioms DyadicRank.StoredEdge.budget_le
#print axioms DyadicRank.StoredEdge.saved
#print axioms DyadicRank.StoredEdge.recycle_short
#print axioms DyadicRank.StoredEdge.recycle_spec
#print axioms DyadicRank.StoredEdge.capacity
#print axioms DyadicRank.StoredEdge.run_spec
#print axioms DyadicRank.StoredEdge.run_short
#print axioms DyadicRank.StoredAcquire.Fits.count
#print axioms DyadicRank.StoredAcquire.frame_short
#print axioms DyadicRank.StoredAcquire.frame_spec
#print axioms DyadicRank.StoredAcquire.frame_ok
#print axioms DyadicRank.StoredAcquire.good_spec
#print axioms DyadicRank.StoredAcquire.good_field
#print axioms DyadicRank.StoredAcquire.good_sound
#print axioms DyadicRank.StoredAcquire.validate_spec
#print axioms DyadicRank.StoredAcquire.weights_ok
#print axioms DyadicRank.StoredAcquire.weights_sound
#print axioms DyadicRank.StoredAcquire.stop_succ
#print axioms DyadicRank.StoredAcquire.grows
#print axioms DyadicRank.StoredAcquire.gate_spec
#print axioms DyadicRank.StoredAcquire.gate_ok
#print axioms DyadicRank.StoredAcquire.finish_spec
#print axioms DyadicRank.StoredAcquire.scan_spec
#print axioms DyadicRank.StoredAcquire.exact_stop
#print axioms DyadicRank.StoredAcquire.acquire_spec
#print axioms DyadicRank.StoredAcquire.fits_eq
#print axioms DyadicRank.StoredAcquire.fits_sound
#print axioms DyadicRank.StoredAcquire.dispatch_spec
#print axioms DyadicRank.StoredAcquire.run_spec
#print axioms DyadicRank.StoredCoeff.odd_spec
#print axioms DyadicRank.StoredCoeff.halve_spec
#print axioms DyadicRank.StoredCoeff.scaled_spec
#print axioms DyadicRank.StoredCoeff.lhs_spec
#print axioms DyadicRank.StoredCoeff.rhs_spec
#print axioms DyadicRank.StoredCoeff.out_spec
#print axioms DyadicRank.StoredCoeff.digits_spec
#print axioms DyadicRank.StoredCoeff.terms_spec
#print axioms DyadicRank.StoredCoeff.row_spec
#print axioms DyadicRank.StoredCoeff.before_spec
#print axioms DyadicRank.StoredCoeff.after_spec
#print axioms DyadicRank.StoredCoeff.gates_append
#print axioms DyadicRank.StoredCoeff.gates_tokens
#print axioms DyadicRank.StoredCoeff.gates_stream
#print axioms DyadicRank.StoredCoeff.rows_spec
#print axioms DyadicRank.StoredCoeff.supply_spec
#print axioms DyadicRank.StoredCoeff.field_eq
#print axioms DyadicRank.StoredCoeff.repeat_le
#print axioms DyadicRank.StoredCoeff.selected_spec
#print axioms DyadicRank.StoredTransit.dest_val
#print axioms DyadicRank.StoredTransit.offset_eq
#print axioms DyadicRank.StoredTransit.stop
#print axioms DyadicRank.StoredTransit.convert_eq
#print axioms DyadicRank.StoredTransit.put_eq
#print axioms DyadicRank.StoredTransit.scan_eq
#print axioms DyadicRank.StoredTransit.replay_eq
#print axioms DyadicRank.StoredTransit.fill_append
#print axioms DyadicRank.StoredTransit.close_eq
#print axioms DyadicRank.StoredTransit.same
#print axioms DyadicRank.StoredTransit.acc_slots
#print axioms DyadicRank.StoredTransit.build_slots
#print axioms DyadicRank.StoredTransit.scratch
#print axioms DyadicRank.StoredTransit.measure_eq
#print axioms DyadicRank.StoredTransit.half
#print axioms DyadicRank.StoredTransit.reuse
#print axioms DyadicRank.StoredTransit.size_eq
#print axioms DyadicRank.StoredTransit.fee_le
#print axioms DyadicRank.StoredTransit.wiring_le
#print axioms DyadicRank.StoredTransit.good
#print axioms DyadicRank.StoredTransit.signed
#print axioms DyadicRank.StoredTranslate.chain_run
#print axioms DyadicRank.StoredTranslate.Block.offset_eq
#print axioms DyadicRank.StoredTranslate.Block.within
#print axioms DyadicRank.StoredTranslate.Block.get_run
#print axioms DyadicRank.StoredTranslate.Block.put_run
#print axioms DyadicRank.StoredTranslate.write_run
#print axioms DyadicRank.StoredTranslate.writer_run
#print axioms DyadicRank.StoredTranslate.frame_edit
#print axioms DyadicRank.StoredTranslate.scan_run
#print axioms DyadicRank.StoredTranslate.stage_run
#print axioms DyadicRank.StoredTranslate.load_run
#print axioms DyadicRank.StoredTranslate.load_spec
#print axioms DyadicRank.StoredTranslate.seed_run
#print axioms DyadicRank.StoredTranslate.init_run
#print axioms DyadicRank.StoredTranslate.reset_run
#print axioms DyadicRank.StoredTranslate.point_run
#print axioms DyadicRank.StoredTranslate.point_spec
#print axioms DyadicRank.StoredTranslate.Runs.done
#print axioms DyadicRank.StoredTranslate.Runs.thenDo
#print axioms DyadicRank.StoredTranslate.Runs.more
#print axioms DyadicRank.StoredTranslate.Machine.reg_at
#print axioms DyadicRank.StoredTranslate.Machine.tape_at
#print axioms DyadicRank.StoredTranslate.Machine.update_tape
#print axioms DyadicRank.StoredTranslate.Machine.read_run
#print axioms DyadicRank.StoredTranslate.Machine.put_run
#print axioms DyadicRank.StoredTranslate.Machine.peek_run
#print axioms DyadicRank.StoredTranslate.Machine.save_run
#print axioms DyadicRank.StoredTranslate.Machine.issue_run
#print axioms DyadicRank.StoredTranslate.Machine.fetch_run
#print axioms DyadicRank.StoredTranslate.Machine.frame_run
#print axioms DyadicRank.StoredTranslate.Machine.rise_run
#print axioms DyadicRank.StoredTranslate.Machine.inc_run
#print axioms DyadicRank.StoredTranslate.Machine.propagate_run
#print axioms DyadicRank.StoredTranslate.Machine.pop_run
#print axioms DyadicRank.StoredTranslate.Machine.lower_run
#print axioms DyadicRank.StoredTranslate.play_run
#print axioms DyadicRank.StoredTranslate.allowance_le
#print axioms DyadicRank.StoredTranslate.run_local
#print axioms DyadicRank.StoredTranslate.run_spec
#print axioms DyadicRank.StoredTranslate.pins_spec
#print axioms DyadicRank.StoredTranslate.selected_spec
#print axioms DyadicRank.StoredTransit.pipe_run
#print axioms DyadicRank.StoredTransit.pipe_spec
#print axioms DyadicRank.StoredCapacity.descend_spec
#print axioms DyadicRank.StoredCapacity.radical_spec
#print axioms DyadicRank.StoredCapacity.fifth_cut
#print axioms DyadicRank.StoredCapacity.rank_cut
#print axioms DyadicRank.StoredCapacity.grid_cut
#print axioms DyadicRank.StoredCapacity.scales_spec
#print axioms DyadicRank.StoredCapacity.bus_spec
#print axioms DyadicRank.StoredCapacity.code_eq
#print axioms DyadicRank.StoredCapacity.plan_eq
#print axioms DyadicRank.StoredCapacity.spans_fit
#print axioms DyadicRank.StoredCapacity.fresh_eq
#print axioms DyadicRank.StoredCapacity.provision_spec
#print axioms DyadicRank.StoredCapacity.bill_eq
#print axioms DyadicRank.StoredCapacity.run_spec
#print axioms DyadicRank.StoredCapacity.add_rate
#print axioms DyadicRank.StoredCapacity.mul_rate
#print axioms DyadicRank.StoredCapacity.max_rate
#print axioms DyadicRank.StoredCapacity.linked_le
#print axioms DyadicRank.StoredCapacity.packet_le
#print axioms DyadicRank.StoredCapacity.route_le
#print axioms DyadicRank.StoredCapacity.directory_le
#print axioms DyadicRank.StoredCapacity.work_le
#print axioms DyadicRank.StoredCapacity.banks_le
#print axioms DyadicRank.StoredCapacity.total_le
#print axioms DyadicRank.StoredCapacity.total_bits
#print axioms DyadicRank.StoredCapacity.init_le
#print axioms DyadicRank.StoredOperand.scatter_spec
#print axioms DyadicRank.StoredOperand.read_spec
#print axioms DyadicRank.StoredOperand.probe_spec
#print axioms DyadicRank.StoredOperand.direct_spec
#print axioms DyadicRank.StoredOperand.extend_eq
#print axioms DyadicRank.StoredOperand.row_spec
#print axioms DyadicRank.StoredOperand.project_spec
#print axioms DyadicRank.StoredOperand.write_row
#print axioms DyadicRank.StoredOperand.fill_spec
#print axioms DyadicRank.StoredOperand.supply_spec
#print axioms DyadicRank.StoredOperand.count_eq
#print axioms DyadicRank.StoredOperand.select_eq
#print axioms DyadicRank.StoredOperand.install_spec
#print axioms DyadicRank.StoredOperand.head_spec
#print axioms DyadicRank.StoredOperand.indexed_spec
#print axioms DyadicRank.StoredOperand.short
#print axioms DyadicRank.StoredOperand.outgoing
#print axioms DyadicRank.StoredOperand.incoming
#print axioms DyadicRank.StoredOperand.writes_le
#print axioms DyadicRank.StoredOperand.budget_le
#print axioms DyadicRank.StoredOperand.doubled
#print axioms DyadicRank.StoredFinish.size_run
#print axioms DyadicRank.StoredFinish.sized
#print axioms DyadicRank.StoredFinish.Frontier.next
#print axioms DyadicRank.StoredFinish.sweep_run
#print axioms DyadicRank.StoredFinish.map_run
#print axioms DyadicRank.StoredFinish.valid
#print axioms DyadicRank.StoredFinish.update_eq
#print axioms DyadicRank.StoredFinish.final_eq
#print axioms DyadicRank.StoredFinish.turn_run
#print axioms DyadicRank.StoredFinish.blank
#print axioms DyadicRank.StoredFinish.initial
#print axioms DyadicRank.StoredFinish.scan_run
#print axioms DyadicRank.StoredFinish.compact_run
#print axioms DyadicRank.StoredFinish.finish_run
#print axioms DyadicRank.StoredFinish.read_run
#print axioms DyadicRank.StoredFinish.ports
#print axioms DyadicRank.StoredFinish.playback_good
#print axioms DyadicRank.StoredFinish.issue_good
#print axioms DyadicRank.StoredFinish.short
#print axioms DyadicRank.StoredFinish.signed_spec
#print axioms DyadicRank.StoredFinish.selected_spec
#print axioms DyadicRank.StoredFinish.wide_columns
#print axioms DyadicRank.StoredFinish.power_columns
#print axioms DyadicRank.StoredFinish.shared_columns
#print axioms DyadicRank.StoredFinish.site_columns
#print axioms DyadicRank.StoredFinish.turn_columns
#print axioms DyadicRank.StoredFinish.columns
#print axioms DyadicRank.StoredUniform.gates_exact
#print axioms DyadicRank.StoredUniform.pointers_exact
#print axioms DyadicRank.StoredUniform.tile_words
#print axioms DyadicRank.StoredUniform.tile_fit
#print axioms DyadicRank.StoredUniform.grid_fit
#print axioms DyadicRank.StoredUniform.long_le
#print axioms DyadicRank.StoredUniform.short_le
#print axioms DyadicRank.StoredUniform.body_le
#print axioms DyadicRank.StoredUniform.pair_bump
#print axioms DyadicRank.StoredUniform.pair_pull
#print axioms DyadicRank.StoredUniform.sweep_pair
#print axioms DyadicRank.StoredUniform.sweep_spec
#print axioms DyadicRank.StoredUniform.pin
#print axioms DyadicRank.StoredUniform.cross_le
#print axioms DyadicRank.StoredUniform.bodies_le
#print axioms DyadicRank.StoredUniform.root_le
#print axioms DyadicRank.StoredUniform.extra_le
#print axioms DyadicRank.StoredUniform.reserve_le
#print axioms DyadicRank.StoredOperand.paid_direct
#print axioms DyadicRank.StoredOperand.paid_outgoing
#print axioms DyadicRank.StoredOperand.paid_incoming
#print axioms DyadicRank.StoredOperand.choose_spec
#print axioms DyadicRank.StoredOperand.request_spec
#print axioms DyadicRank.StoredOperand.fetch_eq
#print axioms DyadicRank.StoredOperand.side_le
#print axioms DyadicRank.StoredOperand.emit_spec
#print axioms DyadicRank.StoredOperand.table_spec
#print axioms DyadicRank.StoredBit.cube_le
#print axioms DyadicRank.StoredBit.cubes_sum
#print axioms DyadicRank.StoredBit.cubes_le
#print axioms DyadicRank.StoredBit.batch_words
#print axioms DyadicRank.StoredBit.hits_le
#print axioms DyadicRank.StoredBit.split_steps
#print axioms DyadicRank.StoredBit.batches_le
#print axioms DyadicRank.StoredBit.levels_le
#print axioms DyadicRank.StoredBit.squares_le
#print axioms DyadicRank.StoredBit.split_words
#print axioms DyadicRank.StoredBit.words_le
#print axioms DyadicRank.StoredBit.levelSteps_eq
#print axioms DyadicRank.StoredBit.grid_le
#print axioms DyadicRank.StoredBit.steps_levels
#print axioms DyadicRank.StoredBit.words_levels
#print axioms DyadicRank.StoredBit.words_square
#print axioms DyadicRank.StoredBit.frames_le
#print axioms DyadicRank.StoredBit.root_frames
#print axioms DyadicRank.StoredBit.half_le
#print axioms DyadicRank.StoredBit.pair_key_lt
#print axioms DyadicRank.StoredBit.hit_key_lt
#print axioms DyadicRank.StoredBit.hit_key_div
#print axioms DyadicRank.StoredBit.hit_key_mod
#print axioms DyadicRank.StoredBit.same_column
#print axioms DyadicRank.StoredBit.start_perm
#print axioms DyadicRank.StoredBit.start_inv
#print axioms DyadicRank.StoredBit.start_keys
#print axioms DyadicRank.StoredBit.start_targets
#print axioms DyadicRank.StoredBit.start_bounds
#print axioms DyadicRank.StoredBit.start_null
#print axioms DyadicRank.StoredBit.length_perm
#print axioms DyadicRank.StoredBit.length_inv
#print axioms DyadicRank.StoredBit.length_keys
#print axioms DyadicRank.StoredBit.length_targets
#print axioms DyadicRank.StoredBit.length_bounds
#print axioms DyadicRank.StoredBit.length_null
#print axioms DyadicRank.StoredBit.fit
#print axioms DyadicRank.StoredBit.within
#print axioms DyadicRank.StoredBit.disjoint
#print axioms DyadicRank.StoredBit.sort_fit
#print axioms DyadicRank.StoredBit.passes_le
#print axioms DyadicRank.StoredBit.moves_le
#print axioms DyadicRank.StoredBit.clog_cover
#print axioms DyadicRank.StoredBit.passes_clog
#print axioms DyadicRank.StoredBit.moves_clog
#print axioms DyadicRank.StoredBit.inverse_eq
#print axioms DyadicRank.StoredBit.add_columns
#print axioms DyadicRank.StoredBit.mul_columns
#print axioms DyadicRank.StoredBit.div_columns
#print axioms DyadicRank.StoredBit.inv_columns
#print axioms DyadicRank.StoredBit.width_bounds
#print axioms DyadicRank.StoredBit.add_le
#print axioms DyadicRank.StoredBit.mul_le
#print axioms DyadicRank.StoredBit.div_le
#print axioms DyadicRank.StoredBit.inverse_le
#print axioms DyadicRank.StoredBit.access_eq
#print axioms DyadicRank.StoredBit.reverseAccesses_eq
#print axioms DyadicRank.StoredBit.record_accesses
#print axioms DyadicRank.StoredBit.four_pow
#print axioms DyadicRank.StoredBit.gridRate_zero
#print axioms DyadicRank.StoredBit.grid_bound
#print axioms DyadicRank.StoredBit.rate_bound
#print axioms DyadicRank.StoredBit.extraRate_bound
#print axioms DyadicRank.StoredBit.heapRate_le
#print axioms DyadicRank.StoredBit.reserve_bound
#print axioms DyadicRank.StoredBit.mul_pow
#print axioms DyadicRank.StoredBit.total_le
#print axioms DyadicRank.StoredBit.step_le
#print axioms DyadicRank.StoredBit.opened_le
#print axioms DyadicRank.StoredBit.mem_partitions
#print axioms DyadicRank.StoredBit.partitions_nodup
#print axioms DyadicRank.StoredBit.charge_list
#print axioms DyadicRank.StoredBit.partitions_le
#print axioms DyadicRank.StoredBit.Shape.log_min
#print axioms DyadicRank.StoredBit.Shape.digit_value
#print axioms DyadicRank.StoredBit.Shape.digit_sum
#print axioms DyadicRank.StoredBit.Shape.digit_power
#print axioms DyadicRank.StoredBit.Shape.count_le
#print axioms DyadicRank.StoredBit.Shape.limit_eq
#print axioms DyadicRank.StoredBit.Shape.limit_le
#print axioms DyadicRank.StoredBit.Shape.digits_le
#print axioms DyadicRank.StoredBit.Shape.screened_eq
#print axioms DyadicRank.StoredBit.Shape.screened_length
#print axioms DyadicRank.StoredBit.Shape.screened_fit
#print axioms DyadicRank.StoredBit.Shape.prefix_fit
#print axioms DyadicRank.StoredBit.Shape.screen_range
#print axioms DyadicRank.StoredBit.Shape.cells_cover
#print axioms DyadicRank.StoredBit.Shape.data_le
#print axioms DyadicRank.StoredBit.Shape.prefix_digits
#print axioms DyadicRank.StoredBit.Shape.cells_digits
#print axioms DyadicRank.StoredBit.Shape.unit_le
#print axioms DyadicRank.StoredBit.Shape.precision_pos
#print axioms DyadicRank.StoredBit.Shape.bit_cursor
#print axioms DyadicRank.StoredBit.Shape.cursor_cover
#print axioms DyadicRank.StoredBit.Shape.key_fit
#print axioms DyadicRank.StoredBit.Shape.crt_width
#print axioms DyadicRank.StoredBit.Shape.crt_fit
#print axioms DyadicRank.StoredBit.Shape.tariff_le
#print axioms DyadicRank.StoredBit.Shape.mark_width
#print axioms DyadicRank.StoredBit.Shape.mark_columns
#print axioms DyadicRank.StoredBit.Shape.rounds_le
#print axioms DyadicRank.StoredBit.Shape.budget_le
#print axioms DyadicRank.StoredBit.Shape.budget_bits
#print axioms DyadicRank.StoredBit.Heap.cursor_eq
#print axioms DyadicRank.StoredBit.Heap.below
#print axioms DyadicRank.StoredBit.Heap.fresh
#print axioms DyadicRank.StoredBit.Heap.differential_eq
#print axioms DyadicRank.StoredBit.Heap.extend_valid
#print axioms DyadicRank.StoredBit.Heap.emit_valid
#print axioms DyadicRank.StoredBit.Heap.input_unchanged
#print axioms DyadicRank.StoredBit.Heap.keep_links
#print axioms DyadicRank.StoredBit.Heap.record_lt
#print axioms DyadicRank.StoredBit.Heap.emit_links
#print axioms DyadicRank.StoredBit.Heap.record_count
#print axioms DyadicRank.StoredBit.Heap.walk_spec
#print axioms DyadicRank.StoredBit.Heap.backward_spec
#print axioms DyadicRank.StoredBit.Heap.backward_pin
#print axioms DyadicRank.StoredBit.Heap.products_le
#print axioms DyadicRank.StoredBit.Heap.traffic_le
#print axioms DyadicRank.StoredBit.Shape.ledger_le
#print axioms DyadicRank.StoredBit.Shape.traffic_bound
#print axioms DyadicRank.StoredBit.Job.read_eq
#print axioms DyadicRank.StoredBit.Shape.recover_eq
#print axioms DyadicRank.StoredBit.Shape.addressable
#print axioms DyadicRank.StoredBit.Shape.linked_bits
#print axioms DyadicRank.StoredBit.sortCharge_le
#print axioms DyadicRank.StoredBit.Shape.grouped_le
#print axioms DyadicRank.StoredBit.Shape.grouped_bits
#print axioms DyadicRank.StoredBit.Mix.below_opened
#print axioms DyadicRank.StoredBit.Mix.opened_mem
#print axioms DyadicRank.StoredBit.Mix.block_succ
#print axioms DyadicRank.StoredBit.Mix.mu_blocks
#print axioms DyadicRank.StoredBit.Mix.old_iff
#print axioms DyadicRank.StoredBit.Mix.new_ok
#print axioms DyadicRank.StoredBit.Mix.count_sum
#print axioms DyadicRank.StoredBit.Mix.old_sum
#print axioms DyadicRank.StoredBit.Mix.children_sum
#print axioms DyadicRank.StoredBit.Mix.generation_sum
#print axioms DyadicRank.StoredBit.Mix.cancel
#print axioms DyadicRank.StoredBit.Mix.step_legal
#print axioms DyadicRank.StoredBit.Mix.step_old
#print axioms DyadicRank.StoredBit.Mix.step_out
#print axioms DyadicRank.StoredBit.Mix.step_cost
#print axioms DyadicRank.StoredBit.Mix.combine_inputs
#print axioms DyadicRank.StoredBit.Mix.combine_cost
#print axioms DyadicRank.StoredBit.Mix.combine_spec
#print axioms DyadicRank.StoredBit.Mix.weighted_sum
#print axioms DyadicRank.StoredBit.Mix.finish_cost
#print axioms DyadicRank.StoredBit.Mix.finish_spec
#print axioms DyadicRank.StoredBit.Mix.recover_distinct
#print axioms DyadicRank.StoredBit.Pattern.separated
#print axioms DyadicRank.StoredBit.Pattern.distinct_iff
#print axioms DyadicRank.StoredBit.Pattern.tighten
#print axioms DyadicRank.StoredBit.Pattern.lengths
#print axioms DyadicRank.StoredBit.Pattern.distinct_mass
#print axioms DyadicRank.StoredBit.Pattern.branch_mass
#print axioms DyadicRank.StoredBit.Pattern.distinct_target
#print axioms DyadicRank.StoredBit.Pattern.radius_le
#print axioms DyadicRank.StoredBit.Stream.probes
#print axioms DyadicRank.StoredBit.Stream.set_spec
#print axioms DyadicRank.StoredBit.Stream.write_spec
#print axioms DyadicRank.StoredBit.Stream.start_le
#print axioms DyadicRank.StoredBit.Stream.cursor_pos
#print axioms DyadicRank.StoredBit.Stream.top_lt
#print axioms DyadicRank.StoredBit.Stream.bounds
#print axioms DyadicRank.StoredBit.Stream.old
#print axioms DyadicRank.StoredBit.Stream.leaves_live
#print axioms DyadicRank.StoredBit.Stream.old_value
#print axioms DyadicRank.StoredBit.Stream.old_mark
#print axioms DyadicRank.StoredBit.Stream.insert_leaf
#print axioms DyadicRank.StoredBit.Stream.valid
#print axioms DyadicRank.StoredBit.Stream.initial
#print axioms DyadicRank.StoredBit.Stream.weighted
#print axioms DyadicRank.StoredBit.Stream.header_eq
#print axioms DyadicRank.StoredBit.Stream.View.read
#print axioms DyadicRank.StoredBit.Stream.View.keep
#print axioms DyadicRank.StoredBit.Stream.View.change
#print axioms DyadicRank.StoredBit.Stream.fields_length
#print axioms DyadicRank.StoredBit.Stream.fields_eq
#print axioms DyadicRank.StoredBit.Stream.fields_fit
#print axioms DyadicRank.StoredBit.Stream.place
#print axioms DyadicRank.StoredBit.Stream.Watch.bump_spec
#print axioms DyadicRank.StoredBit.Stream.decode_tag
#print axioms DyadicRank.StoredBit.Stream.pull_spec
#print axioms DyadicRank.StoredBit.Stream.info
#print axioms DyadicRank.StoredBit.Stream.fill_spec
#print axioms DyadicRank.StoredBit.Stream.back_spec
#print axioms DyadicRank.StoredBit.Stream.play_spec
#print axioms DyadicRank.StoredBit.Stream.add_mark
#print axioms DyadicRank.StoredBit.Stream.total_cost
#print axioms DyadicRank.StoredBit.Stream.total_spec
#print axioms DyadicRank.StoredBit.Stream.total_distinct
#print axioms DyadicRank.StoredBit.Pins.visit_spec
#print axioms DyadicRank.StoredBit.Pins.scalar_valid
#print axioms DyadicRank.StoredBit.Pins.site_step
#print axioms DyadicRank.StoredBit.Pins.site_spec
#print axioms DyadicRank.StoredBit.Pins.Matches.next
#print axioms DyadicRank.StoredBit.Pins.scan_spec
#print axioms DyadicRank.StoredBit.Shape.pinScan_spec
#print axioms DyadicRank.StoredBit.Shape.pinRead_eq
#print axioms DyadicRank.StoredBit.Shape.pinRead_jobs
#print axioms DyadicRank.StoredBit.Shape.pinRead_marked
#print axioms DyadicRank.StoredBit.Shape.pinCursor
#print axioms DyadicRank.StoredBit.Shape.word_fit
#print axioms DyadicRank.StoredBit.Shape.pairs_eq
#print axioms DyadicRank.StoredBit.Shape.serve
#print axioms DyadicRank.StoredBit.Stream.price_le
#print axioms DyadicRank.StoredBit.Shape.transfer_le
#print axioms DyadicRank.StoredBit.Shape.stream_budget
#print axioms DyadicRank.StoredBit.Pins.digitFees
#print axioms DyadicRank.StoredBit.Pins.charge_le
#print axioms DyadicRank.StoredBit.Shape.pinCharge_eq
#print axioms DyadicRank.StoredBit.Shape.pinCharge_le
#print axioms DyadicRank.StoredBit.Shape.pin_bits
#print axioms DyadicRank.StoredBit.Shape.combined_bits
#print axioms DyadicRank.StoredBit.Shape.graph_pins
#print axioms DyadicRank.StoredWalk.mem_unique
#print axioms DyadicRank.StoredWalk.unique_nodup
#print axioms DyadicRank.StoredWalk.mem_hits
#print axioms DyadicRank.StoredWalk.scan_size
#print axioms DyadicRank.StoredWalk.hits_le
#print axioms DyadicRank.StoredWalk.hits_nodup
#print axioms DyadicRank.StoredWalk.mem_mids
#print axioms DyadicRank.StoredWalk.mids_nodup
#print axioms DyadicRank.StoredWalk.mem_keys
#print axioms DyadicRank.StoredWalk.keys_nodup
#print axioms DyadicRank.StoredWalk.middle_spec
#print axioms DyadicRank.StoredWalk.key_spec
#print axioms DyadicRank.StoredWalk.volume_step
#print axioms DyadicRank.StoredWalk.volume_bins
#print axioms DyadicRank.StoredWalk.keys_le
#print axioms DyadicRank.StoredWalk.total_mono
#print axioms DyadicRank.StoredWalk.survey
#print axioms DyadicRank.StoredWalk.end_bound
#print axioms DyadicRank.StoredWalk.port_live
#print axioms DyadicRank.StoredWalk.emit_count
#print axioms DyadicRank.StoredWalk.prior
#print axioms DyadicRank.StoredWalk.input_read
#print axioms DyadicRank.StoredWalk.emit_spec
#print axioms DyadicRank.StoredWalk.addr_fit
#print axioms DyadicRank.StoredWalk.addr_eq
#print axioms DyadicRank.StoredWalk.chain_fits
#print axioms DyadicRank.StoredWalk.branch_fits
#print axioms DyadicRank.StoredWalk.mono_count
#print axioms DyadicRank.StoredWalk.choice_count
#print axioms DyadicRank.StoredWalk.term_count
#print axioms DyadicRank.StoredWalk.row_count
#print axioms DyadicRank.StoredWalk.chain_append
#print axioms DyadicRank.StoredWalk.branch_count
#print axioms DyadicRank.StoredWalk.branch_bound
#print axioms DyadicRank.StoredWalk.directory
#print axioms DyadicRank.StoredWalk.build_count
#print axioms DyadicRank.StoredWalk.build_bound
#print axioms DyadicRank.StoredWalk.build_spec
#print axioms DyadicRank.StoredWalk.Jet.times_assoc
#print axioms DyadicRank.StoredWalk.Jet.times_plus
#print axioms DyadicRank.StoredWalk.Jet.plus_times
#print axioms DyadicRank.StoredWalk.Jet.sum_append
#print axioms DyadicRank.StoredWalk.Jet.prod_append
#print axioms DyadicRank.StoredWalk.Jet.sum_flat
#print axioms DyadicRank.StoredWalk.Jet.sum_times
#print axioms DyadicRank.StoredWalk.Jet.prepend
#print axioms DyadicRank.StoredWalk.Jet.retain
#print axioms DyadicRank.StoredWalk.Jet.retain_sum
#print axioms DyadicRank.StoredWalk.load_site
#print axioms DyadicRank.StoredWalk.mono_eval
#print axioms DyadicRank.StoredWalk.choice_eval
#print axioms DyadicRank.StoredWalk.term_eval
#print axioms DyadicRank.StoredWalk.branch_eval
#print axioms DyadicRank.StoredWalk.assigned_roles
#print axioms DyadicRank.StoredWalk.roles_nodup
#print axioms DyadicRank.StoredWalk.word_nodup
#print axioms DyadicRank.StoredWalk.reduce_op
#print axioms DyadicRank.StoredWalk.read_reduce
#print axioms DyadicRank.StoredWalk.marked_source
#print axioms DyadicRank.StoredWalk.in_fiber
#print axioms DyadicRank.StoredWalk.in_names
#print axioms DyadicRank.StoredWalk.decode_nonempty
#print axioms DyadicRank.StoredWalk.together
#print axioms DyadicRank.StoredWalk.decode_nodup
#print axioms DyadicRank.StoredWalk.decode_size
#print axioms DyadicRank.StoredWalk.prefix_bound
#print axioms DyadicRank.StoredWalk.prefix_spec
#print axioms DyadicRank.StoredWalk.work_info
#print axioms DyadicRank.StoredWalk.work_nodup
#print axioms DyadicRank.StoredWalk.endpoints
#print axioms DyadicRank.StoredWalk.assignments_nodup
#print axioms DyadicRank.StoredWalk.words_once
#print axioms DyadicRank.StoredWalk.encoded
#print axioms DyadicRank.StoredWalk.label_iff
#print axioms DyadicRank.StoredWalk.all_roles
#print axioms DyadicRank.StoredWalk.represent
#print axioms DyadicRank.StoredWalk.encode_inj
#print axioms DyadicRank.StoredWalk.cover
#print axioms DyadicRank.StoredWalk.site_iff
#print axioms DyadicRank.StoredWalk.arcs_le
#print axioms DyadicRank.StoredWalk.walks_degree
#print axioms DyadicRank.StoredWalk.walks_le
#print axioms DyadicRank.StoredWalk.setup_le
#print axioms DyadicRank.StoredWalk.visits_le
#print axioms DyadicRank.StoredWalk.need_le
#print axioms DyadicRank.StoredWalk.charge_le
#print axioms DyadicRank.StoredWalk.room_le
#print axioms DyadicRank.StoredWalk.ledger_fit
#print axioms DyadicRank.StoredWalk.universal_fit
#print axioms DyadicRank.StoredWalk.port_fit
#print axioms DyadicRank.StoredWalk.port_inj
#print axioms DyadicRank.StoredWalk.input_cases
#print axioms DyadicRank.StoredWalk.load_mark
#print axioms DyadicRank.StoredWalk.initial_cursor
#print axioms DyadicRank.StoredWalk.initial_legal
#print axioms DyadicRank.StoredWalk.initial_spec
#print axioms DyadicRank.StoredWalk.slots_eq
#print axioms DyadicRank.StoredWalk.seed_spec
#print axioms DyadicRank.StoredWalk.lookup_hit
#print axioms DyadicRank.StoredWalk.source_spec
#print axioms DyadicRank.StoredWalk.cursor_eq
#print axioms DyadicRank.StoredWalk.leaves_eq
#print axioms DyadicRank.StoredWalk.live_eq
#print axioms DyadicRank.StoredWalk.translate_legal
#print axioms DyadicRank.StoredWalk.translate_read
#print axioms DyadicRank.StoredWalk.translate_mod
#print axioms DyadicRank.StoredWalk.translate_source
#print axioms DyadicRank.StoredWalk.ends_label
#print axioms DyadicRank.StoredWalk.slot_label
#print axioms DyadicRank.StoredWalk.compatible_iff
#print axioms DyadicRank.StoredWalk.loose_iff
#print axioms DyadicRank.StoredWalk.grouped_iff
#print axioms DyadicRank.StoredWalk.weight_encode
#print axioms DyadicRank.StoredWalk.mass_eq
#print axioms DyadicRank.StoredWalk.plan_site
#print axioms DyadicRank.StoredWalk.plan_prefix
#print axioms DyadicRank.StoredWalk.plan_need
#print axioms DyadicRank.StoredWalk.room_cells
#print axioms DyadicRank.StoredWalk.plan_cells
#print axioms DyadicRank.StoredWalk.direct_pins
#print axioms DyadicRank.StoredWalk.answer_eq
#print axioms DyadicRank.StoredWalk.sum_answers
#print axioms DyadicRank.StoredWalk.initial_counts
#print axioms DyadicRank.StoredWalk.body_counts
#print axioms DyadicRank.StoredWalk.total_counts
#print axioms DyadicRank.StoredWalk.program_counts
#print axioms DyadicRank.StoredWalk.price_eq
#print axioms DyadicRank.StoredWalk.service_le
#print axioms DyadicRank.StoredWalk.round_le
#print axioms DyadicRank.StoredWalk.count_prec
#print axioms DyadicRank.StoredWalk.coarse_le
#print axioms DyadicRank.StoredWalk.fine_le
#print axioms DyadicRank.StoredWalk.Stamp.sweep_cons
#print axioms DyadicRank.StoredWalk.Stamp.stamp_read
#print axioms DyadicRank.StoredWalk.Stamp.preserve
#print axioms DyadicRank.StoredWalk.Stamp.sweep_spec
#print axioms DyadicRank.StoredWalk.Stamp.pack_spec
#print axioms DyadicRank.StoredWalk.Stamp.compact_spec
#print axioms DyadicRank.StoredWalk.Stamp.fits
#print axioms DyadicRank.StoredWalk.Stamp.setup_eq
#print axioms DyadicRank.StoredWalk.File.put_read
#print axioms DyadicRank.StoredWalk.File.no_self
#print axioms DyadicRank.StoredWalk.File.squeeze_eq
#print axioms DyadicRank.StoredWalk.File.collect_spec
#print axioms DyadicRank.StoredWalk.File.rows_spec
#print axioms DyadicRank.StoredWalk.Stamp.offset_zero
#print axioms DyadicRank.StoredWalk.Stamp.segment
#print axioms DyadicRank.StoredWalk.Stamp.bounds
#print axioms DyadicRank.StoredWalk.Stamp.recover_eq
#print axioms DyadicRank.StoredWalk.Stamp.degree_eq
#print axioms DyadicRank.StoredWalk.Stamp.tally_spec
#print axioms DyadicRank.StoredWalk.Stamp.flat_degree
#print axioms DyadicRank.StoredWalk.Stamp.measure_eq
#print axioms DyadicRank.StoredWalk.Stamp.unique_id
#print axioms DyadicRank.StoredWalk.Stamp.row_recover
#print axioms DyadicRank.StoredWalk.Stamp.walks_recover
#print axioms DyadicRank.StoredWalk.Stamp.build_recover
#print axioms DyadicRank.StoredWalk.File.signed_encode
#print axioms DyadicRank.StoredWalk.File.Valid.count
#print axioms DyadicRank.StoredWalk.File.Valid.read
#print axioms DyadicRank.StoredWalk.File.plan_recover
#print axioms DyadicRank.StoredWalk.File.Valid.frame
#print axioms DyadicRank.StoredWalk.File.Valid.edge_count
#print axioms DyadicRank.StoredWalk.File.Valid.pins
#print axioms DyadicRank.StoredWalk.File.Valid.total
#print axioms DyadicRank.StoredWalk.smallRate_le
#print axioms DyadicRank.StoredWalk.tariff_prec
#print axioms DyadicRank.StoredWalk.fields_fit
#print axioms DyadicRank.StoredWalk.priced_le
#print axioms DyadicRank.StoredWalk.log_bound
#print axioms DyadicRank.StoredWalk.File.Valid.result
#print axioms DyadicRank.StoredReuse.first_lt
#print axioms DyadicRank.StoredReuse.linked.keep
#print axioms DyadicRank.StoredReuse.link_step
#print axioms DyadicRank.StoredReuse.pass_spec
#print axioms DyadicRank.StoredReuse.link_unique
#print axioms DyadicRank.StoredReuse.restored
#print axioms DyadicRank.StoredWalk.Bucket.chain.keep
#print axioms DyadicRank.StoredWalk.Bucket.chain.succ
#print axioms DyadicRank.StoredWalk.Bucket.insert_spec
#print axioms DyadicRank.StoredWalk.Bucket.clear_spec
#print axioms DyadicRank.StoredWalk.Bucket.boot
#print axioms DyadicRank.StoredWalk.Bucket.scan_spec
#print axioms DyadicRank.StoredWalk.Bucket.follow_spec
#print axioms DyadicRank.StoredWalk.Bucket.drain_spec
#print axioms DyadicRank.StoredWalk.Bucket.compact_spec
#print axioms DyadicRank.StoredWalk.Bucket.ingest_spec
#print axioms DyadicRank.StoredWalk.Bucket.rows_spec
#print axioms DyadicRank.StoredWalk.Bucket.run_eq
#print axioms DyadicRank.StoredWalk.Bucket.pins
#print axioms DyadicRank.StoredWalk.Bucket.widths
#print axioms DyadicRank.StoredWalk.Bucket.addressable
#print axioms DyadicRank.StoredWalk.Bucket.probes_eq
#print axioms DyadicRank.StoredWalk.Bucket.probes_le
#print axioms DyadicRank.StoredWalk.Bucket.saved
#print axioms DyadicRank.StoredWalk.Bucket.price_eq
#print axioms DyadicRank.StoredWalk.Bucket.result
#print axioms DyadicRank.StoredWalk.Bucket.word_window
#print axioms DyadicRank.StoredWalk.Bucket.clear_window
#print axioms DyadicRank.StoredWalk.Bucket.insert_window
#print axioms DyadicRank.StoredWalk.Bucket.growth
#print axioms DyadicRank.StoredWalk.Bucket.scan_window
#print axioms DyadicRank.StoredWalk.Bucket.frame
#print axioms DyadicRank.StoredReuse.Machine.slot_end
#print axioms DyadicRank.StoredReuse.Machine.last_lt
#print axioms DyadicRank.StoredReuse.Machine.spaced.min
#print axioms DyadicRank.StoredReuse.Machine.Head.keep
#print axioms DyadicRank.StoredReuse.Machine.Head.turn
#print axioms DyadicRank.StoredReuse.Machine.legal_tail
#print axioms DyadicRank.StoredReuse.Machine.cursor_le
#print axioms DyadicRank.StoredReuse.Machine.Ready.keep
#print axioms DyadicRank.StoredReuse.Machine.head_fit
#print axioms DyadicRank.StoredReuse.Machine.install_spec
#print axioms DyadicRank.StoredReuse.Machine.Trace.read
#print axioms DyadicRank.StoredReuse.Machine.Trace.keep
#print axioms DyadicRank.StoredReuse.Machine.Trace.change
#print axioms DyadicRank.StoredReuse.Machine.reads_eq
#print axioms DyadicRank.StoredReuse.Machine.compute_eq
#print axioms DyadicRank.StoredReuse.Machine.storeRise_spec
#print axioms DyadicRank.StoredReuse.Machine.rise_spec
#print axioms DyadicRank.StoredReuse.Machine.Off.adjoint
#print axioms DyadicRank.StoredReuse.Machine.above
#print axioms DyadicRank.StoredReuse.Machine.gates
#print axioms DyadicRank.StoredReuse.Machine.forward_spec
#print axioms DyadicRank.StoredReuse.Machine.Trace.add
#print axioms DyadicRank.StoredReuse.Machine.Trace.pullAt_spec
#print axioms DyadicRank.StoredReuse.Machine.adjust_spec
#print axioms DyadicRank.StoredReuse.Machine.fall_eq
#print axioms DyadicRank.StoredReuse.Machine.fall_spec
#print axioms DyadicRank.StoredReuse.Machine.products_cons
#print axioms DyadicRank.StoredReuse.Machine.sweep_cons
#print axioms DyadicRank.StoredReuse.Machine.reverse_spec
#print axioms DyadicRank.StoredReuse.Machine.play_spec
#print axioms DyadicRank.StoredReuse.Machine.input_leaf
#print axioms DyadicRank.StoredReuse.Machine.pin_spec
#print axioms DyadicRank.StoredReuse.Machine.fill_above
#print axioms DyadicRank.StoredReuse.Machine.same_cursor
#print axioms DyadicRank.StoredReuse.Machine.same_layout
#print axioms DyadicRank.StoredReuse.Machine.reload
#print axioms DyadicRank.StoredReuse.Machine.sizes
#print axioms DyadicRank.StoredReuse.Machine.pair_count
#print axioms DyadicRank.StoredReuse.Machine.descriptor_count
#print axioms DyadicRank.StoredReuse.Machine.fee_le
#print axioms DyadicRank.StoredReuse.Machine.port_legal
#print axioms DyadicRank.StoredReuse.Machine.calls_spec
#print axioms DyadicRank.StoredReuse.Machine.run_spec
#print axioms DyadicRank.StoredBit.FastLoop.volume_append
#print axioms DyadicRank.StoredBit.FastLoop.selects.smaller_pool
#print axioms DyadicRank.StoredBit.FastLoop.smaller.join
#print axioms DyadicRank.StoredBit.FastLoop.inspect_size
#print axioms DyadicRank.StoredBit.FastLoop.inspect_key
#print axioms DyadicRank.StoredBit.FastLoop.empty_bounds
#print axioms DyadicRank.StoredBit.FastLoop.Bounds.append
#print axioms DyadicRank.StoredBit.FastLoop.one_bounds
#print axioms DyadicRank.StoredBit.FastLoop.Bounds.support_le
#print axioms DyadicRank.StoredBit.FastLoop.halves
#print axioms DyadicRank.StoredBit.FastLoop.half_size
#print axioms DyadicRank.StoredBit.FastLoop.issue_good
#print axioms DyadicRank.StoredBit.FastLoop.leaf_good
#print axioms DyadicRank.StoredBit.FastLoop.merge_good
#print axioms DyadicRank.StoredBit.FastLoop.merge_end
#print axioms DyadicRank.StoredBit.FastLoop.column_bounds
#print axioms DyadicRank.StoredBit.FastLoop.tree_bounds
#print axioms DyadicRank.StoredBit.FastLoop.rescan_slot
#print axioms DyadicRank.StoredBit.FastLoop.tree_end
#print axioms DyadicRank.StoredBit.FastLoop.transfer_le
#print axioms DyadicRank.StoredBit.FastLoop.meter_le
#print axioms DyadicRank.StoredBit.FastLoop.meter_sum
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.runs_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.columns_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.scan_spec
#print axioms DyadicRank.StoredBit.FastLoop.bounds
#print axioms DyadicRank.StoredBit.FastLoop.bounded
#print axioms DyadicRank.StoredBit.FastLoop.localFee_le
#print axioms DyadicRank.StoredBit.FastLoop.fee_le
#print axioms DyadicRank.StoredBit.FastLoop.priced_bits
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pick_selects
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pick_meter
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.measured
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.program_bits
#print axioms DyadicRank.StoredReuse.Machine.prime_spec
#print axioms DyadicRank.StoredReuse.Machine.budget_bits
#print axioms DyadicRank.StoredBit.FastLoop.peak_merge
#print axioms DyadicRank.StoredBit.FastLoop.peak_tree
#print axioms DyadicRank.StoredBit.FastLoop.peak_spec
#print axioms DyadicRank.StoredReuse.Machine.observed_bits
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.power_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.inverse_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.difference
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.read_cell
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.initial
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.advance
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.head_mem
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.blocks
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.whole
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.column_perm
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.single
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.fibre_sum
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.fold_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.dot
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.sample_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.clear_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.sizes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.norm_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.fixed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.hits_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.save_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.with_spare
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.word_lt
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.word_inj
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.bit_bounds
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.bit_inj
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.zero_enough
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.lift_enough
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.retire
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.label_lt
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.missing
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.start_cover
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pass_cover
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.clear_cover
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.transformed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.correct
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.from_keys
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.unguarded
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.batch_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.load_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.trace_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.transfers
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.together
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.each
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.square_index
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.save_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.seek_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.hits_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.load_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.trace_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.traffic_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.correct_row
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.replay_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.row_mem
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rows_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rows_mono
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rows_join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rank_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rank_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.basis_of
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.picked
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.emit_exact
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.merge_rank
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.interpolate
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.factor
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pos_finRange
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.interval_all
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pos_left
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.pos_right
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Interval.split
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Interval.shore
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rational_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.modular_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.direction
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.tree_rank
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.generated_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.observed_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.peak_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.ordered_simple
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.vertex_list
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.vertex_inj
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.ordered_mem
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.volume_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rename_cut
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.rename_bound
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.ordered_bound
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.grid
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.screened_peak
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.ranked_bits
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.doubled_volume
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.doubled_rank
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.doubled_grid
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Steps.thenDo
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.paint
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.sweep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Local.chain
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Local.square
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.reset_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.hit_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.value_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.rows_order
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.grid_order
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.erase_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.normal_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Fixed.join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Fixed.prev
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Local.fixed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Entry.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.commit_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.skipped
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.no_pivot
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.found
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.File.copy
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.File.rest
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.next_hit
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.consume_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.flatten_empty
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.gather_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Names.copy
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.empty
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.program_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.put_image
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.simulate
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.startup_safe
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.initialize_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.File.fits
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Output.readback
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.price
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.run_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.basis
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.recover_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.packed_factor
#print axioms DyadicRank.StoredLift.flow_old
#print axioms DyadicRank.StoredLift.flow_valid
#print axioms DyadicRank.StoredLift.flow_leaf
#print axioms DyadicRank.StoredLift.flow_pair
#print axioms DyadicRank.StoredLift.skip_literals
#print axioms DyadicRank.StoredLift.ports_spec
#print axioms DyadicRank.StoredLift.ports_read
#print axioms DyadicRank.StoredLift.ports_live
#print axioms DyadicRank.StoredLift.substitute
#print axioms DyadicRank.StoredLift.query_live
#print axioms DyadicRank.StoredLift.query_length
#print axioms DyadicRank.StoredLift.dot_pair
#print axioms DyadicRank.StoredLift.dot_reply
#print axioms DyadicRank.StoredLift.apply_append
#print axioms DyadicRank.StoredLift.scatter_spec
#print axioms DyadicRank.StoredLift.scatter_size
#print axioms DyadicRank.StoredLift.unused
#print axioms DyadicRank.StoredLift.member_iff
#print axioms DyadicRank.StoredLift.tangent_at
#print axioms DyadicRank.StoredLift.tangent_active
#print axioms DyadicRank.StoredLift.distribute_dot
#print axioms DyadicRank.StoredLift.pull_spec
#print axioms DyadicRank.StoredLift.packet_spec
#print axioms DyadicRank.StoredLift.fits
#print axioms DyadicRank.StoredLift.one_word
#print axioms DyadicRank.StoredLift.scale_spec
#print axioms DyadicRank.StoredLift.combine_spec
#print axioms DyadicRank.StoredLift.controller
#print axioms DyadicRank.StoredLift.weights_at
#print axioms DyadicRank.StoredLift.cancel
#print axioms DyadicRank.StoredLift.graph
#print axioms DyadicRank.StoredLift.signed_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.Packed.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.file_read
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.of_file
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.search_probes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.probes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.ordered
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.absent
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.search_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.query_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Segment.first
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Segment.rest
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.choose_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Segment.advance
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.placed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.drain_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.combine_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.copy_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.packed_cons
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.packed_append
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.empty
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.Produced.join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Band.refl
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Band.trans
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Band.widen
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.Band.of_writes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.split
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.pair_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.small
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.join_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.divide_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.payload_cons
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.visit_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.row_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.serial_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.Produced.header
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.pool_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Emit.run_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.collect_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.to_file
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.loaded
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.pool_end
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.place_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Sort.select_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.one_cost
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.selector_join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.extras
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.grid_cost_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.inspect_hit
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.key_hit
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Lookup.entry
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.pos_succ
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.mono
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.paint_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.zero_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.sum_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.dot_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.put_keeps
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.execute_keeps
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.trace_keys
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.kept_keys
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.Sources.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.read_end
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.supply
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.adjust_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.update_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.walk_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.row_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.line_succ
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.line_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.fill_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.table_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.solve_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.factor_bank
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.fromRows_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.log_bound
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.row_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.sort_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.scan_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.budget_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.bill_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.partition
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.treeBill_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.ranked
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.allowance_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.combined_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project.both_hosts
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.Index.restrict
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.Index.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.blocked
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.scatter_cell
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.build_cells
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.build_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.inside
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.scatter_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.Table.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.replace_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.piece_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.sift_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.mem_sift
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.sift_nodup
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.clean_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.clean_mem
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.compact_simple
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.compact_volume
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.compact_panel
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.push_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.scan_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.payload_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.row_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.fee_add
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.room
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.output_end
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.run_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.positioned_volume
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.positioned_host
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.positioned_bound
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.expanded_volume
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.expanded_bound
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Raw.fee_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.volume_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.serial_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.rows_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.gather_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.numbers_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.index_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.orderRows_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.volume_sub
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.hits_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.peak_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.Room.restrict
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.Room.high
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.names_packed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.keep_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.relocate_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.charge_join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.charge_one
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.layers_join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.layers_empty
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.node_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.leaf_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.combined_basis
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.branch_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.descend_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.supply_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.factor_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.prepare
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.fromRaw_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.rate
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.charge_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.layers_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.ends_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.direction_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.totalPrice_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.aggregate_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Pool.both_hosts
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.prepare_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.consecutive
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.slice_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Label.call_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.word_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.prepend
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.copy_probes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.copy_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.packed
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.read
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.search
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.matches_copy
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.matrix_copy
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.packet_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.line_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.keys_end
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.save_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.valid
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.ids_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.raw_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.dir_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.size
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Ready.keep
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Ready.bounds
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.issue_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.run_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.halves_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.shore_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.cuts_count
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.safe_cuts
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.price_cuts
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.space_cuts
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.count
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.enough
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.all_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.old_pos
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.extra_pos
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.first_cons
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.source_cons
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.front_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.fan_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.second_cons
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.back_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.serial_append
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.split_file
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.source_size
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.entries
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.file_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.twin_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.order_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double.build_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.raw_stop
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.ids_raw
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.host_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.plan_size
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.plan_dir
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.double_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.width_bounds
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.fits
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.scan_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Stored.scan_end
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.multiply
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.query_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.locate_packet
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.reserve_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.capacity_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Plan.charge_le
#print axioms DyadicRank.StoredBody.index_lt
#print axioms DyadicRank.StoredBody.loc_fit
#print axioms DyadicRank.StoredBody.formula_fits
#print axioms DyadicRank.StoredBody.generate_spec
#print axioms DyadicRank.StoredBody.factor_count
#print axioms DyadicRank.StoredBody.piece_count
#print axioms DyadicRank.StoredBody.jobs_count
#print axioms DyadicRank.StoredBody.formula_count
#print axioms DyadicRank.StoredBody.generate_count
#print axioms DyadicRank.StoredBody.size_le
#print axioms DyadicRank.StoredBody.lower_cursor
#print axioms DyadicRank.StoredBody.lower_spaced
#print axioms DyadicRank.StoredBody.input_slot
#print axioms DyadicRank.StoredBody.lower_live
#print axioms DyadicRank.StoredBody.lower_legal
#print axioms DyadicRank.StoredBody.supplied_program
#print axioms DyadicRank.StoredBody.program_cursor
#print axioms DyadicRank.StoredBody.cast_op
#print axioms DyadicRank.StoredBody.lower_read
#print axioms DyadicRank.StoredBody.program_read
#print axioms DyadicRank.StoredBody.split_index
#print axioms DyadicRank.StoredBody.load_at
#print axioms DyadicRank.StoredBody.load_original
#print axioms DyadicRank.StoredBody.load_copy
#print axioms DyadicRank.StoredBody.load_unused
#print axioms DyadicRank.StoredBody.scalar_sum
#print axioms DyadicRank.StoredBody.accepts_iff
#print axioms DyadicRank.StoredBody.scalar_mass
#print axioms DyadicRank.StoredBody.marked_mass
#print axioms DyadicRank.StoredBody.names_perm
#print axioms DyadicRank.StoredBody.members_eq
#print axioms DyadicRank.StoredBody.number_inv
#print axioms DyadicRank.StoredBody.number_at
#print axioms DyadicRank.StoredBody.mark_at
#print axioms DyadicRank.StoredBody.bundle_mark
#print axioms DyadicRank.StoredBody.endpoint_mark
#print axioms DyadicRank.StoredBody.middle_mark
#print axioms DyadicRank.StoredBody.ends_eval
#print axioms DyadicRank.StoredBody.factor_open
#print axioms DyadicRank.StoredBody.factor_shut
#print axioms DyadicRank.StoredBody.reorder
#print axioms DyadicRank.StoredBody.blocks_perm
#print axioms DyadicRank.StoredBody.rows_eval
#print axioms DyadicRank.StoredBody.piece_eval
#print axioms DyadicRank.StoredBody.formula_eval
#print axioms DyadicRank.StoredBody.masses
#print axioms DyadicRank.StoredBody.grouped_program
#print axioms DyadicRank.StoredBody.residue
#print axioms DyadicRank.StoredBody.member_bound
#print axioms DyadicRank.StoredBody.fiber_sum
#print axioms DyadicRank.StoredBody.member_sum
#print axioms DyadicRank.StoredBody.row_volume
#print axioms DyadicRank.StoredBody.distribute_length
#print axioms DyadicRank.StoredBody.word_length
#print axioms DyadicRank.StoredBody.factors_fit
#print axioms DyadicRank.StoredBody.scatter_fit
#print axioms DyadicRank.StoredBody.distribute_fit
#print axioms DyadicRank.StoredBody.combined
#print axioms DyadicRank.StoredBody.offset_lt
#print axioms DyadicRank.StoredBody.offset_eq
#print axioms DyadicRank.StoredBody.reset_spec
#print axioms DyadicRank.StoredBody.deposit_size
#print axioms DyadicRank.StoredBody.deposit_read
#print axioms DyadicRank.StoredBody.key_fit
#print axioms DyadicRank.StoredBody.pack_spec
#print axioms DyadicRank.StoredBody.site_room
#print axioms DyadicRank.StoredBody.finish_spec
#print axioms DyadicRank.StoredBody.result_eq
#print axioms DyadicRank.StoredBody.emit_products
#print axioms DyadicRank.StoredBody.factor_products
#print axioms DyadicRank.StoredBody.piece_products
#print axioms DyadicRank.StoredBody.formula_products
#print axioms DyadicRank.StoredBody.program_counts
#print axioms DyadicRank.StoredBody.ports_length
#print axioms DyadicRank.StoredBody.moves_eq
#print axioms DyadicRank.StoredBody.round_moves
#print axioms DyadicRank.StoredBody.moves_exact
#print axioms DyadicRank.StoredBody.service_le
#print axioms DyadicRank.StoredBody.scan_spec
#print axioms DyadicRank.StoredBody.read_eq
#print axioms DyadicRank.StoredBody.position_lt
#print axioms DyadicRank.StoredBody.feed_at
#print axioms DyadicRank.StoredBody.frame_spec
#print axioms DyadicRank.StoredBody.cells_le
#print axioms DyadicRank.StoredBody.capacity_le
#print axioms DyadicRank.StoredBody.bits_le
#print axioms DyadicRank.StoredBody.addressable
#print axioms DyadicRank.StoredBody.certificate
#print axioms DyadicRank.StoredBody.output_spec
#print axioms DyadicRank.StoredBody.Input.generate_recover
#print axioms DyadicRank.StoredBody.Input.run_eq
#print axioms DyadicRank.StoredBody.Input.answer_eq
#print axioms DyadicRank.StoredBody.Input.solve_spec
#print axioms DyadicRank.StoredBody.scanPrice_eq
#print axioms DyadicRank.StoredBody.fee_mono
#print axioms DyadicRank.StoredBody.scanPrice_le
#print axioms DyadicRank.StoredBody.round_le
#print axioms DyadicRank.StoredBody.coarse_le
#print axioms DyadicRank.StoredBody.fine_le
#print axioms DyadicRank.StoredBody.log_bound
#print axioms DyadicRank.StoredBody.Runs.group_fit
#print axioms DyadicRank.StoredBody.Runs.expr_fits
#print axioms DyadicRank.StoredBody.Runs.block_count
#print axioms DyadicRank.StoredBody.Runs.push_count
#print axioms DyadicRank.StoredBody.Runs.count_eq
#print axioms DyadicRank.StoredBody.Runs.count_le
#print axioms DyadicRank.StoredBody.Runs.split_sum
#print axioms DyadicRank.StoredBody.Runs.push_eval
#print axioms DyadicRank.StoredBody.Runs.expr_eval
#print axioms DyadicRank.StoredBody.Runs.valid
#print axioms DyadicRank.StoredBody.Runs.cursor_eq
#print axioms DyadicRank.StoredBody.Runs.simulate
#print axioms DyadicRank.StoredBody.Runs.grouped_make
#print axioms DyadicRank.StoredBody.Runs.span_le
#print axioms DyadicRank.StoredBody.Runs.room_le
#print axioms DyadicRank.StoredBody.Runs.fits
#print axioms DyadicRank.StoredBody.Runs.shared_spec
#print axioms DyadicRank.StoredBody.position_onto
#print axioms DyadicRank.StoredBody.packed_eq
#print axioms DyadicRank.StoredBody.finish_eq
#print axioms DyadicRank.StoredBody.visit_congr
#print axioms DyadicRank.StoredBody.turn_congr
#print axioms DyadicRank.StoredBody.chain_eq
#print axioms DyadicRank.StoredBody.series_spec
#print axioms DyadicRank.StoredBody.series_read
#print axioms DyadicRank.StoredBody.Input.staged_eq
#print axioms DyadicRank.StoredBody.Input.staged_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.size
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.get
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.probes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.unpack_cost
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Segment.length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Segment.bounds
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Segment.split
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Inverse.root
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Inverse.lt
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Inverse.mem
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.strip_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.offset_lt
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.rank_le
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.product
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.panel_eq
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.entry
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Cursor.pop
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.Cursor.skip
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.scan_append
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.jobs
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.load_next
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.load_probes
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.zeros_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.tip
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.combine_words
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.join
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.load_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.root_cursor
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.root
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.cache_inverse
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.cache_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.capture_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.generate_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.write_spec
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.input_length
#print axioms DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained.input_bound
#print axioms DyadicRank.StoredRetained.dual_add
#print axioms DyadicRank.StoredRetained.dual_mul
#print axioms DyadicRank.StoredRetained.sum_chain
#print axioms DyadicRank.StoredRetained.prod_chain
#print axioms DyadicRank.StoredRetained.contraction_eq
#print axioms DyadicRank.StoredRetained.old_middle
#print axioms DyadicRank.StoredRetained.extra_middle
#print axioms DyadicRank.StoredRetained.kernel_factor
#print axioms DyadicRank.StoredRetained.pair_piece
#print axioms DyadicRank.StoredRetained.inactive_pair
#print axioms DyadicRank.StoredRetained.row_jobs
#print axioms DyadicRank.StoredRetained.flat_jobs
#print axioms DyadicRank.StoredRetained.dense_formula
#print axioms DyadicRank.StoredRetained.copy_zero
#print axioms DyadicRank.StoredRetained.load_formula
#print axioms DyadicRank.StoredRetained.contraction_formula
#print axioms DyadicRank.StoredRetained.grouped
#print axioms DyadicRank.StoredRetained.Lower.start_addr
#print axioms DyadicRank.StoredRetained.Lower.step_here
#print axioms DyadicRank.StoredRetained.Lower.step_other
#print axioms DyadicRank.StoredRetained.Lower.size_spec
#print axioms DyadicRank.StoredRetained.Lower.prior
#print axioms DyadicRank.StoredRetained.Lower.dest
#print axioms DyadicRank.StoredRetained.Lower.fresh
#print axioms DyadicRank.StoredRetained.Lower.Match.legal_step
#print axioms DyadicRank.StoredRetained.Lower.Match.advance
#print axioms DyadicRank.StoredRetained.Lower.Match.run
#print axioms DyadicRank.StoredRetained.Lower.start_match
#print axioms DyadicRank.StoredRetained.literals_fit
#print axioms DyadicRank.StoredRetained.literals_spec
#print axioms DyadicRank.StoredRetained.visit_store
#print axioms DyadicRank.StoredRetained.emitted
#print axioms DyadicRank.StoredRetained.independent
#print axioms DyadicRank.StoredRetained.sites_terms
#print axioms DyadicRank.StoredRetained.result
#print axioms DyadicRank.StoredRetained.emit_grouped
#print axioms DyadicRank.StoredRetained.Lower.port_lt
#print axioms DyadicRank.StoredRetained.Lower.ports_eq
#print axioms DyadicRank.StoredRetained.Lower.build_match
#print axioms DyadicRank.StoredRetained.Lower.supplied_plan
#print axioms DyadicRank.StoredRetained.Lower.plan_value
#print axioms DyadicRank.StoredRetained.Lower.plan_size
#print axioms DyadicRank.StoredRetained.Lower.room_mono
#print axioms DyadicRank.StoredRetained.lowered
#print axioms DyadicRank.StoredRetained.Input.compile_spec
#print axioms DyadicRank.StoredRetained.Input.family_at
#print axioms DyadicRank.StoredRetained.Input.measured
#print axioms DyadicRank.StoredRetained.Input.odd
#print axioms DyadicRank.StoredRetained.Input.extent_le
#print axioms DyadicRank.StoredRetained.Input.reserve_le
#print axioms DyadicRank.StoredRetained.Input.certificate
#print axioms DyadicRank.StoredRetained.Input.signed
#print axioms DyadicRank.StoredRetained.ready
#print axioms DyadicRank.StoredRetained.Input.moves_le
#print axioms DyadicRank.StoredRetained.Input.series_cost
#print axioms DyadicRank.StoredRetained.Input.scan_le
#print axioms DyadicRank.StoredRetained.Input.costs_at
#print axioms DyadicRank.StoredRetained.Input.sum_bound
#print axioms DyadicRank.StoredRetained.Input.pass_cost
#print axioms DyadicRank.StoredRetained.Input.issue_plan
#print axioms DyadicRank.StoredRetained.Input.issue_extent
#print axioms DyadicRank.StoredRetained.Input.issue_count
#print axioms DyadicRank.StoredRetained.Input.issue_peak
#print axioms DyadicRank.StoredRetained.Input.issue_cost
#print axioms DyadicRank.StoredRetained.Input.playback_eq
#print axioms DyadicRank.StoredRetained.Input.deliver_eq
#print axioms DyadicRank.StoredRetained.answers_eq
#print axioms DyadicRank.StoredRetained.solve

open Lean

#eval show CoreM Unit from do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`MathProofs.DyadicRank).isPrefixOf m then
      modules := modules + 1
      for n in data.constNames do
        let some info := env.find? n | throwError "Missing declaration {n} in {m}"
        if info.isTheorem then theorems := theorems + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "{n} in {m} relies on {ax}"
          used := used.insert ax
        checked := checked + 1
      IO.println s!"{m} {data.constNames.size}"
  unless modules == 2446 && checked > 0 do
    throwError "Unexpected scope: {modules} modules with {checked} declarations"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.size} NONSTANDARD=0"
