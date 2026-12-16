import Lean.Util.CollectAxioms
import MathProofs.DyadicRank

/-! Statement checks on neighbor-set inputs and an exhaustive declaration audit. -/
open DyadicRank
open scoped Classical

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
  unless modules == 91 && checked > 0 do
    throwError "Unexpected scope: {modules} modules with {checked} declarations"
  IO.println s!"MODULES={modules} DECLARATIONS={checked} THEOREMS={theorems}"
  IO.println s!"AXIOMS={used.size} NONSTANDARD=0"
