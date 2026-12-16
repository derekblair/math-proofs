# Dyadic cut rank and parallel paths

[Paper](../../preprints/dyadic-rank/paper.pdf) · [Lean entry point](../MathProofs/DyadicRank.lean) · [Audit](../DyadicRankAudit.lean) · [Verification and open claims](../../VERIFY-182.md)

**Partial verification of PR #182.** Lean routes unsorted lists into tries, generates prime tables, selects basis rows from shared overlaps and stores signed projection arrays for reuse across primes. It proves signed parallel-path and biclique counts on this representation. It also proves a separate enumerative profile algorithm and bit-column identities. The fast bit times from raw lists remain open. In particular the reference compiler enumerates assignments and the rational pivot scan has no sparse time guarantee.

## Reading the statements

Import `MathProofs.DyadicRank`. All results except the four-cycle block lemmas are in namespace `DyadicRank`. A vertex type has `Fintype` and decidable equality. An `Order` is a duplicate-free list covering this type. Its order determines every bisection. The path and copy statements use finite neighbor sets. The raw input statements use lists, allowing repetitions without multiplicity. A simple undirected host has no self-memberships and has symmetric membership.

| File | Checked result | Interpretation |
|---|---|---|
| [TaggedBlock](../MathProofs/DyadicRank/TaggedBlock.lean) | `DyadicCycleCount.occupiedMixedTrace` | The two original semiring lemmas now apply to the entries of XB and BY with both tag sets computed by image. The given cut entries must have the form β(aᵢ,bⱼ). |
| [Fourth](../MathProofs/DyadicRank/Fourth.lean) | `DyadicCycleCount.fourth_trace` | The full fourth-trace split for symmetric diagonal blocks over the rationals. Grouping then applies directly to its mixed product. |
| [Cuts](../MathProofs/DyadicRank/Cuts.lean) | rank_cut, outgoing_child, outgoing_product, outgoing_path | Masking outside a rectangle preserves its rectangular rank. Outgoing rank adds across products. Multiplication by a diagonal cannot increase it. |
| [Contraction](../MathProofs/DyadicRank/Contraction.lean) | factor_exists, coord_bound, balanced_eq | The factors from the pivot scan give exactly rank-many columns. If each rank is at most R, a group of s paths has at most Rˢ coordinates. Pairing weighted moments gives the full directed cross sum. Zero ranks and empty groups are included. |
| [Layout](../MathProofs/DyadicRank/Layout.lean) | path_width, dyadic_eq | A path of ℓ edges has directed sibling ranks at most ℓHr if all original sibling ranks are at most r. H is the ceiling base-two logarithm of the order length. Both orientations are evaluated and the Boolean flag controls equal endpoints. |
| [Paths](../MathProofs/DyadicRank/Paths.lean) | parallel_literal | For each labeled path with ℓ−1 internal weights, an assignment is a function on Fin (ℓ−1). The sum includes all collisions. Three paths give a theta pattern when at most one is a single edge. |
| [Bicliques](../MathProofs/DyadicRank/Bicliques.lean) | inj_step, biclique_literal | For length-two paths on a loopless host, remove equal endpoints. Inserting a new middle role either leaves it free or subtracts a coincidence with one injectively placed tail role. This computes signed labeled injections without needing a partition library. |
| [Copies](../MathProofs/DyadicRank/Copies.lean) | biclique_copies | In a linearly ordered symmetric loopless host, unit weights give 2·p! times the number of choices of x < y and a p-subset of common neighbors. The two-vertex shore is distinguished. For p ≥ 3 it is identifiable by the degrees in the selected edge set. |
| [Cycles](../MathProofs/DyadicRank/Cycles.lean) | fullSupport_eq, cycles_literal | A closed path with k−1 internal weights tests the support of all k departures. Alternating deletion within k-subsets keeps precisely the injective tuples. This is a reference formula with binomial(n,k)·2ᵏ terms. |
| [Schedule](../MathProofs/DyadicRank/Schedule.lean) | charge_le, theta_exponent, treeCharge_le | For p ≥ 2, w ≥ 2 and R ≥ 1, the three proposed local charge expressions sum to at most HnRᵉ. Here e = p − ⌊p/2⌋(3−w). This theorem concerns those expressions alone. |

## Discovery, arithmetic and profiles

| File | Checked result | Interpretation |
|---|---|---|
| [Discovery](../MathProofs/DyadicRank/Discovery.lean) | residual_rank_lt, recover_spec, raw_rank | Scan the supplied order, emit a single outer product per nonzero pivot and subtract it. The sum recovers every entry and the list length equals the actual rectangular cut rank. No rank or basis is supplied. |
| [Apply](../MathProofs/DyadicRank/Apply.lean) | Patch.apply_bound, Patch.path_apply | Both orientations and diagonal leaves implement a full matrix-vector product. Charging one projection and one scatter per term costs at most 4n(1+Hr) scalar operations. Substitute ℓHr for r for a path of length ℓ. Setup and storage are separate. |
| [Tiles](../MathProofs/DyadicRank/Tiles.lean) | treeTiles_le | Rounding both tile dimensions raises the bound for a single schedule per split to 4HnRᵉ, given a charge dʷ per tile. |
| [SmallPrimes](../MathProofs/DyadicRank/SmallPrimes.lean) | enough_primes, excluded_le, prime_bound, primes_spec | Select k distinct primes avoiding a positive D by bounded search. For q equal to k plus the ceiling binary log of D, the upper limit is 8(q+1)(⌈log₂(q+1)⌉+1). |
| [Reconstruction](../MathProofs/DyadicRank/Reconstruction.lean) | signedCRT_exact, reconstruct_exact | Shift by B, combine residues with product exceeding 2B, and shift back. Covers the full signed interval, including B=0. |
| [Gram](../MathProofs/DyadicRank/Gram.lean) | Gram.gram_rank, Gram.scaled, Gram.cap_bits, Gram.good_det, Gram.crt_exact | A spanning set of rows suffices for an adjugate-scaled factor identity. Determinant and adjugate entries of a bounded integer matrix have signed reconstruction certificates. A prime avoiding the determinant preserves nonsingularity. |
| [Profiles](../MathProofs/DyadicRank/Profiles.lean) | Tape.sweep_correct, Tape.sweep_cost | Reverse accumulation through overwriting register instructions agrees with dual-number differentiation over any commutative ring. The joint forward and reverse sweep uses at most five ring operations per instruction. |
| [Enumeration](../MathProofs/DyadicRank/Enumeration.lean) | Tape.compile_correct, Tape.compile_length, Tape.conditioned, Tape.profiles_eq | Compile a sum of square-free monomials with two scratch registers. A shared reverse sweep and one multiplication per input return all conditioned sums. The general theorem accepts any circuit with the same dual-number semantics. |
| [Raw](../MathProofs/DyadicRank/Raw.lean) | Raw.mem_maps, Raw.mass_bound, Raw.reverse_cost, Raw.output_exact | From required edges and unsorted lists, the reference specification recovers signed integer labeled homomorphism or injection totals and every role/vertex profile. The program has 1+(h+2)A instructions for h roles and A admissible assignments. |
| [Bits](../MathProofs/DyadicRank/Bits.lean) | Bits.plus_spec, Bits.times_spec, Raw.residue_count | For 0<p≤2ᵇ, modular addition and multiplication use 2(b+1) and 4b(b+1) full-adder columns. The prime count is bounded by 2+h(⌈log₂ n⌉+a) for weights of magnitude at most 2ᵃ. |
| [Orbits](../MathProofs/DyadicRank/Orbits.lean) | bicliqueCount_eq, Necklace.normalization, Necklace.count_eq | Divide the unit biclique numerator by 2·p! for copies with a distinguished two-vertex shore. Each valid injective cyclic ordering of k≥3 roles on a symmetric host has 2k distinct presentations. The raw unit total divided by 2k counts rotation and reversal orbits. |
| [Networks](../MathProofs/DyadicRank/Networks.lean) | Net.kernel_eq, Net.scalar_eq, Net.requests_width | Evaluate any two-terminal series-parallel expression by weighted series multiplication and pointwise products. For each requested kernel, sibling rank is bounded by C(1+Hr)ᵏ, with C fixed by the expression. The exponent starts at one, takes the maximum in series and adds in parallel. At a parallel root the scalar contraction needs only the larger child exponent. |
| [Binary](../MathProofs/DyadicRank/Binary.lean) | Binary.tags, Binary.occupied, Binary.walsh_eq, Binary.work_eq, Binary.eval_hist | Binary rank d gives at most 2ᵈ distinct rows and at most 2ᵈ distinct columns and dot-product tags by a basis. The Walsh recursion gives the integer histogram identity with d·2ᵈ additions and subtractions for shared subarrays. |

## From repeated neighbor entries to signed totals

| File | Checked result | Interpretation |
|---|---|---|
| [RowScan](../MathProofs/DyadicRank/RowScan.lean) | Pivot.selected, Pivot.witness | Scan a rectangular matrix over a field. Retain original row identifiers spanning the rows with cardinality equal to rank. A second scan supplies a nonsingular minor of that size. |
| [ModularRank](../MathProofs/DyadicRank/ModularRank.lean) | Pivot.reduction_le, Pivot.detects, Pivot.modularRows_spec | Reduction of integer entries cannot raise rank. Some tested prime preserves a maximal minor. A largest selection over the tested primes is a rational row basis. |
| [Sparse](../MathProofs/DyadicRank/Sparse.lean) | Sparse.gram_eq, Sparse.keep_spec, Sparse.merge | Compute Gram entries by support overlap. Selecting Gram rows preserves the span of the original binary rows, including at a merge. |
| [MergeTree](../MathProofs/DyadicRank/MergeTree.lean) | Sparse.tree_basis, Sparse.plan_bound | A balanced plan records the candidate IDs of every merge. Bound the total support probes and assigned modular elimination prices for this plan. |
| [Projection](../MathProofs/DyadicRank/Projection.lean) | Sparse.numerator_bound, Sparse.table_eq, Sparse.factor | Reconstruct a cross Gram times an adjugate by signed CRT. Its product with the original basis rows is the entire input matrix scaled by the nonzero Gram determinant. |
| [ProjectionCost](../MathProofs/DyadicRank/ProjectionCost.lean) | Sparse.factorPrice_le | Combine the row plan with overlap probes and padded products for projection. The adjugate itself has no assigned price here. |
| [Hierarchy](../MathProofs/DyadicRank/Hierarchy.lean) | Hier.mv_ok, Hier.flip_ok, Hier.update_ok | Apply, transpose and update two directed lists of factors per split over a commutative ring. Propagate additions through descendants and add into the leaf accumulator. |
| [Product](../MathProofs/DyadicRank/Product.lean) | Hier.product_ok | Use child applications for the two cross products and low-rank corrections for both diagonal blocks. |
| [ProductCost](../MathProofs/DyadicRank/ProductCost.lean) | Hier.product_mixed, Hier.build_product | Widths a and b at depth H yield width at most a+Hb. For a,b≤r the scalar operation estimate is n times 2+H(2r(2+H(4r+1))+4r²+2r), sharing projections. |
| [FromLists](../MathProofs/DyadicRank/FromLists.lean) | Sparse.asStrip_ok, Sparse.over_fits, Sparse.raw_product | Construct the two directions directly from neighbor lists. The same numerators and basis rows work in fields in which the denominator survives. |
| [Routing](../MathProofs/DyadicRank/Routing.lean) | Sparse.arcs_split, Sparse.totalPrice | Charge the actual restricted supports over the entire tree. Their total size is bounded by raw list length even with duplicates. Forming the supports has a separate cost. |
| [Weighted](../MathProofs/DyadicRank/Weighted.lean) | Hier.stored_kernel, Hier.raw_path | Transpose the path and multiply on the right by a row-scaled transposed adjacency. Width is at most r+kHr after k internal roles. |
| [Moments](../MathProofs/DyadicRank/Moments.lean) | Hier.dimensions, Hier.rectangle_eq | Use the stored columns directly, allowing linear dependence. A j-path group has at most Rʲ coordinates at width R. Small rectangles use direct reconstruction. |
| [StoredCount](../MathProofs/DyadicRank/StoredCount.lean) | Hier.raw_parallel, Hier.raw_biclique | Starting with raw lists, get the literal signed parallel-path and injective biclique sums over the rationals by traversing stored factors. |
| [MomentCost](../MathProofs/DyadicRank/MomentCost.lean) | Hier.rectCost_le | Bound feature and dot operations, combining entries, and the padded square charges for all three size cases. |
| [Traversal](../MathProofs/DyadicRank/Traversal.lean) | Hier.traversal_le, Hier.work_le | Add both orientations and the dense leaves to the prices of sparse preprocessing and weighted paths over a field. |
| [Denominators](../MathProofs/DyadicRank/Denominators.lean) | Sparse.common_bits, Sparse.build_mod | The product D of all final absolute Gram determinants is positive with ceiling logarithm bounded by 2nH². Every prime avoiding D works throughout the hierarchy. |
| [IntegerCount](../MathProofs/DyadicRank/IntegerCount.lean) | Hier.total_parallel, Hier.total_bound, Hier.fieldRun_eq, Hier.exactRun_eq | If h roles have integer weights bounded by M, reconstruct the signed parallel-path sum from prime-field traversals at radius (nM)ʰ. |
| [Budget](../MathProofs/DyadicRank/Budget.lean) | Hier.chosen_le, Hier.signed_schedule | Joint exactness and total price for every path count over the selected moduli. The price uses a square-product and modular rank charge of dʷ at dimension d. See the verification record for the omissions in this model. |

## From lists to dictionaries and word arithmetic

| File | Checked result | Interpretation |
|---|---|---|
| [KeyTrie](../MathProofs/DyadicRank/KeyTrie.lean) | Route.Trie.read_put, Route.Trie.put_size | Fixed-depth binary trie reads and writes distinguish all Fin n keys. A write copies at most H+1 positions. |
| [Bucket](../MathProofs/DyadicRank/Bucket.lean) | Route.pack_spec, Route.pack_space, Route.hits_spec | Scan the input, suppress duplicate keys and count intersections with H+1 adder columns per key. |
| [RouteBlock](../MathProofs/DyadicRank/RouteBlock.lean) | Route.panel_spec, Route.query_eq | A mask selects the destination shore. Row and key fetches give the exact integer Gram entries. |
| [RouteTree](../MathProofs/DyadicRank/RouteTree.lean) | Route.order_cost, Route.materialize_eq | Routed panels recover the stored field hierarchy. The scan bound counts every list entry at every level. |
| [Access](../MathProofs/DyadicRank/Access.lean) | Route.queries_le | Sum row fetches and dictionary steps over the selected Gram batches and final projection of one rectangle. |
| [RouteBudget](../MathProofs/DyadicRank/RouteBudget.lean) | Route.trace_le, Route.routed_total | Bound the logical record budget across the tree. The modular run with routed field factors recovers the signed total. |
| [WordField](../MathProofs/DyadicRank/WordField.lean) | Bits.reciprocal_spec, Bits.reduce_spec, Bits.cell_spec | Repeated squaring implements inversion of a nonzero prime-field word. Signed reduction and an elimination cell have explicit adder costs. |
| [WordRank](../MathProofs/DyadicRank/WordRank.lean) | Bits.pivot_spec, Bits.select_spec | Scan rows and update the full residual with one shared inverse per successful pivot. The result matches the original IDs and rank even for singular inputs. |
| [WordBasis](../MathProofs/DyadicRank/WordBasis.lean) | Bits.cubic, Bits.gramTrials_spec | Every prime trial is bounded at exponent three including reduction from integers. The selected Gram IDs match Sparse.keep. |
| [WordPlan](../MathProofs/DyadicRank/WordPlan.lean) | Bits.tree_price, Bits.word_basis | The word scan, iterated bottom up on its own pivot IDs, gives a basis with an arithmetic charge controlled by the merge plan. |
| [WordRoute](../MathProofs/DyadicRank/WordRoute.lean) | Route.selectPanel_spec, Route.order_selection | Use trie dot products as inputs to word elimination. Bound reduction, zero-test and elimination charges across the order at w=3. |
| [WordProduct](../MathProofs/DyadicRank/WordProduct.lean) | Bits.multiplyAdd_spec, Bits.tile_cubic | Accumulate a product into a residue matrix, allowing empty and partial tiles. This covers the classical cubic arithmetic kernel. |
| [Division](../MathProofs/DyadicRank/Division.lean) | Bits.divide_spec | High bits first, compute quotient and remainder with one trial subtraction per input bit. |
| [SieveTree](../MathProofs/DyadicRank/SieveTree.lean) | Sieve.visit_eq, Sieve.visit_const | The signed recurrence agrees with the rational sieve. Counting before cancellation gives p! leaves. |
| [SieveExact](../MathProofs/DyadicRank/SieveExact.lean) | Sieve.literal, Sieve.normalized_eq | At each leaf use off-diagonal modular traversal and reconstruct over the integers. The result is the literal signed injection sum. |
| [SieveBudget](../MathProofs/DyadicRank/SieveBudget.lean) | Sieve.terminal_le, Sieve.all_calls | Sum assigned prices and merge and combination operations across all branches, including singleton path calls. |
| [EdgeCopies](../MathProofs/DyadicRank/EdgeCopies.lean) | Sieve.edges_inj, Sieve.normalized_edges | On a symmetric loopless host, recover the two hubs from the symmetric edge relation for p≥3. |
| [Normalize](../MathProofs/DyadicRank/Normalize.lean) | Sieve.numerator_le, Sieve.finish_spec | Bound the bit length of the unit numerator and divide it by 2·p! with zero remainder. The quotient counts distinct edge sets. |
| [Accumulator](../MathProofs/DyadicRank/Accumulator.lean) | Sieve.subtotals, Sieve.accumulator | A common magnitude bound covers every recursive subtotal and every partial sum of merged branches. |

## Reverse storage and the fourth trace

| File | Checked result | Interpretation |
|---|---|---|
| [ReverseStack](../MathProofs/DyadicRank/ReverseStack.lean) | Tape.storage, Tape.stacked_conditioned | A forward scan saves one frame with at most two old operands per instruction. Replaying the frames computes all conditioned entries given a correct circuit over dual numbers. |
| [StoredDual](../MathProofs/DyadicRank/StoredDual.lean) | Hier.dual_fits, Hier.dual_count | Lift the fixed host factors at a good prime. All dual-number inputs give the literal kernel sum with the same width and no division in the dual ring. |
| [FourWalks](../MathProofs/DyadicRank/FourWalks.lean) | Four.trace_eq, Four.injective_sum | The fourth trace expands into four-step walks. On a loopless host, excluding equal opposite vertices leaves the labeled four-cycles. |
| [Correction](../MathProofs/DyadicRank/Correction.lean) | Four.corrected | On symmetric loopless lists, subtract twice the squared-degree sum and add back the degree sum. Dividing by eight gives the normalized orbit count. |
| [CycleKernel](../MathProofs/DyadicRank/CycleKernel.lean) | CycleKernel.pattern_turn, CycleKernel.pattern_eq, CycleKernel.labeled_eq | For any length k, a list of orbit shapes gives the kernel identity for every closed walk without equal neighbors. A table checks it on one labeling per orbit, and a certificate moves each loopless labeling by least positions onto one of them. The reduction holds because rotations and reflections only permute the kernel tests. Symmetric relabeling turns the identity into the labeled k-cycle count as a signed sum of restricted walk sums. |
| [SixCorrection](../MathProofs/DyadicRank/SixCorrection.lean) | Six.table, Six.hom_0214, Six.corrected | The 41 loopless kernels of six positions form 12 orbits. The table checks 12 labelings and a certificate for the 41 loopless labelings by least positions. For a symmetric 0/1 matrix each restricted sum is a trace, a diagonal product, an edge-overlap sum or a degree sum. On symmetric loopless lists the corrected sixth trace divided by 12 is the normalized orbit count. |
| [SevenCorrection](../MathProofs/DyadicRank/SevenCorrection.lean) | Seven.table, Seven.hom_0316, Seven.corrected | The 162 loopless kernels of seven positions form 20 orbits. The table checks 20 labelings and a certificate for 162 labelings. Twenty restricted sums close to traces, diagonal products, edge overlaps up to the cube and degree terms. On symmetric loopless lists the corrected seventh trace divided by 14 is the normalized orbit count. |
| [QuotientHom](../MathProofs/DyadicRank/QuotientHom.lean) | CycleKernel.walk_folds, CycleKernel.hom_folds | A block map folds the restricted walk sum of a shape onto a graph on its blocks. The conditions are decidable: each block has a chosen position, the equations stay inside blocks and join each position to its block's chosen one, and the edge list names each pair of blocks met by consecutive positions exactly once. For a symmetric matrix with idempotent entries the restricted sum then equals the graph's homomorphism sum. |
| [EightCorrection](../MathProofs/DyadicRank/EightCorrection.lean) | Eight.table, Eight.fold_0204, Eight.corrected | The 715 loopless kernels of eight positions form 81 orbits. The table checks 81 labelings in three parts and a certificate for 715 labelings. Kernel decisions fold the 81 restricted sums onto 35 quotient graphs. On symmetric loopless lists the signed sum of their homomorphism sums divided by 16 is the normalized orbit count. |
| [Cutoff](../MathProofs/DyadicRank/Cutoff.lean) | Binary.capped_spec, Binary.retained | Stop when the next binary pivot would exceed the threshold for the Walsh table. On success the selected rows have the full cut rank. |
| [Pruning](../MathProofs/DyadicRank/Pruning.lean) | Binary.prune_step, Binary.prune_le | Below the cutoff charge the cheaper Walsh or occupied-type price. Above it use the cubic price and stop descending. |

## Shared input array

| File | Checked result | Interpretation |
|---|---|---|
| [Arena](../MathProofs/DyadicRank/Arena.lean) | Arena.Heap.push_ext, Arena.Heap.Extends.seek | Appending two-word cells preserves existing reads and searches. |
| [PathCopy](../MathProofs/DyadicRank/PathCopy.lean) | Arena.Heap.put_effect, Arena.Heap.seek_put | Charge the descent and new path. A search through the new root changes only at the updated key. |
| [Resident](../MathProofs/DyadicRank/Resident.lean) | Arena.get_set, Arena.Resident.persist | A row consists of a linked key list and a membership dictionary that survive further allocation. |
| [RowWriter](../MathProofs/DyadicRank/RowWriter.lean) | Arena.row_spec | Build the filtered, deduplicated row from the original list in at most 4H+2 transfers per input key. |
| [PanelWriter](../MathProofs/DyadicRank/PanelWriter.lean) | Arena.panel_written | Build the target mask, linked rows and source lookup in one array. |
| [Directory](../MathProofs/DyadicRank/Directory.lean) | Arena.tree_written, Arena.directory_fee | Store both orientations and child roots at each split. |
| [Readers](../MathProofs/DyadicRank/Readers.lean) | Arena.extract_eq, Arena.query_eq | Recover a key list or count intersections by following links. Match the overlap value and read count of the trie specification. |
| [Assembly](../MathProofs/DyadicRank/Assembly.lean) | Arena.ready, Arena.assemble_eq | A whole-host index covers singleton loops. Reading the array gives the same field hierarchy as the raw lists. |
| [ImageCount](../MathProofs/DyadicRank/ImageCount.lean) | Arena.exclusions_eq, Arena.signed, Arena.copies_spec | Obtain the exclusion product, signed parallel-path totals and integer sieve counts from two roots and the order. |
| [Packing](../MathProofs/DyadicRank/Packing.lean) | Arena.roundtrip, Arena.compiled | Pack each cell in two fixed-width words and the header in three. Prove the array round trip and payload bound. |
| [Batches](../MathProofs/DyadicRank/Batches.lean) | Arena.directed_spec | The array queries drive word elimination on the same identifiers and give the predicted read total. |
| [ArenaCost](../MathProofs/DyadicRank/ArenaCost.lean) | Arena.visit_spec, Arena.from_lists | Combine the packed count identity with storage, construction and selection charges, including directory reads. |

## Field sieve and mixed-radix reconstruction

| File | Checked result | Interpretation |
|---|---|---|
| [WordSum](../MathProofs/DyadicRank/WordSum.lean) | WordSieve.collect_spec, WordSieve.combine_spec | Sum branches and merge rows by modular word operations. |
| [WordVisit](../MathProofs/DyadicRank/WordVisit.lean) | WordSieve.run_spec, WordSieve.price_bound | Count the arithmetic columns in the signed recurrence outside its leaf calls. |
| [SieveRadius](../MathProofs/DyadicRank/SieveRadius.lean) | WordSieve.target_eq, WordSieve.radius | The injective sum gives a final radius using only the original input magnitudes. |
| [SieveField](../MathProofs/DyadicRank/SieveField.lean) | WordSieve.leaf_spec, WordSieve.evaluate_spec | Reduce every input role, then run all branches at the same good prime on the shared host. |
| [LateCRT](../MathProofs/DyadicRank/LateCRT.lean) | WordSieve.bits_le, WordSieve.answer_eq, WordSieve.charged_eq | Bound the common prime width and number of trials. One reconstruction suffices for the entire sieve. |
| [Wide](../MathProofs/DyadicRank/Wide.lean) | Wide.multiply_spec, Wide.finish_spec | Double and add without modular reduction. Decode an offset with one final carry-in. |
| [RadixStep](../MathProofs/DyadicRank/RadixStep.lean) | Radix.digit_spec, Radix.step_spec | Compute one digit and update the accumulated residue and modulus with an exact column count. |
| [Radix](../MathProofs/DyadicRank/Radix.lean) | Radix.accumulate_spec, Radix.recover_spec | Preserve all congruences and agree with the signed CRT specification. |
| [StreamCRT](../MathProofs/DyadicRank/StreamCRT.lean) | Radix.output_eq, WordSieve.solve_eq | Feed one field result per prime to the mixed-radix update and sum both column counters. |
| [ImageSolve](../MathProofs/DyadicRank/ImageSolve.lean) | WordSieve.from_lists, WordSieve.divideCopies_spec | On the packed host get the literal signed injective count. Symmetric unit inputs give the exact number of distinct edge sets for p≥3. |
| [WordLeaves](../MathProofs/DyadicRank/WordLeaves.lean) | WordSieve.leaves_le | Bound the assigned contraction prices over the actual common prime list, separately from the word counters. |

## Deterministic prime tables

| File | Checked result | Interpretation |
|---|---|---|
| [Composite](../MathProofs/DyadicRank/Composite.lean) | PrimeTable.strike_mem, PrimeTable.cross_mem | Starting at twice a divisor, successive additions mark precisely its proper multiples in range. |
| [PrimeFlags](../MathProofs/DyadicRank/PrimeFlags.lean) | PrimeTable.accept_iff, PrimeTable.scan_sorted | Scan the composite flags in order to obtain the sorted prime list, including empty ranges. |
| [SieveWrites](../MathProofs/DyadicRank/SieveWrites.lean) | PrimeTable.writes_le, PrimeTable.transfers_le | Sum the write counts in dyadic blocks, including repeated marks, then charge initialization and scanning. |
| [PrimePrefix](../MathProofs/DyadicRank/PrimePrefix.lean) | PrimeTable.take_eq, PrimeTable.supply_eq | The first requested primes are invariant under a larger valid search limit. One list serves every Gram batch. |
| [StrikeWord](../MathProofs/DyadicRank/StrikeWord.lean) | PrimeTable.runTable_spec, PrimeTable.enumerate_eq | A carry tests each index against the limit. The initial doubles, tests and increments have a proved column bound. |
| [Screen](../MathProofs/DyadicRank/Screen.lean) | PrimeTable.bank_eq, PrimeTable.find_spec, PrimeTable.direct | Generate the common selection bank or use restoring division to exclude divisors of a given positive product. A `Screening` packages any procedure with the sorted specification and a charge bound. |
| [RemainderTree](../MathProofs/DyadicRank/RemainderTree.lean) | Batch.quasi, Batch.remainders_spec, Batch.products_run | Reduce one integer modulo every listed positive modulus through a balanced product tree. Products and remainders are charged by any monotone superadditive μ of the operand bit lengths, for instance N(⌈log₂N⌉+1). A `Multiplier` attaining μ forms the product tree within its charge. |
| [BatchScreen](../MathProofs/DyadicRank/BatchScreen.lean) | PrimeTable.batch_spec, PrimeTable.batch_quasi, PrimeTable.tree | Screen the whole table with one remainder tree. The survivors are the same primes. Under the quasi-linear μ the charge beyond marking is quasi-linear in the bit length of the product plus the table size. |
| [TreeLayout](../MathProofs/DyadicRank/TreeLayout.lean) | Batch.ModTree.prods_bits, Batch.ModTree.accessLog_sum, Batch.laidCost_le, Batch.laid_words, PrimeTable.laid_spec, PrimeTable.laid_quasi | Store node products and residues in preorder, one entry per node. Each array holds at most (h+1)w bits. A log of every access gives at most β(y)+(5h+4)w bits of traffic in at most 8 accesses per node plus three. Adding addresses and control steps keeps the screen quasi-linear under the quasi-linear μ. |
| [Certified](../MathProofs/DyadicRank/Certified.lean) | Radix.consume_eq, Radix.generate_eq, Radix.generate_fst | Supply certified primes from any screening procedure directly to the CRT oracle. The value does not depend on the procedure. Track generation and screening arithmetic alongside reconstruction. |

## Shared overlap and projection arrays

| File | Checked result | Interpretation |
|---|---|---|
| [FlatWords](../MathProofs/DyadicRank/FlatWords.lean) | Cache.matrix_eq, Cache.total_eq | Pack a rectangular grid by a finite index equivalence and recover both the entries and aggregate query counters. |
| [Ballot](../MathProofs/DyadicRank/Ballot.lean) | Cache.vote_eq, Cache.vote_size | All prime trials at one merge use a common array. The voting procedure has no graph argument. |
| [CandidateArray](../MathProofs/DyadicRank/CandidateArray.lean) | Cache.choose_eq, Cache.choose_slots | Exchange arrays of identifiers and bound the total slots for candidates, winners and square tables. |
| [Payload](../MathProofs/DyadicRank/Payload.lean) | Cache.payload, Cache.run_slots | Retain the full row-to-basis overlap rectangle, also for the empty basis. |
| [CachedPanel](../MathProofs/DyadicRank/CachedPanel.lean) | Cache.grab_ids, Cache.grab_matrix | Match the sparse plan identifiers and the cross matrix on an actual resident panel. |
| [SignedArray](../MathProofs/DyadicRank/SignedArray.lean) | Cache.bias_ok, Cache.read_save | Signed offset encoding and decoding for every matrix entry within its radius. |
| [Coefficient](../MathProofs/DyadicRank/Coefficient.lean) | Cache.det_lt, Cache.num_lt, Cache.project_eq | Restrict the rectangle to recover the Gram matrix, then pack its determinant and the scaled projection. |
| [CachedStrip](../MathProofs/DyadicRank/CachedStrip.lean) | Cache.indicator_eq, Cache.load_eq | Fetch the original right factors by identifier and read the same field strip as the direct construction. |
| [FactorTree](../MathProofs/DyadicRank/FactorTree.lean) | Cache.prepare_bill, Cache.prepare_slots | Prepare both directed boards at every split using one bank. Sum reads, arithmetic charges and slot counts. |
| [ReadTree](../MathProofs/DyadicRank/ReadTree.lean) | Cache.product_eq, Cache.openTree_eq | Recover the exact exclusion product and field hierarchy without a further basis search. |
| [ExclusionTree](../MathProofs/DyadicRank/ExclusionTree.lean) | Cache.exclusionCost_le, Cache.exclusion_le, Cache.exclusionRun_spec | Charge the three products per split that form the exclusion product. The total is at most 3Hμ applied to the packed host and payload bound plus one bit per leaf. A `Multiplier` attaining μ forms the same product within this charge. |
| [ExclusionTraffic](../MathProofs/DyadicRank/ExclusionTraffic.lean) | Cache.exclusionLog_sum, Cache.exclusionLog_length, Cache.exclusion_laid | Log the reads and writes of the three products per split. The traffic is at most 4H+1 times the exclusion weight in exactly 10·2ᴴ−9 accesses. |
| [BoardSpace](../MathProofs/DyadicRank/BoardSpace.lean) | Cache.dimension, Cache.boardBits_le | Bound the persistent identifier and signed word payload in one direction. |
| [ForestSpace](../MathProofs/DyadicRank/ForestSpace.lean) | Cache.storage_le, Cache.retained | Sum the payload over the tree and add the fixed-width host storage. |
| [SelectionCost](../MathProofs/DyadicRank/SelectionCost.lean) | Cache.bank_le, Cache.charge_le | Add candidate and overlap writes and one prime bank to the selection allowance. |
| [Archive](../MathProofs/DyadicRank/Archive.lean) | Cache.fieldStore_eq, Cache.solve_eq | Use the stored integer factors and the primes of a given screening procedure in the signed field sieve. |
| [ArchivedPaths](../MathProofs/DyadicRank/ArchivedPaths.lean) | Cache.paths_eq, Cache.parallel | For arbitrary signed parallel paths, use the same archive, screened prime stream and mixed-radix reconstruction, for any screening procedure. |
| [ArchivedSieve](../MathProofs/DyadicRank/ArchivedSieve.lean) | Cache.from_lists, Cache.divideCopies_spec | Prove the literal injection sum with separate storage, selection and sieve charges, and exact edge-set normalization for p≥3. The screening procedure and its bound are parameters. |

## Multiplication in Fermat rings

| File | Checked result | Interpretation |
|---|---|---|
| [Transform](../MathProofs/DyadicRank/Transform.lean) | Transform.fft_spec, Transform.fft_cost, Transform.nconv_eq, Transform.nconv_mul | Radix-2 butterflies compute the transform of length 2ᵐ over any commutative ring at a root ζ with ζ^(2^(m−1)) = −1, at one charge per butterfly. Weighting by θ with θⁿ = −1, two forward transforms, pointwise products and one inverse transform give the negacyclic convolution, scaled by a supplied inverse. |
| [FermatWords](../MathProofs/DyadicRank/FermatWords.lean) | Fermat.minus_spec, Fermat.fold_spec, Fermat.shift_spec, Fermat.butterfly_spec | Modulo 2ᴷ+1, subtraction uses two adders and a shift by 2ᵉ subtracts its high part, since 2ᴷ = −1. A butterfly costs at most 8(K+2) full-adder cells. |
| [FermatMul](../MathProofs/DyadicRank/FermatMul.lean) | Fermat.step_value | One level for words below 2^(2^k) with k ≥ 4. Cut both words into 2^(⌊k/2⌋+1) pieces, transform them in a ring modulo 2^(2^(k−⌊k/2⌋+1))+1, multiply pointwise by a supplied routine, read the signs from the top bits and add four interleaved words. The value is the product modulo 2^(2^k)+1. |
| [FermatRec](../MathProofs/DyadicRank/FermatRec.lean) | Fermat.mulAt_spec, Fermat.cellsAt_le, Fermat.mulMod_spec, Fermat.natMul_spec, Fermat.rate_spec | The recursion multiplies all residues modulo 2^(2^k)+1, including −1, within 600(k+1)²2ᵏ cells. Integers below 2ᴺ are multiplied exactly at level ⌈log₂N⌉+1 within 2400N(⌈log₂N⌉+2)² cells. This charge is monotone and superadditive. |
| [FermatProducts](../MathProofs/DyadicRank/FermatProducts.lean) | Batch.products_fermat, Cache.exclusion_fermat | The recursion forms the product tree of a remainder tree and the exclusion product at its rate, including the traffic, addresses and control of the exclusion product. FermatRemainders adds the remainders. |
| [Reciprocal](../MathProofs/DyadicRank/Reciprocal.lean) | Newton.newton_spec, Newton.recip_spec, Newton.divmod_spec, Newton.rate_spec | One Newton step from the reciprocal of the top ⌈n/2⌉ bits falls short of ⌊4ⁿ/a⌋ by at most eight, and comparisons restore the exact floor at every level. With any multiplication charged by a monotone superadditive M the reciprocal costs at most M(32n)+136n cells. Division multiplies by the reciprocal of the shifted divisor and corrects the quotient once, within M(36S)+144S cells for total length S. This charge is again monotone and superadditive. |
| [FermatRemainders](../MathProofs/DyadicRank/FermatRemainders.lean) | Batch.ModTree.run_spec, Batch.remainders_fermat, PrimeTable.laidRun_le, PrimeTable.laid_rate, PrimeTable.fermat_spec | Products from a multiplier and remainders from a divider give the residues within the charge of the remainder tree at the rate of the division. The tree screen run this way returns the same primes within the charges of BatchScreen and TreeLayout. With FermatRec and Newton division every product and remainder of the screen is implemented, and beyond marking the screen with its layout stays within (8C+43)·D(X) for D(S) = 86400S(⌈log₂36S⌉+2)²+144S. |

The audit instantiates the three-path and unweighted labeled biclique statements on neighbor sets. It checks a pivot example, the negative signed CRT endpoint, modular gates, inverses in two characteristics, division, a remainder tree that agrees with the direct screen, its preorder arrays and access log, products by −1 modulo 2¹⁶+1 and a schoolbook integer product, Newton reciprocals and divisions with and without the final quotient correction, a remainder tree run by these divisions, the six-, seven- and eight-cycle kernel weights of injective and repeating labelings and repeated list entries. It also traverses every declaration in each family module and rejects any axiom outside the three standard dependencies.

The finite-set compiler uses noncomputable enumeration. These are Lean specifications and cost identities. Extracting executable code, realizing finite indexing, fast linear algebra and memory control and converting the separate charges to a total bit-time theorem would require additional proofs. FermatRec realizes multiplication at the rate 2400N(⌈log₂N⌉+2)², one logarithm above the quasi-linear example. Reciprocal realizes division on any implemented multiplication, and FermatRemainders runs the remainder trees and the tree screen with both. Their cells count full adders as in Bits, and shifts, wiring, word selection, leading-bit positions and the memory and control of the recursions are not charged. The layout charges of TreeLayout and ExclusionTraffic are charges on the schedule, not a machine model.
