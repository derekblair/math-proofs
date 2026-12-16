# Tomar pencil theorem map

[Paper](../../preprints/tomar-pencil/paper.pdf) · [Source](../MathProofs/TomarPencil/) · [Verification report](../../VERIFY-165.md)

Import `MathProofs.TomarPencil`. All names below are relative to `TomarPencil`. The project uses ordinary Lean proofs, including reduction of the finite compatibility tests in the kernel.

**Main theorem.** [GridCoverage](../MathProofs/TomarPencil/GridCoverage.lean) proves the following with no additional hypotheses on the arc.

```lean
theorem no_pencil {P L : Type*} [DecidableEq P] [DecidableEq L]
    {A : Arc P L} : IsEmpty (Pencil A)
```

**Ambient formulation.** [PencilExclusion](../MathProofs/TomarPencil/PencilExclusion.lean) proves `no_projective_pencil` for Mathlib’s `Configuration.ProjectivePlane`. The [audit](../TomarPencilAudit.lean) checks the statement with the incidence predicates expanded. Its assumptions are the order 12, the zero-or-four condition on each line, four order-three point sets in the arc, and six distinct pair intersections along secants through one point. There is no assumed cardinality of the arc or membership of the centre.

| File | What the proof establishes |
|---|---|
| [ProjectiveArc](../MathProofs/TomarPencil/ProjectiveArc.lean) | `Ambient.traces_of_embedding` derives the required traces from an incidence embedding of any order-three plane. `Ambient.arc_size` counts the 39 other arc points on the thirteen lines through one. `Ambient.secants` restricts the ambient plane to its secants and `Ambient.closed` proves pair closure. |
| [PencilLines](../MathProofs/TomarPencil/PencilLines.lean) | `SixDistinct` means that an intersection determines its unordered pair of indices. `Pencil.six_distinct` proves this from the original record. `SixDistinct.centre_mem` rules out an outside centre by counting extended lines of the first plane. `Pencil.ofLines` constructs the record from the six concurrent intersections. These lemmas import only the geometry through `Profile`. |
| [PencilExclusion](../MathProofs/TomarPencil/PencilExclusion.lean) | `no_six_lines` excludes the configuration on the secant data. `no_projective_pencil` applies it to the finite projective plane. |

## Geometric inputs

`Arc P L` keeps only an arc's secants with their full ambient point sets. Its fields say that there are 40 arc points, each secant has 13 points with four in the arc, the join of an arc point with any other point exists uniquely, and distinct secants have a unique intersection. Ambient lines avoiding the arc are unnecessary. `Arc.Closed` asks for 13 arc points closed under taking blocks through pairs. In a four-point design this recovers a plane of order three by counting incident lines.

`Pencil A` has four such closed sets, a centre, their six shared radial lines and the condition that no point off the centre belongs to three of the sets. With the pair intersections prescribed as lines, this last condition is equivalent to distinctness of the six lines.

| File | Declarations | Conclusion |
|---|---|---|
| Incidence | `Arc.pencil_in`, `Arc.pencil_out`, `Arc.common_row`, `Arc.row_disjoint` | Counts 13 and 10. Two disjoint blocks share exactly one outside point. |
| Subplane | `Arc.trace_one`, `Arc.one_inside` | Every other secant meets a closed plane once. A spread contains one line of it. |
| Profile | `Pencil.zero_count`, `Pencil.off_pair` | Nine zeros. A nonradial uses a given double group at most once. |
| Weights, Exterior | `Pencil.off_weight`, `Pencil.singleton_saturated`, `Pencil.exterior` | Each exterior nonradial has one or two zeros. |
| Rows, Capacity | `Pencil.row_profile`, `Pencil.capacity`, `Pencil.orthogonal` | The two-zero counts are 1, 3 and 2. The capacity formula counts both kinds of exterior lines through a double group. Two radial directions cannot reuse a line pair. |
| Labels, Packets, Grids | `Pencil.group_line`, `Pencil.packet_partition`, `Pencil.grid_cell`, `Pencil.packet_size` | Each double group has a radial. Every two-zero line belongs to one packet. Each grid has one line per pair of opposite posts. |
| Directions, SingletonRows | `Pencil.zero_partition`, `Pencil.singleton_exists`, `Pencil.one_cell`, `Pencil.one_extra` | The three zero triples partition the zeros. A singleton row takes one cell and one extra line on its active side in each grid. |
| Concentration, Board, Free | `Arc.closed_of_full`, `Pencil.concentration_forces_third`, `Pencil.board_valid`, `Pencil.board_free` | A full block gives a third plane on a line. An unconcentrated pencil gives a valid board with no full block. |
| Slots, Covers | `Pencil.slot_line`, `Pencil.projection` | Unused double-point and zero pairs determine unique one-zero lines. The nine rows of each singleton radial cover all cells and active slots exactly once. |
| Endpoints, Radials, Partners, Deficits | `endpoint`, `Pencil.mark_unique`, `Pencil.outside_count`, `Pencil.quota` | A nonempty label fixes its radial. Counting along an actual cell gives the endpoint inequalities and required number of same-packet partners. |
| Coloring, Sieve | `Pencil.coloring`, `Pencil.sieved` | The unique outside intersections give a proper four-coloring with the required local counts. Double counting gives even deficit dot products. |
| Compatibility, Catalog | `Pencil.exclude_checked`, `Catalog.size`, `Catalog.verified` | The 322 entries each have four lists and reject all disjoint choices. |

## The board census

A board uses finite sets of vertices and cell names. Each of three grids has two distinguished groups of three posts. The incidence conditions, endpoint bounds, parity and existence of a coloring are collected in `Board.Sieved`. The following proofs use these conditions without an ambient plane.

| Files | Main results |
|---|---|
| Neighbors, Spectrum | `Board.Sieved.three`, `bound`, `balanced_even`, `high_le` give the seven possible deficit labels and constraints on their multiplicities. A deficit of three would force a full block. |
| Patterns, Codes, Classification | `Patterns.part_mem` checks the 84 possible codes of a triple. `Patterns.bucket_mem` certifies that the index used for the third triple omits no eligible code. `Patterns.count` gives 188 entries. `Board.Sieved.pattern` puts every sieved board in this list. |
| Orders, Separation, Normalization | `Patterns.relabel_sum` checks the effect of each column permutation on every sum of three labels. `Patterns.compress` gives 34 representatives. By `Board.Sieved.no_collision` equal unbalanced labels in different triples force two owners of one edge. `Patterns.refine_order` and `Board.Sieved.normal` give coverage by the 19 remaining types. Only the deficit columns are reordered. |
| Diagonals, GridLinks, AlignedLinks | `aligned` partitions a grid by matching two disjoint diagonals to their complement. `Board.Coloring.total` shows that the two families of colors together count exactly the disjoint pairs. `tight` gives the full local quotas at the first two cells in each triple. |
| ColumnCases, ColumnLabels, ColumnWeights | `Columns.verified` checks eleven charge certificates. `Frame.perm` accounts for the multiplicities when decoding the labels. `Frame.total` counts the charge by the degrees of the zeros. |
| ColumnBound, Charge, Eight | `Frame.aligned_bound` bounds one aligned triple. `Frame.exclude` adds the three bounds. `Columns.split` checks coverage after permutation, and `Board.Sieved.eight` proves that every sieved board has one of the remaining eight types. |
| LinkTest, GridView, GridQuota, GridObstructions | `Sieved.view` normalizes a degree-three zero to the diagonal. `Tiles.Request.sound` accounts for all links requested by saturated cells. `Sieved.single_contact` and `double_contact` turn these bounds into necessary incidences in one packet. |
| Exceptions, FourTypes | `Frame.extract` recovers the unbalanced zeros with their multiplicities. `Frame.exclude_cycle` uses three packets and `Frame.exclude_double` uses two disjoint pairs. `Board.Sieved.four` reduces the eight types to four. |
| Layouts, Footprints, Placement | `Tiles.layouts` lists sets of cells occupied by repeated zeros. `one_size`, `two_size`, `three_size` give 102, 432 and 414 lists. `Board.Sieved.placement` proves coverage in each packet with an injective assignment of repeated zeros and exact membership at every position. |
| ExactCover, Objects, Partitions | `ExactCover.exhaustive` proves completeness by induction on the number of rows for any pivot in the uncovered set. `Board.Cover.bundle_in` and `partition` put the rows of a cover in the generated pool and prove they partition the tagged cells and slots. |
| Masks, Encoding | `Board.Cover.hit` supplies a search result whose set bits denote pairs in the given cover. `Board.encodes_of_listed` converts inclusion in the lists to a statement about all covers. `Pencil.transport` realizes those bits at actual outside points on distinct radials. |
| Pick, Tape, TapeSound | `ExactCover.Pick.front` reorders a partition at any pivot without changing its mask. `Tape.branch` requires all live branches. `Tape.Row.conflict` proves that a disjoint part survives a deletion. `Tape.inclusion` proves inclusion for any pivot order given the local row conditions. |
| Charts, ProjectionData1 through ProjectionData6, Projections | `Projections.verified` checks all four searches for each entry, with the projection of the book onto its entries equal to `Catalog.entries`. `Board.listed_of_fits` proves the four list inclusions for any matching board. |
| Numbered, PlacementOrder, DiagonalOrder, Assign | `Board.Sieved.numbered` fixes one order of the zeros and packets. Ordering on a diagonal and assigning the remaining zeros gives a labeled panel in each packet. |
| Ledger, Invoice, Allowances, PanelCover | `Board.Numbered.panel` proves the panel survives the subset-sum test for the link counts. |
| Outline, Naming, Sight, Motion, Reindex, SplitEdges | The allowed renamings and transpositions transport named cells, posts, slots and all four stars. The edge masks identify triples of compatible panels. |
| Bands, Cube, CodedRows, Stripes, DigitObjects, PairKey, Simultaneous | `Board.Naming.fitsAll` transfers the single-row and pair-mask checks using the same key in all four directions. `labels_of_named` uses a sound atlas. |
| AtlasData1 through AtlasData6, Atlas | `Atlas.verified` joins the row checks for 322 charts in the order of `Projections.book`. |
| Routes, Combine, Family0 through Family3 | `through_bridge` transports whole groups of panels to representative products. `combine` gives each family's `covered` theorem using explicit routes to the atlas. |
| GridCoverage | `named`, `label_census`, `eight_census` and `complete` close the grid census. `Pencil.concentrated` proves Theorem 1 with no search hypothesis. |

The common key maps bit positions to pairs of line names. The same key is used across all four directions. A bit needs two distinct lines in the same row. The proof only needs this implication, so it allows a mask to omit bits. The packet and ordinal fields identify a table for reproduction.

For a table of width `w`, the row flag for index `j` occupies bit `4*j`. Its six digits are stored in four-bit fields starting at `4*(w*k+j)` for group `k`. The first three groups specify cells and the last three specify slots. The tape is a stream of twelve-bit words, starting with the pivot in the low six bits and the number of children in the next six. Each child uses two words for an eight-bit row index and a sixteen-bit word address. Neither pivots nor child lists are trusted. Depth is bounded even if the addresses are cyclic. Finishing a node requires every live row at the pivot to have been processed. At depth nine the accumulated mask must occur in the supplied list.

`Board.Fits` maps the 54 numbers to objects of one direction. For every actual pool row in the object set, one flagged numerical representative must have the same pair mask, object membership and column flags. No assumption on the result of an exact-cover search occurs in this predicate. `FitsAll` orders the directions without repetition and uses a common key. The checker needs inclusion only, so the numerical table may have extra rows.

`label_census` proves `LabelCensus P L Projections.book`. The assignment uses one chart per board, with the four directions transported together. The numerical projection and compatibility checks therefore apply to every sieved board. The [independent census](../../preprints/tomar-pencil/#independent-check-from-the-four-types) is a cross-check. The Lean results do not rely on running Python.

## The common line

| Files | Main results |
|---|---|
| Fourth, Axis | `Arc.inter_size` gives exactly four common points for distinct closed planes. `Arc.fourth` constructs a fourth plane through a shared line by counting traces modulo three. `Arc.axis_of_failure` extracts the four planes from failure of the line bound. |
| Transversals | `Axis.design` gives a transversal design TD(5,9). Its columns are the four affine parts and the nine outside points on the axis. Each pair of symbols in different columns occurs exactly once. |
| Spreads, Extension | `Arc.sec_size` and `Arc.outside_size` give 130 blocks and 117 spreads. `Axis.six` counts six transversal blocks in each spread off the axis. `Axis.extension` constructs all the data of `TD.Extension`, including compatible partitions covering each disjoint block pair exactly once. |
| Missing, Completion | `TD.Extension.missing_three` counts three unused symbols in each affine column. `determined` proves that completing the six transversal rows recovers the entire spread. `six_injective` shows that the six rows identify its index. |
| SpreadCover, Unresolved | `TD.Extension.search_nonempty` maps the 108 off-axis spreads to an exact cover of the remaining ordered block pairs. `TD.Skeleton.no_candidate` proves rejection if one pair has no candidate. `lineCap_of_rejected` gives the general line bound from rejection of every skeleton. |
| Subarrays, Crossing, Special | `Axis.subarray` gives nine rows forming a TD(4,3) on the affine columns and meeting every fifth-column symbol once. `Pencil.second_axis` constructs a second line with four planes. `Axis.crossing` and `Pencil.triplet` force three subarrays sharing the triple of one affine column and disjoint on the others. |
| AffineLines, Painted, CandidateBlocks, CompletionRule | `Skeleton.row_mod` counts subarray marks modulo three on every row. `Live.extend_pair` gives the necessary residue condition for a target to be covered by any candidate spread. |
| Parallel, Alignment, AlignedTriplet | `Skeleton.Live.rigid` forces the four marked triples onto a common direction if two are lines. `reject_misaligned` certifies a missing target. `Pencil.aligned_triplet` obtains a common direction for all three subarrays geometrically. |
| Subdivision, TripletCases | `TD.Pieces.covers` and `TD.Pieces.squares` give nine Latin squares on the three sides. `triplets_of_squares` derives abstract triplet rejection from `SquareCases`. The pencil application only needs `ParallelCases`, with the common direction. |
| MarkedSide, MixedSquare, Collision, Matching | `Selection.forced` and `linked` show that two rows in one off-diagonal square force the common marked block. `parallel_of_matching` restricts the search to internal target graphs of maximum degree one. |
| Rotation, CyclicTargets | `Selection.balance` counts side labels. `double_turn` forces two rows in each cyclic rotation. `balanced_targets` equates the three internal ordered target counts. |
| PairDivisibility | `ExactCover.divisible` tests divisibility of candidate contributions to a set of objects. `TD.Skeleton.reject_nine` uses 72 ordered targets and contributions of zero or 30. |
| ResidualCover, CommonBlock | `unpack` extracts a family of spreads with disjoint pair sets. `at_most_nine` and `at_least_nine` count those on the common block. `packing` uses `afterNine_nonempty` to retain a search of depth 99 after fixing those nine. |
| SymbolRows, SquareFibers, SlotDegrees | `turn_freq` fixes symbol frequencies on a cyclic orbit. `common_freq` and `extra_freq` sum the two orders. `nine` and the side frequency lemmas count an off-diagonal square. |
| RowOverlap, OrbitBounds | `target_iff` characterizes targets on transversal rows by zero column agreements. `overlap` computes the internal degree. `double_hits` and `doubles_card` constrain the fifth column across rotations. |
| SymbolPattern, CommonTriples, SplitTypes, SlotStructure | `patterns` separates the two branches. `uniformArray` constructs the extra subarray and `uniform_lines` applies regularity. `uniform_empty` and `mixed_six` count the ordered targets. `classify` applies the same alternative in all six squares. |
| BundleGraph, TargetCount, CliqueCover | `twelve` counts anchors. `clique_of_success` extends the fixed vertex from any residual success. `targets_card` gives 9,720. `Clique.covers` and `afterNine_iff` prove the converse for any pivot policy. |
| SideClasses, Corners, SquareLayout, ClassAgreements | Three corners partition a mixed square. Each has a hub and two arms. Rows in different classes agree on exactly one side. |
| MixedFamilies, MixedHubs | `families` splits the nine spreads into three groups of three. The two arms always travel together. The remaining spreads select a hub in each square. |
| MixedTransfer, MixedCoupling, SharedSides, MixedInverse | `coupled_next` fixes the pairings of common and fifth symbols as the squares turn. `shared_classes` identifies the inverse pairing and all three shared entries with the opposite order. |
| MixedLines, MixedDiagonal, DiagonalClasses | `omitted_line` places all the hub entries of a spread of pairs on its affine block. `diagonal_entries` identifies two entries of the diagonal from the arms and excludes them at the row of the singleton. `diagonal_class` forces the common symbol in those three rows. |
| MixedModel, MixedOptions, MixedSearch, MixedTables | `Mixed.Diagram` gives the finite conditions. `Diagram.obstruction` proves that the search includes each allowed diagram. The kernel checks 18 slices and the end of the list. `Mixed.no_diagram` has no geometric premise. |
| MixedLatin, MixedPatterns, MixedTracks, MixedIncidence | `normalize` numbers a triple in one of five patterns. `affine` and `trajectory` give the Latin and track formulas. `Chart.diagram` derives the numerical conditions from one coordinated chart and its vertex. |
| AlignedHits, AlignedMatching, FivePartners, AnchorPartners | `aligned_count` computes the number of hits. `Clique.hall` and `Clique.five` give necessary conditions on candidates for every aligned subarray. |
| SpreadBranches, GridCoverage | `reject_of_hall` and `reject_of_five` reject an entire input on a failed matching test. `cliques_of_branches` and `exclude_of_branches` expose the two branches separately. |
| ChartIndex, ChartLatin, ChartTests, ChartOrders | `LatinMap.standardize` changes the class and singleton names while preserving the square indices. `reordered` reads entries by label. `joint` locates the common triple for each pair of square indices. |
| ChartCorners, ChartStrip, ChartNames | `Corner.same_class` determines all three rows from the common double. `pairing` uses one order of classes and one alphabet of fifth singletons throughout the six squares. |
| ChartCodes, ChartPanels, ChartFibers, ChartDiagonals | `tile_exists` numbers each triple once. `Band.distinct` separates the diagonal fibers. `Pairing.diagonal` compares both left arms by the same fifth labels. |
| ChartRoutes, ChartSpreads, ChartPoints, ChartAssembly | `Names.pair_track` puts each prescribed track on a spread. `Pairing.chart` derives all the incidences, using one remaining spread for the two final tracks. `mixedPlacement` discharges the mixed hypothesis. |
| ResidualFans, FiveAnchors, SevenAnchors, UniformSeven | `Separate.recognize` bounds overlaps at a missing row. `Separate.forced` applies it at five anchors in two columns. `Clique.seven` and `Seven.clique` prove the deterministic completion test. |

`NoExtension P L` says that none of the designs admits this extension. This general line bound is open in Lean. The short proof of the corollary cites [Tomar, Theorem A and Section 7](https://hexagonmath.org/pdf/2611.00389v1). The independent proof on pages 29–33 uses the pencil restrictions and avoids the general classification and SAT exclusions.

## Consequences for all closed planes

[Page 36](../../preprints/tomar-pencil/paper.pdf#page=36) gives the argument. [AlignedExclusion](../MathProofs/TomarPencil/AlignedExclusion.lean) proves `TD.Skeleton.reject_aligned` for any skeleton with an aligned triplet. Regularity is automatic in the absence of rejection. Consequently `TD.Extension.no_aligned_triplet` rules out such a triplet in every actual extension. If two axes met on the arc, they would share a plane and produce this forbidden triplet. This proves `Axis.disjoint`.

[PlaneBound](../MathProofs/TomarPencil/PlaneBound.lean) counts any finite family `S` of distinct closed sets. With an axis, `Axis.off_unique` allows at most one additional plane at each of its four arc points. With no axis, `Arc.three_through` bounds the number through a point by three, since four would form a pencil. Each further plane meets the common line of a fixed pair at a different point.

```lean
theorem Arc.six_of_cap (cap : A.LineCap) (closed : ∀ X ∈ S, A.Closed X) : S.card ≤ 6
theorem Arc.eight_planes (closed : ∀ X ∈ S, A.Closed X) : S.card ≤ 8
```

## Proof of the exclusion

The [family audit](../TomarPencilAudit.lean) prints the types and axiom dependencies of the principal results. Theorem 1 and the pencil exclusion are unconditional.

```lean
theorem label_census : LabelCensus P L Projections.book
theorem complete : Complete A
theorem Pencil.concentrated (D : Pencil A) : D.Concentrated
theorem Uniform.signs : Uniform.Signs
theorem Uniform.endings : Uniform.Endings
theorem Uniform.exclusion : Uniform.Exclusion
theorem uniformCases : UniformCases P L
theorem uniformSeven : UniformSeven P L
theorem cliqueCases : CliqueCases P L
theorem packingCases : PackingCases P L
theorem parallelCases : ParallelCases P L
theorem no_pencil : IsEmpty (Pencil A)
```

The line bound is sufficient via `exclude_of_cap`. The independent proof takes the parallel route. It obtains `parallelCases` from `uniformCases` via `cliques_of_uniform` and `cliques_iff_parallel`. Both `exclude_of_parallel parallelCases` and `exclude_of_seven uniformSeven` give the headline result. The following implications describe the intervening tests.

```lean
theorem exclude_of_packing (h : PackingCases P L) : IsEmpty (Pencil A)
theorem exclude_of_classified (h : ClassifiedCases P L) : IsEmpty (Pencil A)
theorem exclude_of_cliques (h : CliqueCases P L) : IsEmpty (Pencil A)
theorem mixedPlacement : MixedPlacement P L
theorem exclude_of_uniform (uniform : UniformCases P L) : IsEmpty (Pencil A)
theorem uniform_iff_seven : UniformCases P L ↔ UniformSeven P L
theorem exclude_of_seven (h : UniformSeven P L) : IsEmpty (Pencil A)
theorem uniform_of_tables (h : Uniform.Exclusion) : UniformCases P L
theorem exclude_of_tables (h : Uniform.Exclusion) : IsEmpty (Pencil A)
theorem exclude_of_checks (signs : Uniform.Signs) (last : Uniform.Endings) : IsEmpty (Pencil A)
```

The `PackingCases` statement is in [CommonBlock.lean](../MathProofs/TomarPencil/CommonBlock.lean). It quantifies over regular skeletons with the three subarrays, the nine Latin squares, a common direction for the twelve triples, matching and equal-count tests in all cyclic orders, and divisibility on the full target set. For every admissible family of nine candidates through the marked block, remove **all** their ordered pairs. The required conclusion is that some pivot rule makes the exact-cover search of depth 99 on these remaining targets empty. `parallel_of_packing` proves this suffices. `packing_of_cliques (cliques_of_uniform uniformCases)` supplies this rejection.

A skeleton retains the block design, axis and distinguished column. The nine fixed spreads consume their pairs first. For every six-row subset the candidate generator adds the eligible nontransversal blocks, checks size ten and requires that all pairs are targets. Selecting a spread removes both orders of all its pairs, so a later spread cannot repeat a pair. Pages 18–19 illustrate a design satisfying the nine-spread condition that fails the divisibility test. Page 20 excludes all 63,666 choices of the distinguished column for this particular affine family. The independent programs give the full counts. The kernel proof reaches the same exclusion for this affine family as its zero-parameter case.

[ClassifiedCases](../MathProofs/TomarPencil/SlotStructure.lean) requires this rejection only on inputs with a proved classification. Every selection has one of two patterns throughout both orders and all cyclic rotations. In the uniform case each square is a further subarray aligned with the same direction. In the mixed case each square has exactly three internal target pairs, counted in both orders. Page 21 and the beginning of page 22 give the counting proof.

[CliqueCases](../MathProofs/TomarPencil/BundleGraph.lean) further restricts to families passing the divisibility test on the residual targets. Choose the twelve affine blocks through the given direction point, three per affine column. A vertex at one of them consists of nine compatible candidates through that block covering every target incident with it. Two vertices at distinct blocks are compatible when they have no ordered pairs in common anywhere. The condition forbids a clique containing the prescribed vertex and one vertex at each other block. [afterNine_iff](../MathProofs/TomarPencil/CliqueCover.lean) proves this criterion exact for each fixed vertex. Page 25 gives both directions. The theorems `cliques_iff_parallel` and `cliques_iff_packing` identify this global test with the two original spread hypotheses.

[ChartAssembly](../MathProofs/TomarPencil/ChartAssembly.lean) proves the `MixedPlacement` statement in [SpreadBranches](../MathProofs/TomarPencil/SpreadBranches.lean). The construction uses the original blocks and candidates. With the prescribed vertex, `Chart.impossible` gives a contradiction. The [Python computation](../../preprints/tomar-pencil/verification/mixed.py) on pages 22–24 is independent. Page 26 explains the weaker line test used by the kernel.

**Uniform case.** `uniformCases` excludes a clique through the prescribed vertex on every regular uniform design passing the earlier restrictions and both tests on page 27. One test matches the rows of two aligned subarrays at a fixed anchor. The other matches eligible anchors to the five target partners of an external row. The general exclusion ranges over arbitrary first four columns, directions and distinguished column. The page 20 enumeration covers one affine family. The reduction below handles arbitrary inputs.

[UniformSeven](../MathProofs/TomarPencil/UniformSeven.lean) is equivalent. Choose another column besides the column of the prescribed anchor. Keep the prescribed vertex and choose vertices at the six anchors outside these two columns. Add every candidate having all its pairs unused. [SevenAnchors](../MathProofs/TomarPencil/SevenAnchors.lean) proves that these choices extend exactly when the resulting family has 108 candidates with no repeated pair. `uniform_iff_seven.mp uniformCases` gives the seven-anchor exclusion on page 28.

## Fixed ternary tests on pages 29–33

Both finite assertions are now theorems without universe parameters. [UniformTest](../MathProofs/TomarPencil/UniformTest.lean) defines the coordinate model. A table assigns three signs and two ternary offsets to each of nine cells. A fifth column assigns a pair of ternary digits to each of 81 rows. `Fits` tests a choice of six rows and four lines without using the fifth column. `Valid` also requires distinct fifth symbols. `Passes` requires fifth-column compatibility, support of all eligible pairs by valid candidates and the absence of a nine-row divisibility obstruction.

| Files | Proved reduction |
|---|---|
| [UniformLaw](../MathProofs/TomarPencil/UniformLaw.lean), [UniformPlane](../MathProofs/TomarPencil/UniformPlane.lean) | `Net.read` proves the four-coordinate normal form from pair injectivity. `plane` keeps an arbitrary numbering of the vertical lines and a common ordering of directions. |
| [UniformGrid](../MathProofs/TomarPencil/UniformGrid.lean), [UniformFrame](../MathProofs/TomarPencil/UniformFrame.lean), [UniformRows](../MathProofs/TomarPencil/UniformRows.lean) | `grid` proves the simultaneous labels. `frame` chooses the four planes. Applying the same normal form within each cell gives `model`, including an actual numbering of the fifth symbols. |
| [UniformPairs](../MathProofs/TomarPencil/UniformPairs.lean), [UniformSpreads](../MathProofs/TomarPencil/UniformSpreads.lean), [UniformReduction](../MathProofs/TomarPencil/UniformReduction.lean) | `Model.covers` and `Model.injective` give all 81 rows exactly once. `Model.spread` reflects membership for both kinds of blocks. `Model.nine` transports the intersection sizes in `reject_nine`. Thus `Model.passes` follows from nonrejection, and `uniform_of_tables` reduces the original hypothesis to `Uniform.Exclusion`. |
| [UniformSlices](../MathProofs/TomarPencil/UniformSlices.lean), [UniformMoments](../MathProofs/TomarPencil/UniformMoments.lean), [UniformOffsets](../MathProofs/TomarPencil/UniformOffsets.lean) | A candidate takes exactly one row of each cell off its anchor. If every sign is positive, support forces the sums of both offsets and the mixed moment to vanish off every anchor. `Positive.normal_form` proves the offsets are `a + t*(i-u)` and `b - t*(i+u)`. |
| [UniformNormal](../MathProofs/TomarPencil/UniformNormal.lean), [GridCoverage](../MathProofs/TomarPencil/GridCoverage.lean) | `Passes.normalize` removes both constants. `exclusion_of_checks` and `exclude_of_checks` give the final implications. |

### Positive signs at the twelve anchors

[UniformSigns](../MathProofs/TomarPencil/UniformSigns.lean) proves `Uniform.Signs`. At each anchor every one of 54 eligible rows and 27 eligible lines has an individual six-row, four-line witness. Different requests may use different witnesses. The proof ignores the fifth symbol at this stage.

| Files | Verified step |
|---|---|
| [SignCoordinates](../MathProofs/TomarPencil/SignCoordinates.lean), [SignState](../MathProofs/TomarPencil/SignState.lean), [SignWide](../MathProofs/TomarPencil/SignWide.lean) | In each affine frame, a position with first coordinate zero records a missing side line. Each of the other six positions records a chosen row. A spread through the anchor has distinct readings on each of the twelve triples. The two support clauses give every pair of site coordinates at each position. |
| [SignRelation](../MathProofs/TomarPencil/SignRelation.lean), [SignProbe](../MathProofs/TomarPencil/SignProbe.lean), [SignCheck](../MathProofs/TomarPencil/SignCheck.lean) | Each ternary permutation has a slope and an intercept. Subtracting the first reading on each triple gives 24 linear equations. A combination eliminating the site coordinates is constant on witnesses for a fixed table. With all 4,096 slope assignments in two bit planes, split by these constant values. A missing required reading or pair of readings eliminates a group. |
| [SignCode](../MathProofs/TomarPencil/SignCode.lean), [SignFrame](../MathProofs/TomarPencil/SignFrame.lean), [SignAllowed](../MathProofs/TomarPencil/SignAllowed.lean) | Site and line reversals leave 16 independent sign bits. For each of the 65,536 normalized words, the kernel checks inclusion among 793 possibilities or descent by a certified change of frame to one of 182 rejected representatives. The kernel only needs inclusion. |
| [SignJoin](../MathProofs/TomarPencil/SignJoin.lean), [SignWalk](../MathProofs/TomarPencil/SignWalk.lean), [SignWhite](../MathProofs/TomarPencil/SignWhite.lean) | The three vertical anchors form a closed walk on nine-bit rows. Check both adjacency indices, then 6,272 closed walks. Each walk either fails another anchor or belongs to the list of 181 arrays. |
| [SignPool](../MathProofs/TomarPencil/SignPool.lean), [SignConstraint](../MathProofs/TomarPencil/SignConstraint.lean) | The 180 arrays with a negative sign reduce to five representatives. The slope test at one anchor forces an offset form to be nonzero. One or two other anchors force its summands to vanish. The forms refer to the same original offsets. [SignReject22150754](../MathProofs/TomarPencil/SignReject22150754.lean) gives the two-anchor example on page 34. |

### The fifth column

[CoverEndings](../MathProofs/TomarPencil/CoverEndings.lean) proves `Uniform.Endings`. For each of the three values of `t` no function from rows to fifth symbols passes the original tests on `normal t 0 0`.

| Files | Verified step |
|---|---|
| [CoverView](../MathProofs/TomarPencil/CoverView.lean), [CoverSpread](../MathProofs/TomarPencil/CoverSpread.lean), [CoverForce](../MathProofs/TomarPencil/CoverForce.lean) | The 36 column symbols and four direction points give the exact incidences of 81 rows and 48 affine lines. Compatibility partitions the rows into nine transversals. Each valid spread covers the 40 points once. The nine-row test requires two rows of the target and at least one outside. |
| [CoverTree](../MathProofs/TomarPencil/CoverTree.lean), [CoverIndex](../MathProofs/TomarPencil/CoverIndex.lean) | `Matrix.walk` preserves every solution through the checked branches at an uncovered object. For transversals and spreads, a common list index represents the entire cover. No extra block can share this index because every point is used. |
| [CoverFinish](../MathProofs/TomarPencil/CoverFinish.lean), [CoverReject](../MathProofs/TomarPencil/CoverReject.lean) | A third search covers the 81 rows by transversals. Every valid spread retains its bit along the path. Each terminal witness contradicts either pair coverage or the required nine-row response. |
| [CoverPerm](../MathProofs/TomarPencil/CoverPerm.lean), [CoverAction](../MathProofs/TomarPencil/CoverAction.lean), [CoverRoot](../MathProofs/TomarPencil/CoverRoot.lean) | At zero the verified permutations preserve incidence, point and block types, and requests in both directions. They take every transversal through row zero to index 0 or 1. These two branches have 957 and 860 terminal witnesses. At each nonzero parameter, 375 leaves are checked directly. |

The [paper and reproduction instructions](../../preprints/tomar-pencil/README.md#uniform-frequency-pattern) distinguish the independent enumeration counts from the kernel certificates. The latter prove the implications required by `Uniform.exclusion` without trusting the generation programs.
