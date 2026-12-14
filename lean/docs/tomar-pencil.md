# Tomar pencil theorem map

[Paper](../../preprints/tomar-pencil/paper.pdf) · [Source](../MathProofs/TomarPencil/) · [Verification report](../../VERIFY-165.md)

Import `MathProofs.TomarPencil`. All names below are relative to `TomarPencil`. The project uses ordinary Lean proofs, including reduction of the finite compatibility tests in the kernel.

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
| ExactCover, Objects, Partitions | `ExactCover.exhaustive` proves completeness by induction on the number of rows for any pivot in the uncovered set. `Board.Cover.bundle_in` and `partition` put the rows of a cover in the generated pool and prove they partition the tagged cells and slots. |
| Masks, Encoding | `Board.Cover.hit` supplies a search result whose set bits denote pairs in the given cover. `Board.encodes_of_listed` converts inclusion in the lists to a statement about all covers. `Pencil.transport` realizes those bits at actual outside points on distinct radials. |

The common key maps bit positions to pairs of line names. The same key is used across all four directions. A bit needs two distinct lines in the same row. The proof only needs this implication, so it allows a mask to omit bits. The packet and ordinal fields identify a table for reproduction.

`GridCensus P L Catalog.entries` still requires a choice of table, key, pivots and direction order for every sieved board of each representative type, with inclusion of the masks given by `Board.masks`. This includes covering all relevant placements and verifying their outputs against the actual tables. The independent [search](../../preprints/tomar-pencil/verification/) uses a different enumeration order. No theorem here certifies its execution.

## The common line

| Files | Main results |
|---|---|
| Fourth, Axis | `Arc.inter_size` gives exactly four common points for distinct closed planes. `Arc.fourth` constructs a fourth plane through a shared line by counting traces modulo three. `Arc.axis_of_failure` extracts the four planes from failure of the line bound. |
| Transversals | `Axis.design` gives a transversal design TD(5,9). Its columns are the four affine parts and the nine outside points on the axis. Each pair of symbols in different columns occurs exactly once. |
| Spreads, Extension | `Arc.sec_size` and `Arc.outside_size` give 130 blocks and 117 spreads. `Axis.six` counts six transversal blocks in each spread off the axis. `Axis.extension` constructs all the data of `TD.Extension`, including compatible partitions covering each disjoint block pair exactly once. |
| Subarrays, Crossing, Special | `Axis.subarray` gives nine rows forming a TD(4,3) on the affine columns and meeting every fifth-column symbol once. `Pencil.second_axis` constructs a second line with four planes. `Axis.crossing` and `Pencil.triplet` force three subarrays sharing the triple of one affine column and disjoint on the others. |

`NoExtension P L` says that none of the designs admits this extension. Nonexistence is open here. The actual-plane argument cites [Tomar, Theorem A and Section 7](https://hexagonmath.org/pdf/2611.00389v1). The classification and the SAT exclusions in that paper are external.

## Logical boundary

The original `exclude_pencil` still assumes `Complete A` and `A.LineCap`. The new `complete_of_grids` and `lineCap_of_noExtension` derive them from the two finite problems. In `Reduction.lean` the resulting corollary is

```lean
theorem exclude_of_finite [DecidableEq L] (boards : GridCensus P L Catalog.entries)
    (arrays : NoExtension P L) : IsEmpty (Pencil A)
```

`exclude_of_triplets` has the same grid premise and substitutes `NoTripletExtension P L` for `NoExtension P L`. Only arrays with the three simultaneous subarrays need be excluded. The original line bound and this more restricted nonextension assertion both remain open in Lean.

Neither argument has been discharged unconditionally. The residual table rejection, the geometric constructions, the pattern classification and the exhaustiveness of the row search have no such premises.
