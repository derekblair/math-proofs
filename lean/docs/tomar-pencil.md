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
| Endpoints | `endpoint`, `deficit_parity` | Given the stated local multiplicities and pair incidences, the endpoint sum lies between 1 and 3 and the deficit product counts each partner pair twice. |
| Concentration | `Arc.closed_of_full`, `Pencil.concentration_forces_third` | Four radial groups carrying nine transverse lines give a closed plane. With a shared radial and a zero point, the line cap fails. |
| Compatibility | `Pencil.compatible`, `Pencil.exclude_checked` | A realization of a table forces a successful choice of pairwise disjoint masks. |
| Catalog | `Catalog.size`, `Catalog.verified` | Every one of the 322 entries has four lists and rejects all disjoint choices. |
| Reduction | `residual_exclusion`, `concentrated_of_complete`, `exclude_pencil` | The supplied tables have no realization. The geometric exclusion has explicit external hypotheses. |

## Logical boundary

`Pencil.Realizes` uses a single map from bit positions to pairs of lines across the chosen directions. For every set bit it requires a genuine common outside row, and the two lines must be distinct. The test only needs that necessary implication. The packet and ordinal fields identify a table for reproduction and do not certify that the lists are exhaustive.

`Complete A` says every pencil outside the concentrated case realizes a table in the catalog. The generation of those tables from arbitrary incidence data, the symmetry quotient, the filtering and the enumeration of covers are external. The paper proves this step using the independent [search](../../preprints/tomar-pencil/verification/). The line bound `A.LineCap` is the other hypothesis of `exclude_pencil`. It is supplied for the actual-plane corollary by [Tomar's Theorem A](https://hexagonmath.org/pdf/2611.00389v1). Neither input is introduced as an axiom.
