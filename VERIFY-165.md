# PR #165 verification

**PARTIAL.** The computer-assisted argument supports the stated exclusion. A second computation using different geometric constraints also gives zero survivors. Lean proves the geometric lemmas and rejects the supplied residual tables. There are two open inputs to the Lean exclusion.

1. `TomarPencil.Complete A` must put every nonconcentrated geometric pencil into the tables. This includes the grid reduction, quotient completeness, necessity of the graph tests for the normalized charts, exhaustive generation of all singleton covers and assignment of common bit positions to actual lines. The accompanying Python search and paper address this mathematically. Lean checks the final disjointness decisions on concrete lists. It does not derive the lists from the geometry.
2. `A.LineCap` must hold for the arc from a subplane and its free points. This is the line bound in [Tomar, Theorem A](https://hexagonmath.org/pdf/2611.00389v1). Section 7 uses classification and a SAT exclusion. I checked the statement and its applicability, without re-proving or replaying that separate classification.

The scoped zero-block-free exclusion needs the first input. The actual-plane corollary uses both. No counterexample emerged. Neither result excludes other profiles or proves nonexistence of an order-twelve plane.

## Source and scope

I inspected draft [#165](https://github.com/derekblair/math-proofs/pull/165) at `959959338c9af36b71de1af2c2f4785b60613167` and incorporated master `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` into its branch in `22171c78bd57051b17e13b8ea0e814e8acb66c4f`. The [original proof](research/tomar-all-pencil-exclusion/PROOF.md) distinguishes the computational zero-block-free assertion from the corollary about an actual plane. The [new paper](preprints/tomar-pencil/paper.tex) makes the same distinction.

I treated the fetched research scripts as data. I did not run or compile them, use their replay commands or run fetched Git hooks. The independent search is new code. The [reproduction instructions](preprints/tomar-pencil/) use just the Python standard library for the finite search.

## First-hand checks

I reconstructed the admissible masks and the grid action. The symmetry group on the zeros has order 1,296. An ordered grid is normalized under independent row and column permutations. There are four compatible plane lifts per zero stabilizer element, given by even flips of the three grids after packet permutation.

| Zero stabilizer | Packet orbits | Chart orbits | Original evidence checked |
|---|---:|---:|---|
| 1 | 223,510 | 3,095,136 | 3,025 consecutive manifest intervals |
| 2 | 2,847 | 62,643 | 123 consecutive manifest intervals |
| 3 | 101 | 2,486 | 101 projected and concrete packet keys |
| 4 | 170 | 12,435 | 25 consecutive manifest intervals |
| ≥6 | 66 | 5,100 | 21 projected, 38 small concrete, 7 large concrete |
| Total | 226,694 | 3,177,800 | No uncovered interval or missing packet key |

For strata 1, 2 and 4 I independently generated the rank streams, matched the SHA-256 of each interval to the archived receipt, checked the start and completion keys, source pins, interval joins and accounting identities, and matched the receipt digests. The SHA-256 values of the full reconstructed streams, in that order, were

```text
7bf4bb71c4701b8f8237a092ef27a15c38c4160c2b4216f702cbdc6b193dc5b5
d238336d9262c17f8f7311c98d4a1127f4cdbbbaf31d6b510eca2e5a293683ed
a04896f678f95f33084c00678c9bb6796decf2131df108b5f432844b03938aed
```

For the other strata I matched packet keys, literal and orbit counts, projection flags, exclusion totals and the available transcript pins. These checks establish the extent and internal consistency of the records. The original geometry engine was not replayed.

## Independent exclusion

The independent computation uses the outside meeting point of each pair of disjoint secants. An endpoint count and an even dot product leave 4,943 packet orbits and 236,444 charts. Proper four-colorings of within-packet disjointness graphs with prescribed local counts leave 50 packet orbits and 322 charts. Each singleton radial requires an exact cover of 27 grid cells and 27 residual slots. The minimum number of incompatible directions is one for 32 charts, two for 285 charts, and three for five charts. Thus all 322 fail, without enumerating affine singleton labels or internal completions.

I regenerated the complete [Lean catalog](lean/MathProofs/TomarPencil/Catalog.lean) byte for byte with Python 3.14.4. Its SHA-256 is `6e630d49caa682997abe7ca55fdf33a16564d3b718c46c6e0980fd6c16bda8b9`. A fully concentrated positive control outside the search has four disjoint projection masks with actual covering rows.

## Formal boundary

The [Lean map](lean/docs/tomar-pencil.md) lists each lemma and its assumptions. `TomarPencil.residual_exclusion` and `TomarPencil.Pencil.concentration_forces_third` are unconditional implications about the supplied tables and the concentrated configuration, respectively. The final statement is `TomarPencil.exclude_pencil (cover : Complete A) (cap : A.LineCap) : IsEmpty (Pencil A)`. Neither hypothesis is silently postulated.

## Fresh verification record

Master subsequently advanced to `1b5b27b92b65a74729239bc75202a4b1fa0a23c7`. I incorporated it in `2c552f4c632d561125c8525b8e4f930460f5b6b1`, retaining the index entries and imports from #160, #164 and #165. This is the source revision used for the fresh build. The final artifact commit adds the PDF and updates this report.

* I compared all nine cached dependency revisions with the manifest. The build used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* I archived the scoped Lean sources into a fresh directory, compiled in import order with `lean -DwarningAsError=true -R . -o …` and no previous family objects, and ran `leanchecker --verbose MathProofs.TomarPencil` pinned to core 0. All 12 family modules and the umbrella compiled and replayed. The repository-wide aggregate was outside the build scope. The shared build lock was held and the root disk had 114 GiB available.
* The scoped sources contain zero uses of `sorry`, `admit` or `native_decide`. Applying `Lean.collectAxioms` across 315 constants, including 199 theorem declarations, gave exactly `propext`, `Classical.choice` and `Quot.sound`. The same three appear for the conditional theorem and for `residual_exclusion`. The table check `Catalog.verified` uses only `propext` and `Quot.sound`.
* As a separate check of the four-color test I split the within-packet graphs into two subgraphs with the required degrees and tested each for maximum degree at most two and bipartiteness. Paths and even cycles are exactly the nontrivial components that admit alternating two-edge colors. Across 83,358 grid occurrences in the surviving packet partitions this recovered exactly the same 50 packet orbits and 322 chart indices.
* Two independent pdfTeX runs on the same source yielded byte-identical [five-page PDFs](preprints/tomar-pencil/paper.pdf), 172,508 bytes each. I inspected all five rendered pages.

| File | SHA-256 |
|---|---|
| `paper.tex` | `753fa037b494e7e915281fba99571ced148c1837bdd06d1cd951dd4e4dc52c0b` |
| `paper.pdf` | `f9d42d397632ef3df666bed0cccae2576ec8381e0eeb0f56385d764d4a3711da` |
