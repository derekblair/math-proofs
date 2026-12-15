# PR #165 verification

**PARTIAL.** The computer-assisted argument excludes the pencil profile. The Lean theorem `TomarPencil.exclude_pencil` still takes two hypotheses. This pass reduces each to an explicit finite problem. Both problems remain open in Lean.

1. **Coverage.** `complete_of_eight` derives `Complete A` from `EightCensus P L Catalog.entries`. One must still exhaust the assignments of zero pairs and their grid placements for the eight remaining deficit types. Each sieved board needs an entry, direction order, pivots and a common bit key for which all four computed mask sets are included in the entry's lists. Lean reduces the problem to eight types, proves the row search exhaustive and rejects all 322 supplied tables. The grid enumeration and the list inclusions connecting these steps remain open.
2. **Common line.** `lineCap_of_rejected` derives `A.LineCap` from rejection of all the spread searches defined below. For pencils, `exclude_of_searches` needs only `EightCensus` and `TripletsRejected`. The latter restricts the same search to arrays with three simultaneous subarrays. Lean proves a genuine extension survives the search. Classification and rejection of all relevant inputs remain open. The actual-plane corollary still uses [Tomar, Theorem A and Section 7](https://hexagonmath.org/pdf/2611.00389v1). The 1,855 SAT exclusions in Theorem 7.6 were not replayed.

The assertion for pencils with no full block needs only the first input. The corollary about the arc from a subplane and its free points uses both. Neither result addresses the other intersection profiles or the existence of an order-twelve plane.

## Second formalization pass

I started from `425e0859a82ba733d3d4efc3d26ffe492bc75d07`. I incorporated master `379cd50b7e949009bb884ae26d104fb4b3dbe52b` at `eb299f96b90b33b07ce5f2d002acd047882ae969`, preserving the index entries and imports for #165, #168 and #170. I also incorporated master `0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78` through #169 in `a3e59e16795ce10371eec86619812a7942eee356`. The fetched scripts and hooks were not executed. The [theorem map](lean/docs/tomar-pencil.md) gives the file and declaration names.

### Eleven exclusions before the grid census

Suppose two zeros of one group have the same deficit vector (0,1,2) after reordering the packets. In the first packet those zeros each occupy a diagonal. The two diagonals and the remaining three cells can be lined up into three triples with no post repeated in a triple. For the first two cells of each triple, all their partners in the disjointness graph lie in that triple. Counting all contacts with a cell proves that the two color quotas account for every link exactly once.

Each certificate on page 7 of the [paper](preprints/tomar-pencil/paper.pdf) assigns weights to the zeros. Lean checks a local upper bound for each triple by trying both possible color families and absence for the link between the first two cells. It also checks the decoding of the groups with multiplicities and the sum of the charges by packet degree. In eleven types the required sum exceeds three times the local bound. `Board.Sieved.eight` places every surviving board in the resulting list. This gives coverage by eight types without asserting that each occurs.

### Six-row completion

The block design, axis and distinguished column form a `TD.Skeleton`. The previous fields of `TD.Extension` are preserved, with these common data factored out. The six transversal blocks in an off-axis spread miss three symbols in each affine column. Every nontransversal block other than the axis that avoids all six must use such a triple. Two points of the triple determine its block. Thus the six rows recover the whole spread and determine its index uniquely.

The exact-cover search starts with the ordered pairs of disjoint blocks and removes pairs in the nine fixed spreads. It tries all six-row subsets, completes each using the block design alone, and keeps the ten-block sets whose pairs are targets. The 108 remaining spreads of any extension give a partition of the targets by these candidates. `TD.Extension.search_nonempty` proves that for every legal pivot selection such a partition gives a search result. In particular, a target with no candidate certifies rejection. This is a proof about the search, with no claim to have run it on all designs.

### Verification on 15 December 2026

The fresh build used an archive of tree `04fb6b071391b3382b4c95c8de74383aebf8a169`. I verified that this is the tree of [the Lean source commit](https://github.com/derekblair/math-proofs/commit/5952345e93e4f410bf2ae71e7e797a7aa66b3af0). All nine cached dependency revisions matched `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The pinned compiler was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

* I compiled all 60 family modules and the umbrella in import order with `lean -s 65536 -DwarningAsError=true -R . -o …`, using an empty output directory under the shared build lock. The root filesystem had 111 GiB free at the start. All 61 units passed kernel replay with `taskset -c 0 leanchecker --verbose MathProofs.TomarPencil`. These checks cover the Tomar pencil family.
* The scoped source scan found zero uses of `sorry`, `admit` or `native_decide`. I ran `Lean.collectAxioms` on all 1,421 declarations in the family, including 941 theorems. The union was exactly `propext`, `Classical.choice` and `Quot.sound`. Both `exclude_pencil` and `exclude_of_searches` use these three. `Columns.verified` and `Catalog.verified` each use just `propext` and `Quot.sound`. The two outstanding premises are ordinary theorem arguments.
* Two separate [pdfTeX builds](preprints/tomar-pencil/#reproduce-the-pdf) produced byte-identical nine-page PDFs of 196,777 bytes. I inspected all nine rendered pages. I also decoded the eleven rows on page 7 from the PDF text, checked their group codes and weights against `Columns.tests`, and independently recomputed each maximum and total. All eleven maxima equal the displayed bounds, and each total exceeds three times its bound.

| File | SHA-256 |
|---|---|
| [`paper.tex`](preprints/tomar-pencil/paper.tex) | `e88483cd9a079e4c3aee201bafd1680289215f9766407c4e9b6fe0b285f978f3` |
| [`paper.pdf`](preprints/tomar-pencil/paper.pdf) | `12cd260536d6d683648bff4e4de36b50909399586efc9c9400e25c5a0dae4aef` |

## First formalization pass on 14 December 2026

I checked the starting draft at `ad3a79eaeb8a908c10108d7c0b9f384a956b1c69` and incorporated master `17fa64c155a015b3d83be2738fa33bdbc5b71d82` into its branch in `1ada4d47207b5ad11ddce86e76ad52a642da9319`. The follow-up integration in `8f8b8fcb1f33025b4e8b71a5546951db691e7195` also preserves the index entry from #157. The dossier and the earlier independent Python search were left unchanged. This pass did not execute any of those scripts or fetched hooks.

The [theorem map](lean/docs/tomar-pencil.md) follows the constructions from the incidence axioms. In particular, `Pencil.sieved` proves necessity of the endpoint, parity and coloring tests on actual grids. A full block supplies the four radials and nine transverse lines of the concentration criterion. `Pencil.projection` turns each singleton radial into a cover of the 27 cells and 27 active slots. `ExactCover.exhaustive` and `Board.Cover.hit` prove that a pivot search of the generated rows retains a mask supported on the actual pairs. `Pencil.transport` connects those masks to the earlier compatibility proof.

The additional deficit reduction starts from the six cross-group edges at each zero. The three deficits sum to three and none can equal three in a free board. The seven labels are therefore the balanced vector and the six orders of (0,1,2). The kernel verifies the lookup for every triple of labels, the index used to find possible third triples, a list of length 188 and the reduction under the six packet orders to a list of length 34. An unbalanced vector repeated across triples would force their common edge into two packets. Applying this additional exclusion leaves 19 types. `Board.Sieved.normal` proves coverage by that final list. These are types of deficit matrices before grid placement. The [paper](preprints/tomar-pencil/paper.pdf) explains why they differ from the 322 residual charts in the earlier computation.

In the concentrated case `Arc.fourth` obtains closure of the fourth plane by counting the trace of each secant modulo three. `Axis.design` recovers the five columns and 81 rows. `Axis.extension` constructs 117 spreads on 130 blocks, including the nine spreads fixed by the fifth column and the six transversal lines in each remaining spread. Every pair of disjoint blocks must occur together exactly once. The resulting theorem has the following type.

```lean
theorem exclude_of_finite [DecidableEq L] (boards : GridCensus P L Catalog.entries)
    (arrays : NoExtension P L) : IsEmpty (Pencil A)
```

A more restricted result, `exclude_of_triplets`, uses the same grid census and `NoTripletExtension P L`. The second shared line of the other two original planes must itself lie in four planes. This gives three simultaneous nine-row subarrays, each a TD(4,3) in the four affine columns using all nine fifth-column symbols once. Their triples coincide on one affine column and are pairwise disjoint in each of the other three. Lean proves the necessity of this condition. The remaining nonextension test can be restricted to these arrays.

### Fresh build and seven-page paper

I built the Tomar pencil family from a fresh archive of `c6fc1b6eb6111c6f15ef12bccd1ea73817dc5666`. The [artifact commit](https://github.com/derekblair/math-proofs/commit/425e0859a82ba733d3d4efc3d26ffe492bc75d07) changed only this report and the PDF. All nine cached dependencies matched the manifest. The toolchain was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

* Under the shared build lock, with 113 GiB free on the root filesystem, I compiled all 47 modules and the umbrella in import order using `lean -DwarningAsError=true -R . -o …` and a fresh output directory. All 48 units passed replay with `taskset -c 0 leanchecker --verbose MathProofs.TomarPencil`. This check covers the family only.
* The scoped sources have zero uses of `sorry`, `admit` or `native_decide`. I applied `Lean.collectAxioms` to all 1,119 declarations from the family, including 739 theorems. The union was exactly `propext`, `Classical.choice` and `Quot.sound`. Both `exclude_pencil` and `exclude_of_triplets` use these three. `Catalog.verified` uses only `propext` and `Quot.sound`. The open obligations are explicit theorem arguments.
* Two separate [pdfTeX builds](preprints/tomar-pencil/#reproduce-the-pdf) from the same source produced byte-identical seven-page PDFs of 187,390 bytes. I inspected all seven rendered pages.

| File | SHA-256 |
|---|---|
| [`paper.tex`](https://github.com/derekblair/math-proofs/blob/425e0859a82ba733d3d4efc3d26ffe492bc75d07/preprints/tomar-pencil/paper.tex) | `264bf36a01c11cb522db6b56ab3c6aea4e7944b902f975056f5f875e77b8b58f` |
| [`paper.pdf`](https://github.com/derekblair/math-proofs/blob/425e0859a82ba733d3d4efc3d26ffe492bc75d07/preprints/tomar-pencil/paper.pdf) | `5f78db5754b0fc0a5b80625458ceb69fd482d97b64e4bf84c34033beb2709b8e` |

## Original verification at the preceding draft

### Source and scope

I inspected draft [#165](https://github.com/derekblair/math-proofs/pull/165) at `959959338c9af36b71de1af2c2f4785b60613167` and incorporated master `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` into its branch in `22171c78bd57051b17e13b8ea0e814e8acb66c4f`. The [original proof](research/tomar-all-pencil-exclusion/PROOF.md) distinguishes the computational zero-block-free assertion from the corollary about an actual plane. The [new paper](preprints/tomar-pencil/paper.tex) makes the same distinction.

I treated the fetched research scripts as data. I did not run or compile them, use their replay commands or run fetched Git hooks. The independent search is new code. The [reproduction instructions](preprints/tomar-pencil/) use just the Python standard library for the finite search.

### First-hand checks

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

### Independent exclusion

The independent computation uses the outside meeting point of each pair of disjoint secants. An endpoint count and an even dot product leave 4,943 packet orbits and 236,444 charts. Proper four-colorings of within-packet disjointness graphs with prescribed local counts leave 50 packet orbits and 322 charts. Each singleton radial requires an exact cover of 27 grid cells and 27 residual slots. The minimum number of incompatible directions is one for 32 charts, two for 285 charts, and three for five charts. Thus all 322 fail, without enumerating affine singleton labels or internal completions.

I regenerated the complete [Lean catalog](lean/MathProofs/TomarPencil/Catalog.lean) byte for byte with Python 3.14.4. Its SHA-256 is `6e630d49caa682997abe7ca55fdf33a16564d3b718c46c6e0980fd6c16bda8b9`. A fully concentrated positive control outside the search has four disjoint projection masks with actual covering rows.

### Original formal boundary

The [Lean map](lean/docs/tomar-pencil.md) lists each lemma and its assumptions. `TomarPencil.residual_exclusion` and `TomarPencil.Pencil.concentration_forces_third` are unconditional implications about the supplied tables and the concentrated configuration, respectively. The final statement is `TomarPencil.exclude_pencil (cover : Complete A) (cap : A.LineCap) : IsEmpty (Pencil A)`. Neither hypothesis is silently postulated.

### Prior build and five-page paper

Master subsequently advanced to `1b5b27b92b65a74729239bc75202a4b1fa0a23c7`. I incorporated it in `2c552f4c632d561125c8525b8e4f930460f5b6b1`, retaining the index entries and imports from #160, #164 and #165. This is the source revision used for the fresh build. The prior artifact commit added the PDF and updated this report. The measurements below refer to that earlier revision.

* I compared all nine cached dependency revisions with the manifest. The build used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* I archived the scoped Lean sources into a fresh directory, compiled in import order with `lean -DwarningAsError=true -R . -o …` and no previous family objects, and ran `leanchecker --verbose MathProofs.TomarPencil` pinned to core 0. All 12 family modules and the umbrella compiled and replayed. The repository-wide aggregate was outside the build scope. The shared build lock was held and the root disk had 114 GiB available.
* The scoped sources contain zero uses of `sorry`, `admit` or `native_decide`. Applying `Lean.collectAxioms` across 315 constants, including 199 theorem declarations, gave exactly `propext`, `Classical.choice` and `Quot.sound`. The same three appear for the conditional theorem and for `residual_exclusion`. The table check `Catalog.verified` uses only `propext` and `Quot.sound`.
* As a separate check of the four-color test I split the within-packet graphs into two subgraphs with the required degrees and tested each for maximum degree at most two and bipartiteness. Paths and even cycles are exactly the nontrivial components that admit alternating two-edge colors. Across 83,358 grid occurrences in the surviving packet partitions this recovered exactly the same 50 packet orbits and 322 chart indices.
* Two independent pdfTeX runs on the same source yielded byte-identical five-page PDFs, 172,508 bytes each. I inspected all five rendered pages.

| File | SHA-256 |
|---|---|
| `paper.tex` | `753fa037b494e7e915281fba99571ced148c1837bdd06d1cd951dd4e4dc52c0b` |
| `paper.pdf` | `f9d42d397632ef3df666bed0cccae2576ec8381e0eeb0f56385d764d4a3711da` |
