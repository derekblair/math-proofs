# PR #165 verification

**PARTIAL.** The paper gives a computer-assisted proof of the pencil exclusion for the Tomar arc. In Lean, `TomarPencil.exclude_pencil` still takes `Complete A` and `A.LineCap`. Neither argument has been proved for arbitrary inputs. The strongest pencil application in this pass is

```lean
theorem exclude_of_labels [DecidableEq L] (boards : LabelCensus P L Projections.book)
    (arrays : ParallelCases P L) : IsEmpty (Pencil A)
```

* **Grid coverage remains open at the simultaneous labeling step.** Lean reduces eight types to four, enumerates layouts for each packet, checks the 1,288 numerical projection tables and rejects the 322 entries. `eight_of_labels` and `complete_of_labels` still require matching each surviving board to the same chart across all directions, including its admissible single rows. No inclusion of whole mask lists is assumed by `LabelCensus`. An independent calculation from the four types matches the expanded catalog exactly, outside Lean.
* **The remaining spread searches are open.** `triplets_of_squares` gives `TripletsRejected` from `SquareCases`, with nine Latin squares and a rigidity condition. For the pencil, `ParallelCases` only needs the designs with a common direction for twelve marked triples. The geometry proves that restriction. Proving rejection of these designs would suffice for the concentrated pencil case. The general line bound is stronger. The paper still uses [Tomar, Theorem A and Section 7](https://hexagonmath.org/pdf/2611.00389v1). The 1,855 SAT exclusions in Theorem 7.6 have not been replayed here.

The assertion for pencils with no full block needs only grid coverage. The corollary about the arc from a subplane and its free points uses both parts. The proof does not address other intersection profiles or existence of an order-twelve plane.

## Third formalization pass on 15 December 2026

I started from `a4b5f534e0932ae918e4351b7e98acacb2ccfe8a` and first integrated master `324d25f28ac9f7a1459ec0a558a6fd69b65c8106` through #149 and #167 in `03887f57ec77f0c5f5201b4f528a2628263711c0`. After the build I incorporated master `41d9053bd0b1a5dca540707d52b6e35f491cf440` through #171 and #173 in `06d303ff4450ae7a62ccdaf999482a1fff03e6de`. The diff of the shared index and family imports against this master contains only the #165 additions. The Tomar pencil Lean sources, toolchain, Lake configuration and manifest are byte-identical to the checked tree. The follow-up integration also left the paper files unchanged. The [theorem map](lean/docs/tomar-pencil.md) gives the declarations. Pages 10–13 of the [paper](preprints/tomar-pencil/paper.pdf) explain the new reductions.

### Repeated zeros in a packet

A degree-three zero occupies a diagonal. The 15 possible cell pairs for any degree-two zero avoid that diagonal as a subset. In one family of colors a cell requiring all available neighbors forces each of them to reserve a link. Lean proves the capacity test and checks it on the exceptional zeros. For two types the forced contacts in three packets demand three different special pairs but one is forbidden. In two others the same test on a single grid forces an edge within a zero group. `Board.Sieved.four` accounts for multiplicities and all allowed permutations.

For each packet there are one to three degree-three zeros. Choose one, normalize its diagonal and list the cells of each repeated zero as a bit mask. A pair cannot lie in a chosen diagonal. No cell can occur more than twice. The three lists have lengths 102, 432 and 414. `Board.Sieved.placement` maps all repeated zeros injectively to the selected masks and proves exact cell membership. These are covering lists before labeling. They still include layouts that cannot occur together.

### Exact covers and list inclusion

The [projection data](lean/MathProofs/TomarPencil/Projections.lean) contain four row tables and corresponding pivot tapes per entry. Each row has three cell and three slot digits. `ExactCover.Tape.branch` checks coverage of every live row at the selected object. `ExactCover.Pick.front` reorders any actual partition at that pivot, preserving the pair mask. `Tape.Row.conflict` prevents deletion of a disjoint part. `Tape.inclusion` proves that the resulting mask belongs to the supplied list. The proof is independent of the board search's pivot choices. The traversal is bounded by nine steps.

`Projections.verified` checks the numbered searches and exact equality of the projected entry list with `Catalog.entries`. For a matching board, `Board.listed_of_fits` derives all four list inclusions. For each direction, `Board.Fits` needs a map from object numbers into board objects and a numerical representative of each admissible single row, with correct object membership, column bits and pair mask. `Board.FitsAll` uses the same pair key in all directions.

I wrote and ran two independent checks in scratch, reading Lean data only. I copied the checked sources to the [verification directory](preprints/tomar-pencil/verification/). No fetched script or Git hook was run. [Reproduction instructions](preprints/tomar-pencil/#independent-check-from-the-four-types) specify the orders, filters and counts by type.

* `labels.py` starts with the four codes in `Tiles.remaining`, assigns the 27 edges by degree capacities and endpoint bounds, and checks colorability of the normalized grids. Of 58,577 edge assignments, 980 admit grids passing the tests. The 28,096 resulting labeled charts agree as a set with the expansion of all 322 catalog entries under the allowed symmetries. Distinct entries have disjoint expansions.
* `numbered.py` reconstructs the 189,284 candidate rows, the 11,018 masks counted across lists and every packed certificate. Widths, row digits, pivot tapes and mask lists all matched. This is a separate calculation from the earlier unrestricted orbit search.

### Triplets and misaligned triples

In each of the three columns away from the common triple, the three marked triples partition the symbols. A pair from equally labeled triples determines a row internal to that subarray. A mixed pair must use the third label in the remaining column. `TD.Pieces.squares` proves this for every ordered choice of sides. It forces nine Latin squares of order three before one fills the common and distinguished columns.

In any subarray the marked affine symbols meet every transversal row in one or four positions. The other four blocks of a candidate spread must have total mark count divisible by three. If two columns have marked lines, a noncollinear triple in a third gives three residues where only two assignments of directions are possible. If all four are lines with differing directions, taking a pair of marked lines and then exchanging the two directions yields a missing target. `TD.Skeleton.reject_misaligned` proves rejection of such cases. In the actual pencil, `Pencil.aligned_triplet` uses the second axis to supply a single direction for all twelve triples, so excluding only those regular designs suffices.

### Local verification

I built an archive of tree `61d5b5265799d86460ffa2a0e96c6aa574359272`, the tree of [the Lean source commit](https://github.com/derekblair/math-proofs/commit/20b8f1e96813b7f3e663c46e77ad9c0f4bac14b6). All nine cached dependencies matched `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The compiler was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

* The 89 modules and the family entry point compiled into an empty output directory in import order with `lean -s 65536 -DwarningAsError=true -R . -o …`. This fresh build covered the Tomar pencil family. I used the shared dominic build lock and checked disk space before each unit. The root filesystem had 111 GiB available at the start. Kernel replay with `taskset -c 0 leanchecker --verbose MathProofs.TomarPencil` succeeded. I compared the sorted module names for the build and the replay. The two lists match exactly, with 90 entries each.
* The scoped source scan found zero occurrences of `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`. I ran `Lean.collectAxioms` on all 1,998 family declarations, including 1,304 theorems. Their exact union was `propext`, `Classical.choice` and `Quot.sound`. The `#print axioms` results for `exclude_pencil`, `exclude_of_labels`, `eight_of_labels` and `triplets_of_squares` each contain only those three. `Projections.verified` and `Catalog.verified` use only `propext` and `Quot.sound`. The three layout counts use only `propext`. I checked the theorem types separately to distinguish explicit premises from axioms.
* Two separate [plain pdfTeX builds](preprints/tomar-pencil/#reproduce-the-pdf) yielded byte-identical, 220,725-byte PDFs with 13 pages. I checked both TeX inputs against the committed source, compared the PDF files and inspected all 13 rendered pages. There were no overfull boxes or missing characters.

| File | SHA-256 |
|---|---|
| [`paper.tex`](preprints/tomar-pencil/paper.tex) | `02518c247b8d4dbd9d497af0450943dc8d6fe3142392e6ea84b55f32ba4ff3e6` |
| [`paper.pdf`](preprints/tomar-pencil/paper.pdf) | `5f5122f1b6d359f926b7fe0d6eec9e3d1561692201e53c11a25252d6c3e139b6` |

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
