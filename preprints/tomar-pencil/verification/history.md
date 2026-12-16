# PR #165 verification history through pass nine

The reports below refer to earlier heads. See the [current verification](../../../VERIFY-165.md) for the statement, verdict and artifact hashes.

## Ninth formalization pass

**PASS · 15 December 2026.** [`TomarPencil.no_pencil`](../../../lean/MathProofs/TomarPencil/GridCoverage.lean) proves the headline exclusion without a line bound, a classification input or a residual finite check. The kernel proves both obligations from the eighth pass. **No mathematical or formal gap remains for the pencil theorem.**

The branch resumed at `3401c1101763f7b0227cc32bf72436c50d297781` with master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` already included. Master then advanced through #176 to `8f73672eb43ffd53f57d53417920a7250333fcf0`. Merged it in `0625ba4c8ca4238fd94871f9a984d47d1737280e`. The proof files, audit, dependency pins and paper are identical across this merge. The two shared files retain all master entries. The Lean source commit is `5c7a1fccb58a30dd4ce556b655c4584c1e9e4011`, the generator commit is `b19f26832435a734d381a7698b2b03b5c29217df`, and the paper and theorem map are at `4f619c3947783011c6140f3401eb24e97bc6cdaa`.

### Statement and dependency chain

The [family audit](../../../lean/TomarPencilAudit.lean) checks these types in the original namespace, with the type parameters, instances and arc implicit.

```lean
theorem Uniform.signs : Uniform.Signs
theorem Uniform.endings : Uniform.Endings
theorem Uniform.exclusion : Uniform.Exclusion
theorem uniformCases : UniformCases P L
theorem no_pencil : IsEmpty (Pencil A)
```

The [secant data](../../../lean/MathProofs/TomarPencil/Incidence.lean), [pencil](../../../lean/MathProofs/TomarPencil/Profile.lean), `UniformCases`, `UniformSeven`, the two finite propositions and the definitions they test are unchanged. The full printed type is

```lean
TomarPencil.no_pencil.{u_1, u_2} {P : Type u_1} {L : Type u_2}
  [DecidableEq P] [DecidableEq L]
  {A : TomarPencil.Arc P L} : IsEmpty (TomarPencil.Pencil A)
```

The result uses the incidence assumptions stated on [page 1](../../../preprints/tomar-pencil/paper.pdf#page=1). It applies to the four closed subplanes with six distinct shared lines through the centre. The general common-line bound, the all-triangle profile and existence of a plane of order twelve are outside this claim.

### The two kernel proofs

1. **Signs.** [UniformSigns](../../../lean/MathProofs/TomarPencil/UniformSigns.lean) transports support at every anchor to all nine site projections in a ternary plane. The six off-anchor sites come from rows and the other three from omitted lines. On each of twelve lines the readings form a permutation. [SignRelation](../../../lean/MathProofs/TomarPencil/SignRelation.lean) proves the resulting 24 linear equations. [SignCheck](../../../lean/MathProofs/TomarPencil/SignCheck.lean) checks combinations and failed site projections across 4,096 simultaneous slope choices. [SignAllowed](../../../lean/MathProofs/TomarPencil/SignAllowed.lean) verifies the descent of discarded words to 182 rejected representatives. Of 65,536 normalized words, 793 remain available for the join. Checked adjacency gives 6,272 closed walks and the other anchors leave a list of 181 arrays. [SignPool](../../../lean/MathProofs/TomarPencil/SignPool.lean) takes the 180 arrays with a negative sign to five representatives. For each, incompatible equations in the same global offsets follow from two or three anchors. [SignWhite](../../../lean/MathProofs/TomarPencil/SignWhite.lean) concludes positivity.
2. **Endings.** After `Positive.normal_form` and `Passes.normalize`, [CoverEndings](../../../lean/MathProofs/TomarPencil/CoverEndings.lean) rejects every fifth column for each of the three ternary parameters. [CoverForce](../../../lean/MathProofs/TomarPencil/CoverForce.lean) turns the original pair and nine-row conditions into exact-cover requests. [CoverTree](../../../lean/MathProofs/TomarPencil/CoverTree.lean) checks exhaustive branching and [CoverIndex](../../../lean/MathProofs/TomarPencil/CoverIndex.lean) certifies the transversals and eligible spreads. [CoverReject](../../../lean/MathProofs/TomarPencil/CoverReject.lean) verifies the terminal witnesses. Each nonzero parameter uses 375 leaves. At zero, [CoverRoot](../../../lean/MathProofs/TomarPencil/CoverRoot.lean) checks the permutations reducing 72 possible first parts to two. Their 957 and 860 leaves include one that requires the nine-row obstruction.

The [theorem map](../../../lean/docs/tomar-pencil.md) follows the proof back through `uniform_of_tables`, `cliques_of_uniform`, `packing_of_cliques` and the grid census. The equivalent seven-anchor exclusion follows from `uniform_iff_seven.mp uniformCases`. The enumerations on pages 29–33 remain independent checks of the counts. The [kernel proofs on pages 34–35](../../../preprints/tomar-pencil/paper.pdf#page=34) need only exhaustive coverage and rejection. The [optional generators](../../../preprints/tomar-pencil/verification/certificates/) regenerated all 79 numerical modules byte for byte from scratch. Lean trusts none of their output without checking it.

### Local verification

* Used elan with Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Built a separate copy from empty family output with only pinned dependencies, in import order using `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o …`. Held the exclusive `/tmp/math-lean-build.lock` throughout the build, audit and replay. Minimum available space at module start was 1,632,695,517,184 bytes with a 100 GiB floor.
* **315 of 315 modules passed**, including the umbrella. Compared source bytes and the source, build, object and audit module sets. `leanchecker --fresh -v MathProofs.TomarPencil` succeeded on the fresh output. Build and audit ran from 17:07:17 to 17:16:17 PST, then kernel replay completed at 17:35:29 PST.
* **8,224 declarations, 5,610 theorems and 153 explicit axiom queries.** The dependency scan covers private declarations too. Exactly three axioms occur across the family, `propext`, `Classical.choice` and `Quot.sound`. The headline theorem uses those three. The development and fresh audit transcripts match byte for byte. No whole-word `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` occurs in the family, umbrella, audit or added Lean lines.
* Two separate cached, untrusted Tectonic builds with `SOURCE_DATE_EPOCH=1797336000` produced the same **35-page PDF**. All 17 fonts are embedded. Inspected pages 1, 5, 9, 15, 17, 20, 33, 34 and 35. The other pages have unchanged extracted text. PDF SHA-256 `067d7186fbf7a10665ae882f3dc0e2727f07deb23048087182dcfff5755ceae9`. TeX SHA-256 `f412d41fe123456a3ee1d5e6d375a536375fd694867277555cba506cd89c7985`.
* The change from the incoming head passes `git diff --check`. Full-branch whitespace diagnostics are byte-identical to the incoming diagnostics in the historical research files. No fetched scripts or hooks ran. The verification bar is the fresh local build and replay. No GitHub Actions monitoring.

The reports below record the status at earlier heads.

## Eighth formalization pass

**PARTIAL · 15 December 2026.** The [paper](../../../preprints/tomar-pencil/paper.pdf#page=29) now gives a computer-assisted exclusion of the uniform case independent of the general classification and SAT exclusions in Tomar. Lean proves the reduction from arbitrary uniform inputs to two fixed finite checks. Both enumerations are still outside the kernel. Theorem 1 and the mixed exclusion remain unconditional. The headline pencil exclusion is conditional in Lean. Keep PR #165 in draft.

Resumed at `75e4886eb4fdc7a0da3c299cc4dfecbea257528a`. Merged master through #140 (`d6621b1b7d4b7cec9604f5d27c483cf2ab87bdef`) in `ccd29089dc587619655ce6c09651e5eb6464863c` before editing. After #184 advanced master, merged `b587f10d13a2a6b209d7b8a7d5fab533466c6459` in `0c86a24c621e1e41986af4bba7ba02c9ad90adf0`. The Tomar sources and pins did not change in this merge. The shared index and import file retain both sides.

### What changed in Lean

The statements of `UniformCases`, `UniformSeven`, their equivalence, and `Pencil` are unchanged. The [theorem map](../../../lean/docs/tomar-pencil.md#fixed-ternary-tests-on-pages-2933) traces the new reduction. In the following signatures the types, decidable equalities and arc are implicit.

```lean
theorem uniform_of_tables (h : Uniform.Exclusion) : UniformCases P L
theorem exclude_of_tables (h : Uniform.Exclusion) : IsEmpty (Pencil A)
theorem exclude_of_checks (signs : Uniform.Signs) (last : Uniform.Endings) : IsEmpty (Pencil A)
```

1. [UniformLaw](../../../lean/MathProofs/TomarPencil/UniformLaw.lean) proves a normal form for a nine-element set with four ternary coordinates, any two determining the element. [UniformPlane](../../../lean/MathProofs/TomarPencil/UniformPlane.lean) applies it to each affine column, preserving the vertical labels and the common order of the other directions. [UniformGrid](../../../lean/MathProofs/TomarPencil/UniformGrid.lean) and [UniformFrame](../../../lean/MathProofs/TomarPencil/UniformFrame.lean) prove the cell labels are simultaneously `(u,i,i+u,i-u)`. [UniformRows](../../../lean/MathProofs/TomarPencil/UniformRows.lean) applies the normal form again inside each of the nine cells. This gives a ternary table, 81 numbered rows and a fifth column.
2. [UniformPairs](../../../lean/MathProofs/TomarPencil/UniformPairs.lean) proves the row bijection and transports targets. [UniformSpreads](../../../lean/MathProofs/TomarPencil/UniformSpreads.lean) identifies every row and affine line of a completed candidate in the numbered array. [UniformReduction](../../../lean/MathProofs/TomarPencil/UniformReduction.lean) transfers the nine-row obstruction with exact intersection sizes. Nonrejection implies all the conditions of [UniformTest](../../../lean/MathProofs/TomarPencil/UniformTest.lean), including individual coverage at each of the twelve marked anchors.
3. [UniformSlices](../../../lean/MathProofs/TomarPencil/UniformSlices.lean) identifies the six cells used by a candidate and the three missing symbols per column. [UniformMoments](../../../lean/MathProofs/TomarPencil/UniformMoments.lean) derives zero sums of the two offsets and the mixed moment when the signs are positive. [UniformOffsets](../../../lean/MathProofs/TomarPencil/UniformOffsets.lean) proves the two offsets are `a+t*(i-u)` and `b-t*(i+u)`. [UniformNormal](../../../lean/MathProofs/TomarPencil/UniformNormal.lean) removes the constants without losing any test. [GridCoverage](../../../lean/MathProofs/TomarPencil/GridCoverage.lean) applies the resulting implication.

### Exact remaining obligations

* **`Uniform.Signs`**. For every assignment of three signs and two ternary offsets per cell, prove that support at all twelve vertical anchors forces every sign to be positive. For each anchor the 54 eligible rows and the 27 eligible affine lines must individually occur with the anchor in a six-row, four-line candidate. The distinguished column is ignored. The complete local enumeration and joining of the lists, including the changes of anchor, need a kernel proof or a replacement argument.
* **`Uniform.Endings`**. For each `t : Fin 3` and each map from the 81 rows to nine fifth symbols, prove `¬ Uniform.Passes (Uniform.normal t 0 0) E`. A compatible fifth column must fail coverage of a line pair, a row and line, or a row pair with distinct fifth symbols, or admit the nine-row obstruction. The traversal of the partitions and the verification of failure for each one are external.

These two statements together imply the original rejection of twelve-vertex cliques through the prescribed vertex on all regular uniform inputs passing the specified restrictions. Equivalently one must exclude successful seven-vertex choices as in the seventh pass. The general line bound `A.LineCap` and the older route via `ParallelCases` have no new unconditional proofs.

### Independent computation

See [reproduction commands and conventions](../../../preprints/tomar-pencil/README.md#uniform-frequency-pattern). Built the local checker with C++17 at `-O3` and all listed warnings fatal, then ran the two Python stages with assertions enabled. Repeated runs reproduced the local file and the summary. The LF-delimited list has SHA-256 `ec0c44676febce11eb589ddebdb5a6479b7a2e3cfe7fb70473156fbc9b407d2f`.

* The local checker tests 65,536 normalized sign words and 4,096 candidate sign patterns per word. It retains 22,977 pairs on 793 words. The three parallel lists allow 6,272 sign arrays. All twelve lists leave 181. Solving the necessary linear equations and then testing exact membership leaves three arrays, all signs positive.
* For each nonzero parameter there are 1,620 preliminary candidates and 135 transversals. All 375 partitions miss a line pair. For zero the 7,776 candidates and 648 transversals give 63,666 partitions. The first failures are 51,840 on two lines, 11,664 on a row and a line, 144 on two rows, and 18 on divisibility. These last counts recover page 20 independently.

As additional local cross-checks, a second coordinate system using the six chosen rows and three omitted lines as nine positions reproduced all 65,536 support lists. Changing the auxiliary side in three ways left the same single positive sign assignment. Generating spreads by starting with the four omitted lines reproduced the partition counts and found nine witnesses in each of the last 18 cases. The proof above uses the standalone checkers in the repository.

### Local verification

* Lean source commit `a6d9d269a359c288fc0b61c768e1cfab07eba389`. Used elan with Lean 4.35.0 (`eb6cafb7`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Fresh family output with only pinned dependencies, `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o …` in import order. Exclusive `/tmp/math-lean-build.lock`. Minimum free space at module start 1,635,175,698,432 bytes with a 100 GiB floor.
* All **206 modules** including the umbrella passed. Compared source bytes and the source, object, build and audit module sets. Ran `leanchecker --fresh -v MathProofs.TomarPencil` on the fresh output. Kernel replay passed.
* [TomarPencilAudit.lean](../../../lean/TomarPencilAudit.lean) issued 137 explicit axiom queries. Its dependency scan covered **4,918 declarations**, including **3,067 theorems**. The only three axioms were `propext`, `Classical.choice` and `Quot.sound`. The development and fresh transcripts matched byte for byte. No whole-word `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` in family sources, umbrella, audit or added Lean lines.
* Paper commit `cd4f70a6e18f0a7c694a91901bcfa5e09a3abd9f`. Two independent cached Tectonic builds with `--untrusted` and `SOURCE_DATE_EPOCH=1797336000` yielded the identical **33-page** PDF. All 17 fonts are embedded. Rendered and inspected changed pages 1, 2, 5, 8, 17, 20, 24, 25, 27–33. The other extracted pages are unchanged. PDF SHA-256 `1d2dcc80a2ff4f70c6b8ab72bc971f5c61b8b8a5c711f21dd1c809a45ec45269`. TeX SHA-256 `98083ea953985942404977f2f82486f0b4e95c82870d7b891811e4f279b054d3`.
* No new whitespace findings. No fetched scripts or hooks ran. Verification was local. No GitHub Actions monitoring.

Earlier reports below describe the proof boundaries at their respective commits.

## Seventh formalization pass

**PARTIAL · 15 December 2026.** Lean proves Theorem 1 (`Pencil.concentrated`) and now excludes the mixed case. The uniform case is open. The [paper](../../../preprints/tomar-pencil/paper.pdf) still uses [Tomar, Theorem A](https://hexagonmath.org/pdf/2611.00389v1) for the pencil exclusion. Keep PR #165 in draft.

Resumed at `9ac300befaf4a77678ea90865bcc9e7bc226d086`. Merged master through #172 (`066c1491d3c659b209224eda7c928ea11a091087`) in `c44681ae1f0cb17e77be8f5dff07db4a3cff2474`. Both the index and the umbrella import file retain all master entries.

### Construction of the mixed chart

[ChartAssembly](../../../lean/MathProofs/TomarPencil/ChartAssembly.lean) proves the original `MixedPlacement` statement of [SpreadBranches](../../../lean/MathProofs/TomarPencil/SpreadBranches.lean) without additional hypotheses. It uses the packing, layouts, mixed cycles and vertex. The local coupling, incidence and track data are derived inside the construction.

* [ChartCorners](../../../lean/MathProofs/TomarPencil/ChartCorners.lean) and [ChartStrip](../../../lean/MathProofs/TomarPencil/ChartStrip.lean) identify the same class across independently chosen layouts. [ChartNames](../../../lean/MathProofs/TomarPencil/ChartNames.lean) coordinates opposite orders and uses one alphabet of fifth singletons. [ChartLatin](../../../lean/MathProofs/TomarPencil/ChartLatin.lean) normalizes the first label to `x+k` without moving the square indices. The other label array remains Latin.
* [ChartOrders](../../../lean/MathProofs/TomarPencil/ChartOrders.lean) identifies the shared side and mark at each pair of indices. [ChartCodes](../../../lean/MathProofs/TomarPencil/ChartCodes.lean) chooses **one** numbering for both orientations at that triple. [ChartPanels](../../../lean/MathProofs/TomarPencil/ChartPanels.lean) derives both side tests. In [ChartFibers](../../../lean/MathProofs/TomarPencil/ChartFibers.lean) the three diagonal rows with fifth frequencies two, zero and one in the first square exhaust a common-symbol fiber. [ChartDiagonals](../../../lean/MathProofs/TomarPencil/ChartDiagonals.lean) transfers the numbered entries to these rows and verifies the reordered diagonal test.
* [ChartRoutes](../../../lean/MathProofs/TomarPencil/ChartRoutes.lean) and [ChartSpreads](../../../lean/MathProofs/TomarPencil/ChartSpreads.lean) locate each track by the covered pair of arms at its first class. They prove the six spreads are distinct and use a single remaining spread for both final tracks. [ChartPoints](../../../lean/MathProofs/TomarPencil/ChartPoints.lean) decodes the omitted entries as hub symbols. The line and last-pair conditions hold for the actual blocks. Together with `Mixed.Chart.impossible`, this closes the mixed branch on pages 22–26.

### A shorter exact test in the uniform case

Proposition 7 on page 28 applies to any skeleton with a prescribed vertex at an anchor. Keep that anchor and all six anchors outside its column and a chosen second column. The other two anchors of the first column and the three of the second are left for completion.

* [ResidualFans](../../../lean/MathProofs/TomarPencil/ResidualFans.lean) proves a recognition lemma for a candidate whose pairs are covered by a family with no repeated pair. An absent candidate shares at most four blocks with any member if each of its rows occurs at most four times. When two rows occur at most three times each, at most seven of the nine partners of the first can be accounted for. [FiveAnchors](../../../lean/MathProofs/TomarPencil/FiveAnchors.lean) proves these bounds for the remaining five anchors.
* [SevenAnchors](../../../lean/MathProofs/TomarPencil/SevenAnchors.lean) proves both implications. Form the union of the seven vertices and **add every candidate** whose pairs are unused by this union. Any completion must be exactly this family. Conversely, 108 candidates with no repeated ordered pair exhaust the 9,720 targets, giving a clique. This removes the choices at five anchors.
* [UniformSeven](../../../lean/MathProofs/TomarPencil/UniformSeven.lean) proves the equivalence with `UniformCases`. [GridCoverage](../../../lean/MathProofs/TomarPencil/GridCoverage.lean) gives the application. The audit checks the following signatures with the usual implicit types and decidable equalities.

```lean
theorem mixedPlacement : MixedPlacement P L
theorem uniform_iff_seven : UniformCases P L ↔ UniformSeven P L
theorem exclude_of_uniform (uniform : UniformCases P L) : IsEmpty (Pencil A)
theorem exclude_of_seven (h : UniformSeven P L) : IsEmpty (Pencil A)
```

### Exact remaining obligation

For every regular skeleton with the pieces, squares, common direction, matching and alignment in every selection, both divisibility tests, prescribed packing and marked vertex, and the Hall and five-partner tests, **exclude a twelve-anchor clique through that vertex**. Equivalently, for each such input find a second column for which every choice of the other six vertices fails the deterministic test. No general exclusion of these choices is proved. The page 20 computation treats fixed first four columns and directions. The general classification and SAT exclusions remain external. The older routes still require `A.LineCap` in `exclude_pencil complete` or `ParallelCases P L` in `exclude_of_labels label_census`.

### Reproduction

* Lean source commit `8d9d39002c0010b5a67100713837a1f065d34cd6`. Built the whole Tomar family including its umbrella with empty family output and only pinned dependencies on the Lean path, under exclusive `/tmp/math-lean-build.lock`. Used elan with Lean 4.35.0 (`eb6cafb7`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each module used `lean -s 65536 --trust=0 -DwarningAsError=true -R . -o …` in import order. The minimum free space before a module was 1,637,885,157,376 bytes with a 100 GiB floor.
* All **193 modules** passed. Checked matching module sets in source, build, object output and audit. Checked the copied files against the worktree byte for byte. Ran `leanchecker --fresh -v MathProofs.TomarPencil` on the clean output with the pinned toolchain. The kernel replay passed.
* [TomarPencilAudit.lean](../../../lean/TomarPencilAudit.lean) issued **116** explicit axiom queries. The full dependency audit covered **4,543 declarations**, including **2,879 theorems**. It found exactly **three** axioms, `propext`, `Classical.choice` and `Quot.sound`. Whole-word scans of the family, umbrella, audit and added Lean lines found zero `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` tokens.
* Paper commit `c036a0f8c0753145ff69440740e5816b417cec33`. Two independent cached, untrusted Tectonic builds with `SOURCE_DATE_EPOCH=1797336000` reproduced the committed **28-page** PDF byte for byte. All 17 fonts are embedded. Rendered and inspected pages 5, 25, 26 and 28. Extracted text of the other pages is unchanged. PDF SHA-256 `ae7854f904ff5be561eeb89d34fae52871d814f4e62ec753d28635c6ba17d0ea`. TeX SHA-256 `9689a370691aef113e2edee1bb727595281e70c17496dc14c9235a2cf5d5f5ab`.
* No new whitespace findings in this pass. No fetched scripts or hooks ran. Verification was local. GitHub Actions was outside this pass.

Earlier reports below describe the proof boundaries at their respective commits.

## Sixth formalization pass

**PARTIAL · 15 December 2026.** Theorem 1, `Pencil.concentrated`, is unconditional. The corollary excluding the pencil is still conditional in Lean. The [paper](../../../preprints/tomar-pencil/paper.pdf) uses [Tomar, Theorem A](https://hexagonmath.org/pdf/2611.00389v1) for the corollary. Keep PR #165 in draft.

Resumed from `21b8f1af6ceb9994ccb3475e3ad57c4d08b35617`. This head already contained master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. The shared index and import file retain every master entry.

### Mixed squares

* [Corners](../../../lean/MathProofs/TomarPencil/Corners.lean) and [SquareLayout](../../../lean/MathProofs/TomarPencil/SquareLayout.lean) partition each mixed square into three classes. Each has a hub carrying two repeated symbols and two arms forming a target. [ClassAgreements](../../../lean/MathProofs/TomarPencil/ClassAgreements.lean) proves the exact side agreements between classes.
* [MixedFamilies](../../../lean/MathProofs/TomarPencil/MixedFamilies.lean) and [MixedHubs](../../../lean/MathProofs/TomarPencil/MixedHubs.lean) prove the split of the nine spreads. Each cyclic order has three spreads that pair arms throughout its three squares. The other three spreads select one hub in each of the six squares.
* [MixedCoupling](../../../lean/MathProofs/TomarPencil/MixedCoupling.lean) proves that the common singleton stays with its common double and the fifth singleton stays with its fifth double in the next rotation. It uses the three choices on page 26. [MixedInverse](../../../lean/MathProofs/TomarPencil/MixedInverse.lean) proves the opposite pairings are inverse and identifies the right-arm entries on all three shared sides. [MixedLines](../../../lean/MathProofs/TomarPencil/MixedLines.lean) places the omitted symbols on a common affine block for each side. [MixedDiagonal](../../../lean/MathProofs/TomarPencil/MixedDiagonal.lean) and [DiagonalClasses](../../../lean/MathProofs/TomarPencil/DiagonalClasses.lean) identify the diagonal entries and the common symbol of the three corresponding diagonal rows.
* [MixedPatterns](../../../lean/MathProofs/TomarPencil/MixedPatterns.lean) proves that a triple can be numbered to realize one of the five equality patterns. [MixedLatin](../../../lean/MathProofs/TomarPencil/MixedLatin.lean) and [MixedTracks](../../../lean/MathProofs/TomarPencil/MixedTracks.lean) establish the ternary Latin and transversal formulas.
* [Mixed.no_diagram](../../../lean/MathProofs/TomarPencil/MixedTables.lean) proves the normalized finite impossibility unconditionally. [MixedOptions](../../../lean/MathProofs/TomarPencil/MixedOptions.lean) and [MixedSearch](../../../lean/MathProofs/TomarPencil/MixedSearch.lean) show that every [Diagram](../../../lean/MathProofs/TomarPencil/MixedModel.lean) survives the enumeration and its pruning. Kernel reductions check all 18 shared grids, one at a time, and the empty tail. The line test bounds pairwise agreement by one. The [independent Python program](../../../preprints/tomar-pencil/verification/mixed.py) on page 24 tests completion to a Latin square. Its intermediate counts are external to the Lean proof.
* [Mixed.Chart.diagram](../../../lean/MathProofs/TomarPencil/MixedIncidence.lean) derives the numerical conditions from the chart incidences at a vertex. Agreement of two omitted triples at two positions forces equality of their blocks, repeating the pair with the anchor. Disjointness in a further spread implies the last inequalities. Thus a vertex and a chart are incompatible.

### Aligned subarrays

[AlignedHits](../../../lean/MathProofs/TomarPencil/AlignedHits.lean) proves Proposition 6 on page 27. Each candidate at an anchor missing an aligned subarray uses exactly one of its rows. This yields two rejection tests for all aligned subarrays.

* [Clique.hall](../../../lean/MathProofs/TomarPencil/AlignedMatching.lean) pairs the rows of any two arrays missed by an anchor. Every subset of rows of the first must have at least as many neighbors in the second via candidates through that anchor.
* [FivePartners](../../../lean/MathProofs/TomarPencil/FivePartners.lean) counts exactly five target partners in a subarray for every external row. [Clique.five](../../../lean/MathProofs/TomarPencil/AnchorPartners.lean) constructs a bijection assigning those partners to eligible anchors via candidates. An eligible anchor misses the marks and forms a target with the external row.

### Exact outstanding obligations

The [application](../../../lean/MathProofs/TomarPencil/GridCoverage.lean) now includes

```lean
theorem exclude_of_branches (place : MixedPlacement P L) (uniform : UniformCases P L) :
    IsEmpty (Pencil A)
```

[SpreadBranches](../../../lean/MathProofs/TomarPencil/SpreadBranches.lean) spells out both inputs. They remain hypotheses.

1. **MixedPlacement.** For a regular skeleton with the pieces, squares, common direction, matching and classification, a prescribed packing at the marked block and a mixed cycle in both orders, construct one `Mixed.Chart S t F`. The input supplies layouts, the three spread families, the cyclic couplings and shared entries. The open proof must choose simultaneous indices and symbol names so the left labels are `x+k` and the right labels are Latin, normalize each shared triple, verify the panel and diagonal tests in these same coordinates, and realize all six distinct tracks plus the two hub tracks in one further candidate of that packing. The individual incidence statements and the finite check do not alone establish that construction.
2. **UniformCases.** On every regular uniform input with the earlier pieces, squares, direction, matching, alignment, both divisibility tests and the prescribed vertex, exclude a twelve-anchor clique after the Hall and five-partner tests pass. The page 20 enumeration covers fixed first four columns and directions. A reduction to that family, or an exclusion for all remaining choices of columns, directions, subarrays and fifth symbols, is missing. Tomar's classification and SAT exclusions have not been formalized here.

The older routes still require `A.LineCap` for `exclude_pencil complete`, or `ParallelCases P L` for `exclude_of_labels label_census`. The latter is equivalent to `PackingCases P L` and `CliqueCases P L` by the preceding pass. No unconditional proof of these statements is claimed.

### Reproduction

* Lean source commit `657a94d44f711edd602aff08a0444be33624c19f`. Built the Tomar pencil family in a separate copy with empty family output under the exclusive `/tmp/math-lean-build.lock`. Used the pinned Lean 4.35.0 (`eb6cafb7`) through elan, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and only the new output and pinned dependencies on the Lean path. Used `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o …` in import order. Minimum free space before a module was 1,639,135,866,880 bytes with a 100 GiB floor. No fetched scripts or hooks ran. GitHub Actions was outside this pass.
* All **174 modules** passed including the umbrella. Checked the source, object, build and audit lists for equality and compared the copied source and pin files with the checkout. A whole-word scan of the family, umbrella and audit found zero occurrences of `sorry`, `admit`, `native_decide`, `unsafe` or `axiom`.
* [TomarPencilAudit.lean](../../../lean/TomarPencilAudit.lean) ran with the same trust and warning settings. All **80** explicit axiom reports used only standard axioms. The full dependency scan covered **4,173 declarations** including **2,641 theorems**, and found exactly **three** axioms across the family, `propext`, `Classical.choice` and `Quot.sound`.
* Paper commit `0a535f1ee127d7d96821d8e9f210c0745b3ad46f`. Two separate cached Tectonic builds with `SOURCE_DATE_EPOCH=1797336000` gave the same **27-page** PDF as the committed copy. All 17 fonts are embedded. Rendered and inspected pages 5 and 25–27. The text of the other pages is unchanged. PDF SHA-256 `5985f86fa3ff8172ed0152de75ec3cd8ac163d895be6fcf5ff72b8176f84fba6`. TeX SHA-256 `23a4390fc8664390d8f15547ea44f7d1e8dcc82fecdba1e83cac0c241df9e490`.
* No new whitespace findings from this pass. The full branch retains the previous 196 findings in 55 historical research files.

The reports below record earlier proof boundaries and build results at their respective commits.

## Fifth formalization pass

**PARTIAL · 15 December 2026.** The grid census and Theorem 1 are unconditional. The parallel spread rejection and the line bound remain open in Lean. Keep the PR in draft. The [paper](../../../preprints/tomar-pencil/paper.pdf) still uses [Tomar, Theorem A](https://hexagonmath.org/pdf/2611.00389v1) for its corollary.

Resumed from `70ddf9da59f4141f109368470ed90644fbdf6cc0`. Merged master through #180 (`4b9a3b5729364d9f8a7c16898f38ac9593d2bb33`) first, in `c6b20c35f69e72552ca9dc44932ab37158fddc72`. When #177 landed on master (`c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`), merged it in `0579812fb49bfbcf80cfce42d8188669e2dc3f59`. Both shared files retain every master entry. The additions against master belong to #165.

### Rejection tests

* [RowOverlap](../../../lean/MathProofs/TomarPencil/RowOverlap.lean) counts agreement only in the five declared columns. For each row the two symbol frequencies in its square and its internal target degree sum to four. The three cyclic rotations have equal frequencies. For the two orders with the same first label the frequencies sum to three for a common symbol outside the marked triple and two for a fifth symbol.
* [OrbitBounds](../../../lean/MathProofs/TomarPencil/OrbitBounds.lean) shows that a double fifth symbol meets each of the six available common symbols once in its three rotations. If a common singleton occurs, there are exactly three double fifth symbols. [SlotStructure](../../../lean/MathProofs/TomarPencil/SlotStructure.lean) proves that a regular input satisfying matching has one pattern on all six squares. Uniform squares have no internal targets and themselves form aligned subarrays. Mixed squares have three internal target edges each. `TD.Skeleton.reject_pattern` rejects every other pattern. See Proposition 3.
* [BundleGraph](../../../lean/MathProofs/TomarPencil/BundleGraph.lean) uses the twelve affine blocks through the common direction point as anchors. A vertex at an anchor is a set of nine candidates through it with no repeated ordered pair, covering all targets incident with the anchor. Adjacency across different anchors requires disjoint sets of covered pairs, including pairs away from both anchors. `TD.Skeleton.reject_anchor` rejects an input if even one anchor has no vertex.
* [TargetCount](../../../lean/MathProofs/TomarPencil/TargetCount.lean) counts 10,530 ordered disjoint block pairs and removes 810 distinct pairs in the fixed spreads. Each vertex covers 810 targets. [CliqueCover](../../../lean/MathProofs/TomarPencil/CliqueCover.lean) proves `afterNine_iff` for any prescribed vertex and pivot policy. A successful residual search gives one compatible vertex per anchor, including the prescribed one. Conversely twelve such vertices exhaust the 9,720 targets by counting and leave a partition into 99 candidates after removing the first vertex. See Proposition 5.

### Exact remaining hypothesis

```lean
theorem exclude_of_cliques (h : CliqueCases P L) : IsEmpty (Pencil A)
theorem cliques_iff_packing : CliqueCases P L ↔ PackingCases P L
theorem cliques_iff_parallel : CliqueCases P L ↔ ParallelCases P L

def CliqueCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.Classified) →
      ExactCover.Divisible S.pool S.targets → ∀ F, S.Packing U D o F →
      ExactCover.Divisible S.pool (S.targets \ S.used F) →
      ∀ t ∈ S.bundle U o, (∀ Y ∈ D, S.weight Y t = 3) → S.Vertex t F → ¬ S.Clique o t F
```

These equivalences leave precisely the general nonexistence assertion. The original `exclude_pencil complete` requires `A.LineCap`. The original `exclude_of_labels label_census` requires `ParallelCases P L`. The new graph formulation makes the same parallel rejection test without pivot quantification. No external classification or search result has been assumed as an axiom.

In the **mixed case**, pages 22–24 give a computer-assisted proof excluding the required packing. [mixed.py](../../../preprints/tomar-pencil/verification/mixed.py) normalizes the shared side symbols independently in each of nine positions. Eighteen grids pass the first test. Across all slopes and translations, 528 configurations pass the diagonal tests, six admit six distinct lines on each side and zero admit one further spread. An independent check generated the order-three arrays from coordinates, tried permutations as spread choices and tested completion to a Latin square directly. It reproduced the counts by slope. This exclusion is outside Lean. The formal proof would still have to derive the three classes, couple the labels across squares, justify the enumeration and check the final impossibility.

In the **uniform case**, the alignment argument applies to all nine squares. The page 20 computation treats one choice of four columns and directions with every admissible fifth column. There is no proof here that it covers every uniform input. The remaining work is to rule out the specified clique for arbitrary uniform designs, including the possible choices of directions, subarrays and fifth column. The general classification and SAT exclusions used in Tomar's Section 7 have not been formalized.

### Checks

* Checked Lean commit `9e408d562563edda8e0b39a5a5b03b72afb2ac54` in a separate fresh source directory under the exclusive `/tmp/math-lean-build.lock`. The family output path was empty at the start. The dependency path included only that output path and the pinned packages. Used elan's Lean 4.35.0 (`eb6cafb7`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o …` in import order. Free space before individual modules was at least 1,644,411,068,416 bytes, checked against a 100 GiB floor. No fetched scripts or hooks ran.
* All **148 modules** of this family including the umbrella passed. Compared the source, object, build and audit lists and checked source identity against the checkout. This is a family build. The source scan found zero occurrences of `sorry`, `admit`, `native_decide`, `unsafe` or `axiom` in the family, umbrella and audit.
* [TomarPencilAudit.lean](../../../lean/TomarPencilAudit.lean) ran in the same environment with warnings as errors and zero import trust. Its 38 explicit axiom reports are standard-only. It also checked all **3,588 declarations**, including **2,268 theorems**, for dependencies. The union was exactly `propext`, `Classical.choice` and `Quot.sound`.
* Paper and checker commit `9c349037c67e0f012587eeaf07d71318c4a0de83`. The two separate cached Tectonic builds used source epoch `1797336000`. Both copies of the 25-page PDF match the committed file byte for byte. All 17 fonts are embedded. The five added pages were rendered and inspected. PDF SHA-256 `6038df1891deb1cb562cf44f20cf2c49f5cec68c1c6dc0f5e32817f322f7fa29`. TeX SHA-256 `60e901daa2b4080da0c4086e54c6184bd2d4c115b3ee5f0f6bb3fe4e2846b74f`.
* No new whitespace findings since the merged base. The full branch retains 196 findings across 55 historical research files unchanged since `70ddf9da5`.

Earlier passes below record the statements, hashes and module counts at their respective commits.

## Fourth formalization pass

Resumed from `8f26e8b21b2a8677538f0c545cea9140d0aae9d5`. Integrated master through #174 (`795e6ef3`) in `4ecb0d4fe`, through #175 (`c6deddc7`) in `8b466d346` and through #178 (`4878de56`) in `e21f6ccdf`. Against this master, the shared index and import file contain only additions for #165. No other paper or proof family was changed by the #165 work.

### What closes

The [grid application](../../../lean/MathProofs/TomarPencil/GridCoverage.lean) now supplies

```lean
theorem label_census : LabelCensus P L Projections.book
theorem complete : Complete A
theorem Pencil.concentrated (D : Pencil A) : D.Concentrated
```

The inherited branch had the four certificate families and an unverified final assembly. The first fresh pass reached all four families and exposed a mismatch between the numerical codes in `Tiles.remaining` and the four names `Family0.code` through `Family3.code` in `named`. Unfolding those names in the membership simplification fixes the proof. No profile, chart or row table was changed.

Each board gets a common numbering and each packet a labeled panel. The endpoint masks join the panels. The bridge and route certificates transport the three grids together to a chart. `Board.Naming.fitsAll` uses a single key for pairs across the four singleton directions. The six atlas batches contain 56, 56, 56, 56, 56 and 42 charts. `Atlas.verified`, the four `covered` theorems, `Projections.verified` and `Catalog.verified` give all the inclusions and the final incompatibility. See the [theorem map](../../../lean/docs/tomar-pencil.md) and pages 14–15.

A separate calculation read the Lean tables as data. It reconstructed the 102, 432 and 414 layouts, the quota test and all twelve local panel sets. It checked the bridge and route changes of coordinates, slot labels and admissible rows. It matched 1,288 tables with 189,284 rows. These checks supply independent evidence. Lean uses the certificates in its own source.

| Profile | Panel counts by packet | Compatible mask triples | Representative products | Routes | Panel triples |
|---|---|---:|---:|---:|---:|
| 0 | 16, 16, 16 | 8 | 1 | 8 | 64 |
| 1 | 88, 8, 44 | 4 | 1 | 8 | 32 |
| 2 | 400, 24, 312 | 24 | 6 | 88 | 352 |
| 3 | 976, 976, 976 | 944 | 42 | 1,248 | 27,648 |
| Total | | 980 | 50 | 1,352 | 28,096 |

### Exact remaining hypothesis

The two original interfaces retain their parameters. `exclude_pencil complete` now needs only `A.LineCap`. `exclude_of_labels label_census` needs only [`ParallelCases P L`](../../../lean/MathProofs/TomarPencil/TripletCases.lean). The latter asks for a pivot making `S.search` empty on **every** regular skeleton with the three subarrays, nine Latin squares and common direction. The unrestricted line bound is stronger. The sharpest application here is

```lean
theorem exclude_of_packing (h : PackingCases P L) : IsEmpty (Pencil A)
```

The exact outstanding sufficient condition is [`PackingCases`](../../../lean/MathProofs/TomarPencil/CommonBlock.lean), with all quantifiers shown below.

```lean
def PackingCases (P L : Type*) [DecidableEq P] [DecidableEq L] : Prop :=
  ∀ T : TD P L, ∀ S : T.Skeleton, S.Regular → ∀ U D,
    T.Pieces S.extra U D → T.Squares S.extra U D → ∀ o ∈ S.axisPts,
      (∀ Y ∈ D, ∀ V ∈ S.cols, S.Straight Y V o) →
      (∀ Q : S.Selection U D o, Q.Matching ∧ Q.BalancedTargets) →
      ExactCover.Divisible S.pool S.targets → ∀ F, S.Packing U D o F →
      ∃ pivot, S.afterNine F pivot = ∅
```

* Pages 16–17 give the restrictions. Two rows in an off-diagonal square force the common marked block and exactly two rows in each cyclic rotation. The internal target graph must be a matching, and its size agrees across the three rotations. In any successful cover the spreads using this block form one family of exactly nine. The lower bound counts 54 distinct transversal rows. The upper bound uses nine possible blocks in any fixed side column and forbids reuse of a pair.
* [`afterNine`](../../../lean/MathProofs/TomarPencil/ResidualCover.lean) removes **all** pairs in the nine completed candidates. The 99-step search uses the original pool and requires each selected pair set to lie wholly in the remaining targets. From a hypothetical success of the full search, `unpack` extracts compatible spreads and `afterNine_nonempty` proves success for any residual pivot policy for the extracted nine. The open condition requires an empty search for some pivot for each admissible choice of nine. `parallel_of_packing` proves sufficiency.
* [`ExactCover.divisible`](../../../lean/MathProofs/TomarPencil/PairDivisibility.lean) proves a general necessary test on intersections with a set of targets. `TD.Skeleton.reject_nine` handles nine rows with 72 mutual ordered targets when each candidate contributes zero or 30. Pages 18–19 give a regular parallel example with a valid nine-spread family that fails this test. The new [independent example checker](../../../preprints/tomar-pencil/verification/packing.py) verifies 36 subarrays, 405 distinct unordered pairs in the nine spreads and all 81 incident targets. Its enumeration of 314,928 choices gives 972 candidates with witness intersection sizes 0, 1 and 6 occurring 384, 576 and 12 times. This numerical example is outside Lean.

The [family checker](../../../preprints/tomar-pencil/verification/affine_family.py) proves Proposition 2 on page 20 by a separate computation. Holding the four affine columns and directions of page 18 fixed, it enumerates 648 transversals and all 63,666 partitions into nine transversals. Of these, 51,840 lack a candidate for a pair of affine blocks, 11,664 for an affine block and a row, and 144 for two rows, in that order of testing. The other 18 have nine-row divisibility witnesses. A second calculation chose one affine line per column and direction first, then covered the remaining 24 points by transversal rows. Its set of 7,776 possible spreads before imposing the fifth column agreed exactly with the coordinate enumeration. It also reproduced the 648 transversals. No symmetry quotient is needed for this check.

There is no proof here that every remaining design fails the residual search. The classification and the 1,855 SAT exclusions used by Tomar in Section 7 have not been formalized. The theorem does not address other intersection profiles or the existence of a plane of order twelve.

### Verification on bakkie

* The checked Lean commit is `35fdb09c73405f866a6485ba961a977ebe9bdb15`. The toolchain is Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) via elan. The nine dependency revisions match the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The manifest SHA-256 is `9957e236de957d7118a8a018622500ae3d787ddf94ef90691c0cb79baa843350`.
* The final fresh build used a git archive of the family sources, the audit and the toolchain and Lake files. It started with an empty family output path. `LEAN_PATH` supplied only that path and the pinned dependencies. The build held exclusive locks on `/tmp/math-lean-build.lock` and the shared repository build lock. It started with 1,646,845,272,064 bytes free and checked for at least 100 GiB before every module. No fetched scripts or hooks ran.
* Compiled each source in import order with `lean --trust=0 -s 65536 -DwarningAsError=true -R . -o <output> <source>`. All 135 proof modules and the family entry point passed with empty logs. This covers the Tomar pencil family. All 136 archived Lean files and the separate audit matched the checked-out sources byte for byte. The scoped source scan found no `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`.
* Kernel replay of the fresh output with `taskset -c 0,1,2 leanchecker --verbose MathProofs.TomarPencil` under the same two locks exited successfully. Its 136 module names agree exactly with the source and audit lists. The #178 merge left the family sources, audit, toolchain, manifest, Lake configuration, paper and checkers byte-identical to the verified versions.
* [TomarPencilAudit.lean](../../../lean/TomarPencilAudit.lean) checks types, prints 21 dependency lists and calls `Lean.collectAxioms` for every family declaration, including private declarations. The two audits had identical output. The 136 module names matched the complete source list. Of 3,399 declarations, 2,105 are theorems and 1,294 are other constants. The union consists of `propext`, `Classical.choice` and `Quot.sound`. There are zero nonstandard axioms. Each of `label_census`, `complete`, `Pencil.concentrated`, `exclude_pencil`, `exclude_of_labels`, `parallel_of_packing` and `exclude_of_packing` uses exactly these three. The explicit remaining spread premise is visible in the type checks.
* The paper and example checkers are at `2811e4326ba6aaf37a9c5208561d163e03efeefe`. The PDF has 20 pages and 16 embedded fonts. Two separate builds with Tectonic 0.17.0, the cached LaTeX bundle and `SOURCE_DATE_EPOCH=1797336000` were byte-identical. Neither TeX log reported overfull boxes or missing characters. [Reproduction details](../../../preprints/tomar-pencil/README.md#reproduce-the-pdf).
  * PDF SHA-256 `d61a806e1ad2ddb665f6f79e95ad1673be747bcb7e1ce087e8303a4882bfeba0`
  * TeX SHA-256 `9498d1020707905731d5353c43559232abb1451cc55463a4be395b166a7ad3a6`
* The diff for this pass is whitespace-clean. The full PR comparison with master also includes 196 pre-existing whitespace findings in 55 historical research files. Every affected file is byte-identical to the resumed branch. Those records were left untouched.

The earlier verification records below describe their respective commits.

## Third formalization pass on 15 December 2026

I started from `a4b5f534e0932ae918e4351b7e98acacb2ccfe8a` and first integrated master `324d25f28ac9f7a1459ec0a558a6fd69b65c8106` through #149 and #167 in `03887f57ec77f0c5f5201b4f528a2628263711c0`. After the build I incorporated master `41d9053bd0b1a5dca540707d52b6e35f491cf440` through #171 and #173 in `06d303ff4450ae7a62ccdaf999482a1fff03e6de`. The diff of the shared index and family imports against this master contains only the #165 additions. The Tomar pencil Lean sources, toolchain, Lake configuration and manifest are byte-identical to the checked tree. The follow-up integration also left the paper files unchanged. The [theorem map](../../../lean/docs/tomar-pencil.md) gives the declarations. Pages 10–13 of the [paper](../../../preprints/tomar-pencil/paper.pdf) explain the new reductions.

### Repeated zeros in a packet

A degree-three zero occupies a diagonal. The 15 possible cell pairs for any degree-two zero avoid that diagonal as a subset. In one family of colors a cell requiring all available neighbors forces each of them to reserve a link. Lean proves the capacity test and checks it on the exceptional zeros. For two types the forced contacts in three packets demand three different special pairs but one is forbidden. In two others the same test on a single grid forces an edge within a zero group. `Board.Sieved.four` accounts for multiplicities and all allowed permutations.

For each packet there are one to three degree-three zeros. Choose one, normalize its diagonal and list the cells of each repeated zero as a bit mask. A pair cannot lie in a chosen diagonal. No cell can occur more than twice. The three lists have lengths 102, 432 and 414. `Board.Sieved.placement` maps all repeated zeros injectively to the selected masks and proves exact cell membership. These are covering lists before labeling. They still include layouts that cannot occur together.

### Exact covers and list inclusion

The [projection data](../../../lean/MathProofs/TomarPencil/Projections.lean) contain four row tables and corresponding pivot tapes per entry. Each row has three cell and three slot digits. `ExactCover.Tape.branch` checks coverage of every live row at the selected object. `ExactCover.Pick.front` reorders any actual partition at that pivot, preserving the pair mask. `Tape.Row.conflict` prevents deletion of a disjoint part. `Tape.inclusion` proves that the resulting mask belongs to the supplied list. The proof is independent of the board search's pivot choices. The traversal is bounded by nine steps.

`Projections.verified` checks the numbered searches and exact equality of the projected entry list with `Catalog.entries`. For a matching board, `Board.listed_of_fits` derives all four list inclusions. For each direction, `Board.Fits` needs a map from object numbers into board objects and a numerical representative of each admissible single row, with correct object membership, column bits and pair mask. `Board.FitsAll` uses the same pair key in all directions.

I wrote and ran two independent checks in scratch, reading Lean data only. I copied the checked sources to the [verification directory](../../../preprints/tomar-pencil/verification/). No fetched script or Git hook was run. [Reproduction instructions](../../../preprints/tomar-pencil/#independent-check-from-the-four-types) specify the orders, filters and counts by type.

* `labels.py` starts with the four codes in `Tiles.remaining`, assigns the 27 edges by degree capacities and endpoint bounds, and checks colorability of the normalized grids. Of 58,577 edge assignments, 980 admit grids passing the tests. The 28,096 resulting labeled charts agree as a set with the expansion of all 322 catalog entries under the allowed symmetries. Distinct entries have disjoint expansions.
* `numbered.py` reconstructs the 189,284 candidate rows, the 11,018 masks counted across lists and every packed certificate. Widths, row digits, pivot tapes and mask lists all matched. This is a separate calculation from the earlier unrestricted orbit search.

### Triplets and misaligned triples

In each of the three columns away from the common triple, the three marked triples partition the symbols. A pair from equally labeled triples determines a row internal to that subarray. A mixed pair must use the third label in the remaining column. `TD.Pieces.squares` proves this for every ordered choice of sides. It forces nine Latin squares of order three before one fills the common and distinguished columns.

In any subarray the marked affine symbols meet every transversal row in one or four positions. The other four blocks of a candidate spread must have total mark count divisible by three. If two columns have marked lines, a noncollinear triple in a third gives three residues where only two assignments of directions are possible. If all four are lines with differing directions, taking a pair of marked lines and then exchanging the two directions yields a missing target. `TD.Skeleton.reject_misaligned` proves rejection of such cases. In the actual pencil, `Pencil.aligned_triplet` uses the second axis to supply a single direction for all twelve triples, so excluding only those regular designs suffices.

### Local verification

I built an archive of tree `61d5b5265799d86460ffa2a0e96c6aa574359272`, the tree of [the Lean source commit](https://github.com/derekblair/math-proofs/commit/20b8f1e96813b7f3e663c46e77ad9c0f4bac14b6). All nine cached dependencies matched `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The compiler was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

* The 89 modules and the family entry point compiled into an empty output directory in import order with `lean -s 65536 -DwarningAsError=true -R . -o …`. This fresh build covered the Tomar pencil family. I used the shared dominic build lock and checked disk space before each unit. The root filesystem had 111 GiB available at the start. Kernel replay with `taskset -c 0 leanchecker --verbose MathProofs.TomarPencil` succeeded. I compared the sorted module names for the build and the replay. The two lists match exactly, with 90 entries each.
* The scoped source scan found zero occurrences of `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`. I ran `Lean.collectAxioms` on all 1,998 family declarations, including 1,304 theorems. Their exact union was `propext`, `Classical.choice` and `Quot.sound`. The `#print axioms` results for `exclude_pencil`, `exclude_of_labels`, `eight_of_labels` and `triplets_of_squares` each contain only those three. `Projections.verified` and `Catalog.verified` use only `propext` and `Quot.sound`. The three layout counts use only `propext`. I checked the theorem types separately to distinguish explicit premises from axioms.
* Two separate [plain pdfTeX builds](../../../preprints/tomar-pencil/#reproduce-the-pdf) yielded byte-identical, 220,725-byte PDFs with 13 pages. I checked both TeX inputs against the committed source, compared the PDF files and inspected all 13 rendered pages. There were no overfull boxes or missing characters.

| File | SHA-256 |
|---|---|
| [`paper.tex`](../../../preprints/tomar-pencil/paper.tex) | `02518c247b8d4dbd9d497af0450943dc8d6fe3142392e6ea84b55f32ba4ff3e6` |
| [`paper.pdf`](../../../preprints/tomar-pencil/paper.pdf) | `5f5122f1b6d359f926b7fe0d6eec9e3d1561692201e53c11a25252d6c3e139b6` |

## Second formalization pass

I started from `425e0859a82ba733d3d4efc3d26ffe492bc75d07`. I incorporated master `379cd50b7e949009bb884ae26d104fb4b3dbe52b` at `eb299f96b90b33b07ce5f2d002acd047882ae969`, preserving the index entries and imports for #165, #168 and #170. I also incorporated master `0ed875e0c1b436de2e45bfc1cbfd3cdf2660da78` through #169 in `a3e59e16795ce10371eec86619812a7942eee356`. The fetched scripts and hooks were not executed. The [theorem map](../../../lean/docs/tomar-pencil.md) gives the file and declaration names.

### Eleven exclusions before the grid census

Suppose two zeros of one group have the same deficit vector (0,1,2) after reordering the packets. In the first packet those zeros each occupy a diagonal. The two diagonals and the remaining three cells can be lined up into three triples with no post repeated in a triple. For the first two cells of each triple, all their partners in the disjointness graph lie in that triple. Counting all contacts with a cell proves that the two color quotas account for every link exactly once.

Each certificate on page 7 of the [paper](../../../preprints/tomar-pencil/paper.pdf) assigns weights to the zeros. Lean checks a local upper bound for each triple by trying both possible color families and absence for the link between the first two cells. It also checks the decoding of the groups with multiplicities and the sum of the charges by packet degree. In eleven types the required sum exceeds three times the local bound. `Board.Sieved.eight` places every surviving board in the resulting list. This gives coverage by eight types without asserting that each occurs.

### Six-row completion

The block design, axis and distinguished column form a `TD.Skeleton`. The previous fields of `TD.Extension` are preserved, with these common data factored out. The six transversal blocks in an off-axis spread miss three symbols in each affine column. Every nontransversal block other than the axis that avoids all six must use such a triple. Two points of the triple determine its block. Thus the six rows recover the whole spread and determine its index uniquely.

The exact-cover search starts with the ordered pairs of disjoint blocks and removes pairs in the nine fixed spreads. It tries all six-row subsets, completes each using the block design alone, and keeps the ten-block sets whose pairs are targets. The 108 remaining spreads of any extension give a partition of the targets by these candidates. `TD.Extension.search_nonempty` proves that for every legal pivot selection such a partition gives a search result. In particular, a target with no candidate certifies rejection. This is a proof about the search, with no claim to have run it on all designs.

### Verification on 15 December 2026

The fresh build used an archive of tree `04fb6b071391b3382b4c95c8de74383aebf8a169`. I verified that this is the tree of [the Lean source commit](https://github.com/derekblair/math-proofs/commit/5952345e93e4f410bf2ae71e7e797a7aa66b3af0). All nine cached dependency revisions matched `lean/lake-manifest.json`, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The pinned compiler was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

* I compiled all 60 family modules and the umbrella in import order with `lean -s 65536 -DwarningAsError=true -R . -o …`, using an empty output directory under the shared build lock. The root filesystem had 111 GiB free at the start. All 61 units passed kernel replay with `taskset -c 0 leanchecker --verbose MathProofs.TomarPencil`. These checks cover the Tomar pencil family.
* The scoped source scan found zero uses of `sorry`, `admit` or `native_decide`. I ran `Lean.collectAxioms` on all 1,421 declarations in the family, including 941 theorems. The union was exactly `propext`, `Classical.choice` and `Quot.sound`. Both `exclude_pencil` and `exclude_of_searches` use these three. `Columns.verified` and `Catalog.verified` each use just `propext` and `Quot.sound`. The two outstanding premises are ordinary theorem arguments.
* Two separate [pdfTeX builds](../../../preprints/tomar-pencil/#reproduce-the-pdf) produced byte-identical nine-page PDFs of 196,777 bytes. I inspected all nine rendered pages. I also decoded the eleven rows on page 7 from the PDF text, checked their group codes and weights against `Columns.tests`, and independently recomputed each maximum and total. All eleven maxima equal the displayed bounds, and each total exceeds three times its bound.

| File | SHA-256 |
|---|---|
| [`paper.tex`](../../../preprints/tomar-pencil/paper.tex) | `e88483cd9a079e4c3aee201bafd1680289215f9766407c4e9b6fe0b285f978f3` |
| [`paper.pdf`](../../../preprints/tomar-pencil/paper.pdf) | `12cd260536d6d683648bff4e4de36b50909399586efc9c9400e25c5a0dae4aef` |

## First formalization pass on 14 December 2026

I checked the starting draft at `ad3a79eaeb8a908c10108d7c0b9f384a956b1c69` and incorporated master `17fa64c155a015b3d83be2738fa33bdbc5b71d82` into its branch in `1ada4d47207b5ad11ddce86e76ad52a642da9319`. The follow-up integration in `8f8b8fcb1f33025b4e8b71a5546951db691e7195` also preserves the index entry from #157. The dossier and the earlier independent Python search were left unchanged. This pass did not execute any of those scripts or fetched hooks.

The [theorem map](../../../lean/docs/tomar-pencil.md) follows the constructions from the incidence axioms. In particular, `Pencil.sieved` proves necessity of the endpoint, parity and coloring tests on actual grids. A full block supplies the four radials and nine transverse lines of the concentration criterion. `Pencil.projection` turns each singleton radial into a cover of the 27 cells and 27 active slots. `ExactCover.exhaustive` and `Board.Cover.hit` prove that a pivot search of the generated rows retains a mask supported on the actual pairs. `Pencil.transport` connects those masks to the earlier compatibility proof.

The additional deficit reduction starts from the six cross-group edges at each zero. The three deficits sum to three and none can equal three in a free board. The seven labels are therefore the balanced vector and the six orders of (0,1,2). The kernel verifies the lookup for every triple of labels, the index used to find possible third triples, a list of length 188 and the reduction under the six packet orders to a list of length 34. An unbalanced vector repeated across triples would force their common edge into two packets. Applying this additional exclusion leaves 19 types. `Board.Sieved.normal` proves coverage by that final list. These are types of deficit matrices before grid placement. The [paper](../../../preprints/tomar-pencil/paper.pdf) explains why they differ from the 322 residual charts in the earlier computation.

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
* Two separate [pdfTeX builds](../../../preprints/tomar-pencil/#reproduce-the-pdf) from the same source produced byte-identical seven-page PDFs of 187,390 bytes. I inspected all seven rendered pages.

| File | SHA-256 |
|---|---|
| [`paper.tex`](https://github.com/derekblair/math-proofs/blob/425e0859a82ba733d3d4efc3d26ffe492bc75d07/preprints/tomar-pencil/paper.tex) | `264bf36a01c11cb522db6b56ab3c6aea4e7944b902f975056f5f875e77b8b58f` |
| [`paper.pdf`](https://github.com/derekblair/math-proofs/blob/425e0859a82ba733d3d4efc3d26ffe492bc75d07/preprints/tomar-pencil/paper.pdf) | `5f78db5754b0fc0a5b80625458ceb69fd482d97b64e4bf84c34033beb2709b8e` |

## Original verification at the preceding draft

### Source and scope

I inspected draft [#165](https://github.com/derekblair/math-proofs/pull/165) at `959959338c9af36b71de1af2c2f4785b60613167` and incorporated master `9a576cbcf7cecf471158dbcfb8d35a0f90969c01` into its branch in `22171c78bd57051b17e13b8ea0e814e8acb66c4f`. The [original proof](../../../research/tomar-all-pencil-exclusion/PROOF.md) distinguishes the computational zero-block-free assertion from the corollary about an actual plane. The [new paper](../../../preprints/tomar-pencil/paper.tex) makes the same distinction.

I treated the fetched research scripts as data. I did not run or compile them, use their replay commands or run fetched Git hooks. The independent search is new code. The [reproduction instructions](../../../preprints/tomar-pencil/) use just the Python standard library for the finite search.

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

I regenerated the complete [Lean catalog](../../../lean/MathProofs/TomarPencil/Catalog.lean) byte for byte with Python 3.14.4. Its SHA-256 is `6e630d49caa682997abe7ca55fdf33a16564d3b718c46c6e0980fd6c16bda8b9`. A fully concentrated positive control outside the search has four disjoint projection masks with actual covering rows.

### Original formal boundary

The [Lean map](../../../lean/docs/tomar-pencil.md) lists each lemma and its assumptions. `TomarPencil.residual_exclusion` and `TomarPencil.Pencil.concentration_forces_third` are unconditional implications about the supplied tables and the concentrated configuration, respectively. The final statement is `TomarPencil.exclude_pencil (cover : Complete A) (cap : A.LineCap) : IsEmpty (Pencil A)`. Neither hypothesis is silently postulated.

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
