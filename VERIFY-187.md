# Verification of PR #187

**PARTIAL.** Lean proves the exact number of linear extensions on the PR's original input type, with no cover, core order or genericity witness supplied. It proves a fixed-parameter bound on the number of algebraic stages. The [paper](preprints/hasse-vertex-cover-fpt/paper.pdf) gives a bit-time argument. **Lean still needs a proof that a single deterministic machine returns the count within that bit-time bound.**

## Statement checked

The starting head was `294dd8653d2158f303042e759c5ec46dcddaf641`. Merge `ed8b4128bdf2154f1f74192367547533df2f2c98` first incorporated master `8f73672eb43ffd53f57d53417920a7250333fcf0`. The incoming PR used two independent report directories. It had no entries of its own in the package root or manuscript map. All master imports and catalogue entries are preserved. The new proofs continue the report's standalone Lean module layout.

[VertexCoverFPTTarget](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean) specifies a finite strict partial order by an irreflexive transitive Boolean table. A permutation maps each label to its rank. The count is the cardinality of the permutations respecting every true comparison. A Hasse edge is a true comparison with no strictly intermediate label. The cover predicate asks for either endpoint of each such edge. The bound applies to **every** upper bound `k` on the minimum cover size, including the minimum itself. Neither `k` nor a witness is part of the input.

The original proposition `HasseVertexCoverFPT.HasseCoverCountingFPT` asks for a single Mathlib TM2 machine, a primitive-recursive multiplier and one absolute natural exponent. The input is unary size, a false delimiter and the row-major comparison matrix. [HasseFiniteTarget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiniteTarget.lean) proves that the length is $L=n+1+n^2$, so polynomial dependence on $L+1$ and on $n+1$ are equivalent up to the absolute exponent. Output uses `Nat.digits 2` in little-endian order. The initial and final stacks and state are those in Mathlib's `initList` and `haltList`.

The pinned `FinTM2.Γk₀Fin` field requires finiteness only for the input alphabet. The stronger `FiniteAlphabetFPT` explicitly asks for finite alphabets on **all** stacks. Its implication to the untouched original target is proved. Neither machine proposition has been discharged. This extra condition records the intended implementation discipline. In particular, the finite control and finite collection of push instructions already limit which symbols can be pushed.

## Exact count

The main declarations below are in `HasseCounting`.

1. [HasseInput](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInput.lean) constructs the order on input labels, proves that its covers are the specified Hasse edges and identifies rank permutations with inversion-free full lists. [HasseGreedy](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGreedy.lean) scans pairs, tests for intervening vertices and takes both endpoints of every uncovered edge. Each addition grows the intersection with any witness by at least one. Thus `chosen_cover` and `chosen_le` give a cover of size $h\le 2k$.
2. [HasseOrders](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrders.lean) partitions full extensions by their subsequence on this cover. Each fibre is equivalent to the fixed-core problem. The existing [fixed-core theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFixedCoreCount.lean) enforces comparisons between outsiders as well as comparisons touching the core. [HasseGapBoard](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapBoard.lean) proves that the allowed lists of distinct labels are exactly the filled slots in the gap construction.
3. [HasseIntervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIntervals.lean) uses an empty slot at zero, the $h$ fixed core positions and $h+1$ free gaps. The type of an outsider records its lower endpoint and the distance of its upper endpoint from the end. Retaining unused endpoint pairs makes the dimensions $M=2h+2$ and $R=h+(h+1)^2$. [HasseCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCount.lean) proves the bounds on both dimensions, at most $(2k)!$ orders and total population exactly $n$.
4. [HasseRows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRows.lean), [HassePositions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePositions.lean) and [HasseLabelCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLabelCount.lean) identify tuple positions with the actual occurrences of each type. Each row family has precisely the product of the type factorials in independent labelings. [HasseInterpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolation.lean) identifies the generating series with the moment product and applies [integer perturbation](research/reports/2026-11-29-hasse-vertex-cover-fpt/CoMoMRecursiveGeneric.lean) on all restricted alphabets. This includes singular input matrices.
5. `answer_exact` in [HasseCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCount.lean) states `answer I = (count I : ℚ)` for every input. [HasseBatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBatch.lean) computes the same coefficient by initializing each array entry on the smaller alphabet and advancing an entire array per level. [HasseSampling](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampling.lean) evaluates the Lagrange sum directly at zero. [HasseCost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean) identifies the resulting `algorithm I` value with the same count. No nonempty-input assumption is required.

## What the bounds measure

* [HasseStages](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStages.lean) proves that one point requires at most $(M2^{R+M}+2)^R(n+1)$ charged stages. The count includes the scalar and all child cells at initialization, with even unused cells charged. A negative active target or empty alphabet costs one stage. Subsequent active levels reuse the preceding array. [HasseSampling](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampling.lean) charges the full grid for tests and allows one grid traversal per retained interpolation term. [HasseCost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean) proves `counting_stages`, including `Nat.Primrec rate` and at most `rate k * (L+1)^2` stages summed over core orders. An array solve or a test of the entire minor product is one algebraic stage. The stage counter excludes bit arithmetic, input preparation, enumeration overhead and the final factorial computations.
* [HasseMagnitude](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMagnitude.lean) proves natural integrality and a size bound by convolution induction on the sum of replication and degree. [HasseSamples](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSamples.lean) bounds the sampled integer matrices. [HasseStored](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStored.lean) establishes the invariant initially, in the scalar and cell calls and at every stored level up to $n$. It includes overshooting offsets. [HasseBitBudget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBitBudget.lean) separates the parameter multiplier from the quadratic bit bound for normalized values.
* [HasseFractions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFractions.lean) bounds a representation by two integers of absolute value at most $2^b$, with nonzero denominator. The bounds include unreduced products and cross-multiplied sums. [HasseInterpolationSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolationSize.lean) covers the Lagrange sum and arbitrary subsums. [HasseReconstructionSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReconstructionSize.lean) covers multiplication by the factorials and every partial sum over core orders, with a primitive-recursive factor times $(n+1)^3$ in the exponent. These are bit lengths up to sign and an additive constant.
* [HasseDeterminants](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDeterminants.lean) and [HasseSystemSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemSize.lean) bound determinant expansion and CE/PC row evaluations. [HasseCramer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCramer.lean) proves `Ready.cramer` for an actual successor cell. Its input to Cramer's rule is the right side from the preceding array. The denominator is nonzero and the quotient equals the new cell. The right-side **value** is bounded by applying the system operator to the normalized solution. An implementation must still compute that right side from the preceding array. [HasseSolveBudget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSolveBudget.lean) bounds both determinant representations by a primitive-recursive parameter factor times $(n+1)^2$ bits up to sign and an additive constant.
* [HasseRecovery](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecovery.lean) proves `restore` for any integer pair representing a natural number. It proves exact divisibility at the Cramer step, including for unreduced cross-products. The combined theorem `algebraic_output` gives the count, the stage bound, a bounded fraction whose exact integer division recovers the count, and at most $n^2+1$ output bits. This is a mathematical readout property. It leaves the physical division and output trace open.

## Remaining obligations

1. Implement the input scan, core permutation filtering, census, finite type numbering and offset/row enumeration on explicit finite records. Prove the correspondence with the mathematical reindexings, including `Fintype.equivOfCardEq`, and charge their generation uniformly. The current algebraic definitions freely use finite sets, chosen equivalences and noncomputable operations.
2. Implement grid selection by actual minor tests, sharing of materialized arrays, generation of row coefficients and right sides, and exact signed arithmetic. Prove that the individual operations, intermediate representations, normalization after division, and memory access together meet a primitive-recursive parameter factor times a polynomial of fixed degree. Include interpolation, labeling and accumulation. Bounds on values and stage counts alone give no such machine trace.
3. Compose those procedures on one finite-control machine. Prove a run from the specified input to the exact binary output with all other stacks cleared and the prescribed final state. Exhibit the primitive-recursive multiplier and absolute exponent for the **total** transition count. This is the missing witness for the original headline.

The [research report](research/reports/2026-11-29-hasse-vertex-cover-fpt/) also discusses jump profiles, modular width and other applications. The audit includes the Lean lemmas in both report trees. This receipt concerns the Hasse vertex-cover counting headline only.

## Local verification

The proof sources at commit `fd8362fa024f1112afd356ec9b602376398e6cb0` were checked with the repository pin, Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) via elan and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package revisions matched the lockfile. The fresh proof build used a new empty output directory and only the pinned package libraries. No fetched scripts or hooks were run.

All **90 modules** passed fresh compilation with warnings as errors and single-threaded kernel replay. There were 67 counting-report modules and 23 companion modules. Every compiled object matched the corresponding independent development build byte for byte. The build directory contained the 85 initial modules before the five final modules were added. Both groups were replayed against their imports. The final audit ran against the complete set.

| Audit | Count |
| --- | ---: |
| Module constant entries | 1,702 |
| Declarations attributed to the owning module | 1,701 |
| Theorem entries including generated theorems | 1,192 |
| Named source theorems and lemmas | 500 |
| Public names individually checked with `#print axioms` | 479 |
| Private named proofs | 21 |
| Distinct axioms used | 3 |
| Additional axioms | 0 |
| Placeholders or native decision calls | 0 |

The [combined audit](lean/HasseCoverAudit.lean) checks the axiom dependencies of all owned declarations including private and generated ones. It prints the principal results individually. An additional pass printed every public theorem and lemma. Seven used no axioms, 12 used only `propext`, 43 used `propext` and `Quot.sound`, two used `Classical.choice` and `Quot.sound`, and 415 used all three. The last group includes `HasseCounting.algebraic_output`. A source scan checked both standalone trees and the audit for proof placeholders, native decision calls and new axiom declarations.

**Reproduction.** Copy the Lean sources from [the counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/) and [the companion report](research/reports/hasse-vertex-integrity-gkz/) into a single empty directory, keeping the bare module names. Copy [HasseCoverAudit.lean](lean/HasseCoverAudit.lean) beside them. Set `ELAN_TOOLCHAIN` from `lean/lean-toolchain` and put this directory first on `LEAN_PATH`, followed by the dependencies' pinned library directories. Use `LEAN_NUM_THREADS=2` for compilation. In that directory compile each stem below with `lean -DwarningAsError=true -o NAME.olean NAME.lean`. Check the audit with `lean -DwarningAsError=true HasseCoverAudit.lean`. Replay the named modules with `LEAN_NUM_THREADS=1 leanchecker -v` followed by their names. The two groups were built and replayed in order in the same fresh directory.

```text
HasseGapReconstruction HasseFixedCoreCount VertexCoverFPTTarget VertexCoverMoments
GapWords GapWordCoefficients GapTupleCoefficients TypeWordLabeling CoMoMDuality
CoMoMContraction CoMoMSectorMatrix CoMoMLocalSupport LeonStarUnisolvence
ConcreteStarForms ConcreteStarDualKernel CoMoMSectorIndices CoMoMRestrictionPolynomial
CoMoMDualMatrixKernel CoMoMSupportDescent CoMoMGlobalKernel CoMoMIndexAdapter
CoMoMSquareSystem CoMoMActualStep CoMoMActualLoop CoMoMRecursiveEvaluator
GeneralizedVandermonde CoMoMGenericMinors ExactPerturbation CoMoMParameterDegree
CoMoMCoefficientGrowth CoMoMRecursiveGeneric AuxiliaryLift BinaryTreeProductionSize
BoundedFibreDegree CartierDigitArithmetic CayleyCarry ClockBinomial CoMoMExactLoop
ExactBumpScore ExtensionFibre FacetDeficit HasseRows HassePositions HasseLabelCount
HasseGapBoard HasseInterpolation HasseIntervals HasseOrders HasseFiniteTarget HasseInput
HasseGreedy HasseCount HasseBatch HasseMagnitude HasseStages HasseSampling HasseCost
HasseSamples HasseStored HasseBitBudget HasseFractions HasseInterpolationSize
HasseReconstructionSize HasseSuffixCover IntervalDifference JumpMoments LastEventWindows
MixedRadixLift ModularJumpExchange ModularMarkerOrder ModularPrefix ModularRankPolynomial
NormalCapacity OnePointFibre PrimeFibreUnits PrimePowerWindow RadialBranchArithmetic
RankWindowArithmetic RowForcing SmallBoxFrobenius StablePrecision TwinWidthCounting
UnimodularVertex VertexCoverGap WilsonLift

HasseDeterminants HasseSystemSize HasseCramer HasseSolveBudget HasseRecovery
```

**Independent finite check.** For each label set of size zero through four, an independent Python enumeration looped over all subsets of the off-diagonal comparison pairs and retained the transitive ones. It found 1, 1, 3, 19 and 219 posets respectively. It checked the greedy cover against all vertex subsets and counted words by a direct recurrence that either ends a slot or removes one occurrence of an allowed type. After multiplying by the type factorials and summing over core orders, every answer agreed with direct permutation enumeration. In 22 cases the greedy cover left comparable outsiders. This tests the combinatorial reduction only.

## Manuscript

[LaTeX](preprints/hasse-vertex-cover-fpt/paper.tex) and [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf), four pages. Two independent Tectonic 0.17.0 builds with the cached bundle, `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797292800` gave byte-identical PDFs. All four pages were rendered and inspected.

| File | SHA-256 |
| --- | --- |
| paper.tex | `e24ad5c3212eba6dcb7bee1033bf621ebab9c47d9cc5d96ab1ddda16055308aa` |
| paper.pdf | `95bf7563cde18a973d8a673c43023fab44ab47508a83f11de613dcd88f2ed1f9` |
