# Verification of PR #187

**Machine theorem VERIFIED in Lean. Physical replay PARTIAL.**
The [tranche 96 builds](#all-input-machine-checks) verify the original
fixed-parameter counting target. Two fixed binary-stack TM2 machines
return the exact binary count within $C(k)(L+1)^4$ transitions.
Exponent four is sharp for both machines. The [empty-input proof](#tranche-96-empty-paired-execution)
joins the header, compiled grid, all 49 calls, reconstruction and
readout. The original paired controller first halts after
54,806,021,878,359,603,266,699,481,585,837,885 transitions with one
on the output stack and everything else empty. A continuous physical
run through halt remains open.

[Tranche 100](#tranche-100-on-nibbles) closed [probe 45](#probe-45),
adding **990,145,178,719,135** positions. Physical coverage now totals
**102,741,638,528,479,194** positions with **72,947 gaps**, including
113 later sample interiors and 17 final division gaps. The [combined audit](#tranche-97-verification-totals)
covers 488 freshly built modules with only the standard axioms.
The [degree-six computation](#the-last-degree-six-job)
proves one subtotal of 6,150,368,727 set bits. The [direct scalar count](#direct-signed-inspection-count)
matched all **37,278,589,560,845** positive tail bits numerically.
The [low 24 bits](#counting-the-low-24-bits) contribute
7,049,336,067,779 ones. The resulting numerical bounds fix 1,030 of
1,044 leading digits for both four-label predictions.
The full Lean reduction and [896-module audit](#matching-source-declarations-to-modules)
remain open. **New Lean UNVERIFIED.** For one edge on
three labels, the [first sufficient power of two](#three-label-threshold)
is $2^{2472}$ for both machines.

The coordinator reported **VERIFIED PARTIAL** on bakkie for
`verify-20261228a` at `9b4c7b7c517d` with `wrap49152` and `-M49152`,
return code 0, 207 axiom dependency lines, zero errors and zero
`sorryAx`. This receipt precedes tranches 89 through 100. The [exact one-edge clocks](#tranche-59-positive-bit-counts-and-literal-cutoffs)
still lack a full verification receipt. The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
and [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) were updated
and [rebuilt twice](#tranche-100-manuscript) on nibbles. Earlier status
statements concern their own revisions.

The checked results include the [exact count](#exact-count) from the original
encoded input, [algebraic bounds](#what-the-bounds-measure), the [controller](#the-controller-and-its-uniform-bound),
[interpolation](#pairs-the-lagrange-stage-and-the-evaluation-stage) and
[recursive bank construction given a continuation](#tranche-24-verification).
The later [paired entry program](#tranche-29-paired-entry-program) and
[frame trace](#tranche-30-binary-machine-bound) supply the continuation verified in tranche 96.
The [tranche 28 receipt](#scope-of-the-previous-receipt) covers a subset.
The earlier sections describe the costs and open obligations at those
revisions. The [tranche 35 clocks](#tranche-35-full-core-dispatch-and-clocks) remain Python predictions.

## Statement checked

This pass started at the PR head `b92c07c14eadf6fdfa02a8de2989ed8658594818`, the record commit of the preceding pass, with a clean worktree. Master was unchanged at `0129199622` and already merged, so no merge was needed. This pass started at the PR head `fd8b30c7d5a3508af218de5724d7f3b9f0c50a46`, with the untracked work in progress `HassePoints.lean` (bounds on the costs of the parts of the grid stage) in the worktree, which is kept. During the pass master moved to `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` (PR #193). The merge `bf0245811964aecbf1a543d490ff06d385ac7541` incorporated it. Only the catalogue overlapped; both entries are kept, in master's order. The merge changed no file in the two report trees, the audit, the checks or the manuscript, and not the toolchain, Lakefile or manifest. The preceding pass started at the PR head `0e6ede0e4045e190aedf50936b0fde1fbf396bc8`, with a clean worktree. The Lean sources of the two new modules were finished at `cf429055c28de40154b83889fcb1935c52865e5d`, and the fresh build below ran on them. During the pass master moved to `c6814852d249540ce0d5895e2ce5fa1bcc43a6ce` (PR #192). The merge `28d12b417b49871a1401e38705f1418f7960a470` incorporated it. Only the catalogue and the package root overlapped. Both sides' catalogue entries are kept, in master's order. The merge adds master's three lines to the package root, where this PR has no entry of its own. The merge changed no file in the two report trees, the audit, the checks or the manuscript, and not the toolchain, Lakefile or manifest. The preceding pass started at the PR head `7252025e32d794f70f5e40d6bf44607a3abb6aad`, the controller commit of the capped predecessor lane, with uncommitted WIP in `HasseCoverChecks` and `HasseController`. The WIP is kept after review: the `bodyOf` refactor of the controller body and the executable controller check. The review fixed two defects in the WIP check: the burst simulator's halt counter needed one extra budget unit to observe a halt landing exactly on a burst boundary, and the controller body is now run as one flow as well as in its two stages. Master is unchanged at `f981c9505d270ebe0f08ed74f3a2032320ecf2c6`; no merge was needed. Earlier passes started at `700afc82567901aef15b4dd48a17c49501648d9c`, whose merge base was master `b7622164213055638ac43ca57889c26d41ce7f3c`. During the pass master moved to `f981c9505d270ebe0f08ed74f3a2032320ecf2c6` (PR #186). The merge `f377e9d7249beeab2a950841f36abe2dd3be2e22` incorporated it. Only the catalogue overlapped, and both entries are kept in master's order. The merge changed no file in the two report trees, the audit, the checks or the manuscript, and not the toolchain, Lakefile or manifest. An earlier pass started at `1f63c7818e72dff6ca2260bbfd31e1246574507d`. Its merge `614eef1d0f5ea8b629771c185ebc6413f5053c36` incorporated that master (PR #190). Only the catalogue overlapped. The entries of PRs #183, #187, #189 and #190 are kept in PR order. The merge did not change the toolchain, Lakefile or manifest. Earlier passes started at `d2aea832a6f2564d07f35eb07247cf9164a65c42` and `decc3ea2be6eee87b91c5a1e04c7bd9fe6db944d`, with original PR head `294dd8653d2158f303042e759c5ec46dcddaf641`. Their merges `d6f697b30e6fc5aa3fbb5ac790afb91174328f94`, `ed8b4128bdf2154f1f74192367547533df2f2c98` and `707357b78f01ae21a357bc0a66fccc506a38f2c4` had incorporated master `1494dc769529f91c7a008440a52390bc0b898447` (PR #183), `8f73672eb43ffd53f57d53417920a7250333fcf0` and `a2c2aa55891db534cfbf7047acb494dabe74bf93` (PR #165). The PR uses two independent report directories. It has no entries of its own in the package root or manuscript map. All master imports and catalogue entries are preserved. The new proofs continue the report's standalone Lean module layout.

[VertexCoverFPTTarget](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean) specifies a finite strict partial order by an irreflexive transitive Boolean table. A permutation maps each label to its rank. The count is the cardinality of the permutations respecting every true comparison. A Hasse edge is a true comparison with no strictly intermediate label. The cover predicate asks for either endpoint of each such edge. The bound applies to **every** upper bound `k` on the minimum cover size, including the minimum itself. Neither `k` nor a witness is part of the input.

The original proposition `HasseVertexCoverFPT.HasseCoverCountingFPT` asks for a single Mathlib TM2 machine, a primitive-recursive multiplier and one absolute natural exponent. The input is unary size, a false delimiter and the row-major comparison matrix. [HasseFiniteTarget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiniteTarget.lean) proves that the length is $L=n+1+n^2$, so polynomial dependence on $L+1$ and on $n+1$ are equivalent up to the absolute exponent. Output uses `Nat.digits 2` in little-endian order. The initial and final stacks and state are those in Mathlib's `initList` and `haltList`.

The pinned `FinTM2.Γk₀Fin` field requires finiteness only for the input alphabet. The stronger `FiniteAlphabetFPT` explicitly asks for finite alphabets on **all** stacks. Its implication to the untouched original target is proved. Both propositions passed the [tranche 96 type checks](#all-input-machine-checks). This extra condition records the intended implementation discipline. In particular, the finite control and finite collection of push instructions already limit which symbols can be pushed.

## Exact count

The main declarations below are in `HasseCounting`.

1. [HasseInput](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInput.lean) constructs the order on input labels, proves that its covers are the specified Hasse edges and identifies rank permutations with inversion-free full lists. [HasseGreedy](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGreedy.lean) scans pairs, tests for intervening vertices and takes both endpoints of every uncovered edge. Each addition grows the intersection with any witness by at least one. Thus `chosen_cover` and `chosen_le` give a cover of size $h\le 2k$.
2. [HasseOrders](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrders.lean) partitions full extensions by their subsequence on this cover. Each fibre is equivalent to the fixed-core problem. The existing [fixed-core theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFixedCoreCount.lean) enforces comparisons between outsiders as well as comparisons touching the core. [HasseGapBoard](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapBoard.lean) proves that the allowed lists of distinct labels are exactly the filled slots in the gap construction.
3. [HasseIntervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIntervals.lean) uses an empty slot at zero, the $h$ fixed core positions and $h+1$ free gaps. The type of an outsider records its lower endpoint and the distance of its upper endpoint from the end. Retaining unused endpoint pairs makes the dimensions $M=2h+2$ and $R=h+(h+1)^2$. [HasseCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCount.lean) proves the bounds on both dimensions, at most $(2k)!$ orders and total population exactly $n$.
4. [HasseRows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRows.lean), [HassePositions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePositions.lean) and [HasseLabelCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLabelCount.lean) identify tuple positions with the actual occurrences of each type. Each row family has precisely the product of the type factorials in independent labelings. [HasseInterpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolation.lean) identifies the generating series with the moment product and applies [integer perturbation](research/reports/2026-11-29-hasse-vertex-cover-fpt/CoMoMRecursiveGeneric.lean) on all restricted alphabets. This includes singular input matrices.
5. `answer_exact` in [HasseCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCount.lean) states `answer I = (count I : ℚ)` for every input. [HasseBatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBatch.lean) computes the same coefficient by initializing each array entry on the smaller alphabet and advancing an entire array per level. [HasseSampling](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampling.lean) evaluates the Lagrange sum directly at zero. [HasseCost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean) identifies the resulting `algorithm I` value with the same count. No nonempty-input assumption is required.

## Executable evaluator

[HasseDecode](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) proves the following identity in `HasseCounting.Exec` with no hypotheses on the core, samples or matrix ranks.

```lean
theorem countBits_exact (I : Input) :
    countBits (encodeInput I) = encodeCount (count I)
```

`countBits : List Bool → List Bool` runs in Lean. The decoder reads the unary header, indexes the flattened table by `finProdFinEquiv` and checks irreflexivity and transitivity. The theorem covers every valid encoding, including the empty poset. The specification says nothing about malformed words.

* [HasseEnumeration](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEnumeration.lean) filters the input label list by the computed greedy selection, enumerates at most $(2k)!$ permutations and proves equality with the mathematical set of core orders. It enumerates offsets by a degree test on a box of at most $(M+1)^R$ vectors. [HasseNumbering](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseNumbering.lean) indexes the core and endpoint types by consecutive ranges and numbers each recursively restricted alphabet.
* [HasseTable](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTable.lean) materializes a finite graph of key-value pairs and reads it by a scan. [HasseQuotient](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseQuotient.lean) proves that permuting equations changes both determinant signs together. Hence the quotient can use the computable truncated equivalence of two finite enumerations. [HasseExecutableRows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExecutableRows.lean) computes the CE and PC columns and proves `stepSolve_eq` by Cramer's rule.
* [HasseExecutableLoop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExecutableLoop.lean) computes the right sides from the preceding table. It materializes them before the solve, then materializes the new table. `run_card` gives the exact cell count and `run_eq` identifies the array at every level. [HasseExecutablePoint](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExecutablePoint.lean) recurses on the alphabet size using ordinary signed target functions. Its `point_eq` uses the required minor hypotheses.
* [HasseMinorOrder](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorOrder.lean) proves the absolute determinant independent of the row and column enumerations. [HasseMinorChecks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorChecks.lean) tests raw and augmented determinants on subsets. [HasseExecutableGrid](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExecutableGrid.lean) certifies the grid filter on every restricted alphabet and evaluates the Lagrange sum at zero. [HasseExecutableCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExecutableCount.lean) computes type multiplicities, multiplies by the factorials and sums over compatible orders. The proof of `total_eq` identifies the resulting rational with the natural count, justifying extraction of its numerator.

The abstract equivalences and noncomputable linear solves appear in correctness proofs. Execution uses Lean's finite collections, rational arithmetic and determinant evaluation. The algebraic stage bound below does not measure the run time of these library operations.

## What the bounds measure

* [HasseStages](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStages.lean) proves that one point requires at most $(M2^{R+M}+2)^R(n+1)$ charged stages. The count includes the scalar and all child cells at initialization, with even unused cells charged. A negative active target or empty alphabet costs one stage. Subsequent active levels reuse the preceding array. [HasseSampling](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampling.lean) charges the full grid for tests and allows one grid traversal per retained interpolation term. [HasseCost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean) proves `counting_stages`, including `Nat.Primrec rate` and at most `rate k * (L+1)^2` stages summed over core orders. An array solve or a test of the entire minor product is one algebraic stage. The stage counter excludes bit arithmetic, input preparation, enumeration overhead and the final factorial computations.
* [HasseMagnitude](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMagnitude.lean) proves natural integrality and a size bound by convolution induction on the sum of replication and degree. [HasseSamples](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSamples.lean) bounds the sampled integer matrices. [HasseStored](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStored.lean) establishes the invariant initially, in the scalar and cell calls and at every stored level up to $n$. It includes overshooting offsets. [HasseBitBudget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBitBudget.lean) separates the parameter multiplier from the quadratic bit bound for normalized values.
* [HasseFractions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFractions.lean) bounds a representation by two integers of absolute value at most $2^b$, with nonzero denominator. The bounds include unreduced products and cross-multiplied sums. [HasseInterpolationSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolationSize.lean) covers the Lagrange sum and arbitrary subsums. [HasseReconstructionSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReconstructionSize.lean) covers multiplication by the factorials and every partial sum over core orders, with a primitive-recursive factor times $(n+1)^3$ in the exponent. These are bit lengths up to sign and an additive constant.
* [HasseDeterminants](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDeterminants.lean) and [HasseSystemSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemSize.lean) bound determinant expansion and CE/PC row evaluations. [HasseCramer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCramer.lean) proves `Ready.cramer` for an actual successor cell. Its input to Cramer's rule is the right side from the preceding array. The denominator is nonzero and the quotient equals the new cell. The right-side **value** is bounded by applying the system operator to the normalized solution. An implementation must still compute that right side from the preceding array. [HasseSolveBudget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSolveBudget.lean) bounds both determinant representations by a primitive-recursive parameter factor times $(n+1)^2$ bits up to sign and an additive constant.
* [HasseRecovery](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecovery.lean) proves `restore` for any integer pair representing a natural number. It proves exact divisibility at the Cramer step, including for unreduced cross-products. The combined theorem `algebraic_output` gives the count, the stage bound, a bounded fraction whose exact integer division recovers the count, and at most $n^2+1$ output bits. This is a mathematical readout property. Using the unsigned division trace below still requires a proof that the correct operands, widths and signs are supplied.

## Machine transitions

[HasseStackCode](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackCode.lean) defines a finite tree of Boolean stack instructions for each control label. `compile_exact` and `Trace.steps` translate a trace of $t$ labels into exactly $t$ TM2 transitions, including any transition to halt. [HassePorts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePorts.lean) splits the header in $n+1$ transitions. [HasseWords](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWords.lean) relates the numerical value of a word to canonical digits with zero padding. [HasseOutputTrace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOutputTrace.lean) removes the padding, copies the digits and halts in the specified state.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| [Addition](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAddTrace.lean) | $w+1$ | Consume two $w$-bit words, write the reversed sum with carry. |
| [Multiplication](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTimesTrace.lean) | $m(2w+3)+1$ | Consume $m$ bits most significant first, preserve the $w$-bit operand, start with a zero accumulator. The product must fit in $w$ bits. |
| [Division](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivideTrace.lean) | $m(4w+5)+1$ | Consume an $m$-bit dividend. Preserve the divisor $D$ with $0 < 2D \le 2^w$. Return the quotient and remainder from zero initial remainder. |
| [Bit access](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSeek.lean) | $2a+2$ | Use and restore a unary address $a$ in range. Return the old bit, optionally overwrite it and clear scratch. |
| [Comparison query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMatrixAccess.lean) | $\le 5n^2+3n+4$ | Consume unary $i,j<n$, [form](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowAddress.lean) $a=j+ni$, read, clear the address and branch on the result. Preserve the table, width and unrelated stacks. |

The arithmetic and bit access lemmas apply to code satisfying their local label equations. The comparison query and division instantiate finite controllers. These costs start with prepared operands and scratch.

[HasseReadoutTrace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReadoutTrace.lean) proves that for **any** signed numerator and nonzero denominator of absolute value at most $2^b$ representing a natural number, division of their magnitudes in width $b+2$ yields that number and zero remainder. `final_division` applies this to the representation from `algebraic_output`. [HasseReadoutTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReadoutTime.lean) proves that this phase takes at most $\mathrm{divisionFactor}(k)(L+1)^6$ transitions with primitive-recursive multiplier. This starts with the two magnitudes already on the stacks. The fraction bound supplies an existential representation. Constructing those operands from the input is separate.

[HasseUniform](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUniform.lean) supplies the finite Boolean TM2 wrapper. Its time proof increases a body multiplier $f$ to $k\mapsto f(k)+2$ and its exponent $d$ to $d+1$.

## Routine library

The modules below were added in the preceding pass. They are building blocks for the single controller. No theorem below discharges `Stack.Computes`.

[HasseMount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMount.lean) gives a routine its own labels, exits and stacks. `Trace.mount` places a routine trace in a larger program through an injective renaming of stacks and labels. The transition count is unchanged and stacks outside the image are untouched. [HasseWordRoutines](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWordRoutines.lean) proves exact traces for bitwise transducers on one or two input words, moving, draining, forking and reading the last bit.

[HasseTwos](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTwos.lean) encodes an integer `a` as the $w$-bit word `enc w a` of `a % 2^w`, least significant bit first. `add_enc`, `sub_enc`, `neg_enc` and `product_enc` hold for **all** integers modulo $2^w$. `sval_enc` and `sign_enc` decode the value and read the sign from the top bit in the signed range. [HasseALU](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseALU.lean) mounts these on the seven-stack register file of the multiplication and division passes. [HasseSignedDivide](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSignedDivide.lean) reads both signs, replaces the operands by their magnitudes, runs the unsigned division and negates the quotient when the signs differ. [HasseRecords](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecords.lean) keeps a table of fixed-width records on one stack. [HasseLoops](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLoops.lean) runs a mounted body once per cell of a unary limit and counts the passes on a unary index.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Addition, subtraction | $2w+2$ | Consume two $w$-bit words. Leave the word of the exact sum or difference modulo $2^w$. |
| Negation | $2w+2$ | Consume one $w$-bit word. Leave the word of its negation modulo $2^w$. |
| Sign test | $2w+2$ | Restore the word and exit on its top bit, the sign for values in $[-2^{w-1},2^{w-1})$. |
| Multiplication | $(w+1)(2w+5)$ | Consume both words. Leave the word of the product modulo $2^w$. |
| Exact signed division | $\le 15(w+1)+w(4w+5)+1$ | For $x=qy$ with $y\ne0$ and both in $[-2^{w-1},2^{w-1})$, consume both words and leave the word of $q$. The exact count depends on the two signs. |
| Record read | $3(i+1)(W+1)+W+2$ | Consume unary $i$ below the table length. Push record $i$ of width $W$. Restore the table, the unary width and the scratch stacks. |
| Record write | $3(i+1)(W+1)+1$ | Consume unary $i$ and a $W$-bit word. Overwrite record $i$ and restore the width and the scratch stacks. |
| Counted loop | $\sum_{i<n}(c_i+2)+1$ | Generate the unary indices $0,\dots,n-1$ and run a body of cost $c_i$ on pass $i$. The body must preserve both counters. |

Each arithmetic routine returns the scratch stacks it uses to empty. Addition, subtraction, negation and the sign test preserve the other registers. The costs start with the operand words in place. Choosing the width and moving operands between table records and registers are not yet charged.

## Structured flows and enumeration

The modules below were added in the preceding passes. They are building blocks for the single controller. No theorem below discharges `Stack.Computes`.

[HasseFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlow.lean) defines flows built from single code blocks, sequencing, tests, loops with a code-level test and calls of mounted routines. Each flow compiles to labeled stack code on labels of its own finite type. A derivation `Runs p s t m` records a run from store `s` to store `t` in exactly `m` transitions. `Runs.trace` turns it into a trace of any program in which the flow's code is placed, with the same count. `Flow.framed_trace` places a flow over the port stacks as the body of the framed program used by `Stack.Computes`, so a controller written as a flow yields exactly the trace that obligation asks for. `Runs.frame` is a frame rule: a flow whose code never names stack `A` runs in the same way whatever `A` holds, and leaves `A` unchanged. A call accepts any routine placed on renamed stacks (`Routine.onto_trace`). A program whose final labels halt serves as a routine with those labels as exits (`routineOf_trace`).

[HasseUnaryFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnaryFlow.lean) keeps a list of natural numbers on one stack, each number as a run of true bits closed by a false bit. [HasseOdometer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOdometer.lean) keeps a tuple in $[0,b)^m$ on one stack, least significant digit first. One decrement step takes the tuple of rank $r>0$ to the tuple of rank $r-1$, and the tuple of rank zero to the last tuple while raising a flag. `visits` and `visits_injective` prove that round $j$ of a sweep meets the tuple of rank $b^m-1-j$ and that every tuple is met exactly once. [HasseOffsetSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetSweep.lean) runs the body only on tuples whose digit sum is at most $M$. `sum_rounds` proves that summing over those rounds is summing over the offset vectors of degree at most $M$ in $r$ coordinates.

[HasseOrderFilter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderFilter.lean) counts, in unary, the pairs of positions $p<q$ of a tuple with equal entries and those with `rel w[q] w[p]`. The relation comes from an oracle flow given only by its specification: it pushes `rel x y` when two stacks hold $x$ and $y$ below a bound, in every store satisfying a property that the check's own writes preserve. `violations_nil` proves that nothing is counted exactly when the entries are distinct and no later entry is related to an earlier one. [HasseCoreOrders](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreOrders.lean) reads a tuple of $h$ indices below $h$ as entries of a duplicate-free list `cs` of length $h$. `sum_orders` proves that the rounds without violations of `lessAt cs` name exactly the orderings of `cs` with no later entry below an earlier one, each once. With `cs` the computed core, `total_rounds` states the evaluator's `total I` as a sum over these rounds.

[HasseCoreOracle](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreOracle.lean) supplies that oracle from the input. The label numbers of the core lie on one stack as a unary list. Two indexed reads copy the numbers of the entries named by $x$ and $y$ onto the row and column stacks of the [comparison query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMatrixAccess.lean). The query runs as a routine on five stacks of the caller and exits with the table entry. `coreOracle_spec` proves that this flow answers `lessAt cs` for all entries below the length of `cs`. `coreSweep_runs` runs the order sweep on the input's core with this oracle. An empty core needs no comparisons.

[HasseTypeNumbers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTypeNumbers.lean) computes every type number from three scans of a core order. Each scan records one more than the last position where a test holds. The position of a core vertex and the lower endpoint of an outsider scan the order forward. The back endpoint scans it backward. `typeNum_scans` proves that the three scans give the type number that `Exec.kind` assigns. `census_tally` proves that counting these numbers over all vertices gives the evaluator's tally. [HasseCensusFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusFlow.lean) runs the scans as passes over a word of indices into the unary list of core label numbers. A pass reads the label number of each entry and asks an oracle flow about it and the current label. The position pass compares the two numbers for equality with `eqOracle`. The endpoint passes ask the comparison table, in either orientation, with `askOracle`. Both oracles are stated in HasseCoreOracle. The type number is assembled in unary, and `bumpFlow` of HasseUnaryFlow increments its census entry in place. `censusFlow_runs` proves that the census flow leaves the census of the order that the word names and restores every other stack. `digitType_eq` identifies each step's number with the type number of the order.

[HasseCoverFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoverFlow.lean) runs the greedy cover on stacks. It keeps one unary count per label. Two countdown loops visit the pairs of labels in decreasing lexicographic order, which is the order in which the evaluator folds over the Hasse edges. A pair is an edge when the table relates its labels and a third countdown finds no label between them. The pair test and the countdown ask the table through `askOracle`. The pair is taken when neither count is positive. The core list is then read off the counts in increasing label order. `taken_counts` proves that the labels with a positive count are the evaluator's selection. `coverFlow_runs` proves that the flow leaves `ulist (ids (Exec.core I))` on the core stack and restores every other stack.

[HasseOrderSetup](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderSetup.lean) measures the length $h$ of the core list in unary with a counting transfer and restores the list. It keeps $h$ in unary, which the census flow takes as its size. It then lays down the digit bound $h-1$ and the tuple of $h$ digits $h-1$. `start_tuple` proves that this tuple is the first one the order sweep visits. `coverSetup_runs` runs the greedy cover and this setup from the encoded input, so `coreSweep_runs` can follow it directly.

[HasseOrderLoop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderLoop.lean) gives the greedy cover, the setup, the order sweep with its table oracle and the census flow one register file. The core list, the number of labels, the table, the current tuple, the digit bound, the length of the core and the census are shared stacks. Every component keeps its other stacks apart. Each round runs the census flow on the current order, then a consumer flow `k`, and drops the census. `loop_runs` proves that the sweep folds the consumer over the core orders. In a round on a core order, `k` finds that order's census and turns its own stack into `f j` of itself, where `j` is the round. Other rounds leave the stack unchanged. `orders_runs` first runs the cover and the setup from the encoded input. At the end it clears the shared stacks, so that only the consumer's stack changes. Suppose that a consumer adds `Exec.fixed` of each core order to an encoded value started at zero. Then `acc_total` and `orders_total` prove that the stage leaves the encoded `Exec.total`.

[HasseWordFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWordFlow.lean) calls the arithmetic unit of the routine library as a routine on seven stacks of the caller, named by a `Wiring`. `addFlow_runs`, `subFlow_runs`, `negFlow_runs`, `mulFlow_runs` and `signFlow_runs` carry over the routines' exact transition counts. Word moves and copies keep the bit order. A unary width lays down the zero word and the word of one. `incrFlow_runs` adds one to a word, and `natWordFlow_runs` lays down the word of a unary number. `mulByFlow_runs` multiplies a word by a second word and restores the second. `factFlow_runs` multiplies a word by $n!$ for a unary $n$. `factorialsFlow_runs` multiplies a word by the product of the factorials of a unary list and restores the list. Each result holds at every width, modulo $2^w$. [HasseOrderTerm](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderTerm.lean) proves `factProd_census` and `factProd_round`: the product of the factorials of a round's census is the factorial factor of `Exec.fixed` for that order. `factorials_round` runs the factorial flow on the census stack within $(n+T+1)(16W+23+m_W)$ transitions at width $W$, where $T$ is the number of types.

[HasseTableFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTableFlow.lean) calls exact signed division on the same `Wiring` (`divFlow_runs`). It also places the record routine on seven stacks of the caller, named by a `Table`. `readFlow_runs` pushes the indexed record onto the input-output stack, and `writeFlow_runs` overwrites the indexed record from it. Wired to an operand or the output of the arithmetic unit, these flows move operands between a record table and the unit. Each flow keeps the exact count of its routine in the routine library.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Comparison | $3\min(x,y)+3$ | Compare unary $x$ and $y$, restore both and push a chosen function of `compare x y`. |
| Indexed read | $\le 2(i(2S+4)+i+2)+2S+3$ | Copy entry $i$ of a unary list with sum $S$ as a unary number. Restore the list and the unary index. |
| Repetition | $\sum_{j<i}(c_j+1)+i+2$ | Run a body of cost $c_j$ once per cell of a unary counter $i$ and restore the counter. The body must not name either counter stack. |
| Decrement | $\le m(2b+6)+4$ | Replace a tuple of $m$ digits by its cyclic predecessor and raise the flag on wrapping. |
| Sweep | $\le b^m(c+m(2b+6)+5)+1$ | Run a body of cost at most $c$ once per tuple. The body may read the tuple and must restore it. |
| Degree filter | $\le 6S+2m+7+c$ | Run the body only if the digit sum $S$ is at most the unary bound. |
| Pair check | $\le m(5d+12+m(10d+c_Q+19))+2m(d+2)+2$ | Count the violations of a tuple of $m$ entries below $d$, with an oracle of cost at most $c_Q$. Restore the tuple. |
| Table oracle | $\le 2(2(h(2S+4)+h+2)+2S+3)+5n^2+3n+5$ | Push `lessAt cs x y` for $x,y<h$, where `cs` has $h$ entries with label numbers summing to $S$. Restore all other stacks. |
| Pass | $\le \ell(2(h(2S+4)+h+2)+2S+8h+d+c_Q+15)+1$ | Read a word of $\ell$ indices below $h$ into a unary list of label numbers below $d$ with sum $S$. Ask an oracle of cost at most $c_Q$ about the label number of each entry. Add to a unary counter one more than the last position with a positive answer, and move the word reversed onto a second stack. |
| Type number | $e+b+2h+l(2h+4)+2l+8$ | Assemble the type number from unary scans $e$, $b$ and $l$ and the order length $h$, and clear the scans. |
| Census entry | $2(t(2S+4)+t+2)+t+2$ | Add one to entry $t$ of a unary list with sum $S$ and clear the unary $t$. |
| Census | $\le$ `censusCost` | Lay down $h+(h+1)^2$ zero counts, then run three passes, the type number and the census entry once for each of the $n$ labels. |
| Between | $\le 10n^3+14n^2+24n+3$ | Count the labels strictly between two labels, with at most two table queries per label. |
| Greedy cover | $\le$ `coverCost` | Lay down $n$ zero counts, test all $n^2$ ordered pairs and take both labels of each edge with no taken label, then read off the core list and drop the counts. |
| Order setup | $\le 2h^2+16h+4S+7$ | Count the $h$ entries of a list with sum $S$ in unary, restore the list, and lay down the digit bound and the first tuple of the order sweep. |
| Order round | $\le$ `bodyCost` | Take the census of a core order, run a consumer of cost at most $c_k$ on it, and drop the census. |
| Order stage | $\le$ `ordersCost` | Run the greedy cover, the setup, the order sweep with that round as its body, and the cleanup, from the encoded input. |
| Word increment | $9w+9$ | Add one to a $w$-bit word. The word of one and empty unit stacks are prepared. |
| Unary to word | $n(9W+11)+7W+9$ | Lay down the word of a unary $n$ at a width $W$ given in unary. Restore $n$. |
| Word product | $7w+7+m_w$ | Multiply a $w$-bit word by a second word and restore the second. |
| Factorial | $n(16w+17+m_w)+n+2$ | Multiply a $w$-bit word by $n!$ for a unary $n$, counting up on a second word from zero. Restore $n$. |
| Factorial product | $\le(S+\ell+1)(16W+23+m_W)$ | Multiply a word of width $W$ by the product of the factorials of a unary list of $\ell$ entries with sum $S$. Restore the list. |

The offset and order sweeps combine these costs; `offsetSweep_runs` and `orderSweep_runs` state the totals. The census bound `censusCost` and its per-label part `labelCost` are explicit polynomials in $h$, $S$, $n$ and the number of types, defined in the module. The cover bound `coverCost` is a polynomial of degree five in $n$ with leading coefficient 42. `sweepCost` and `ordersCost` give the totals of the order loop and of the whole order stage. Here $m_w=(w+1)(2w+5)$ is the multiplication cost. Each flow returns its scratch stacks to empty. The costs assume prepared operands and scratch.

## Minor tests and the grid filter

The modules below are new in this pass. They are building blocks for the single controller. No theorem below discharges `Stack.Computes`.

[HasseDeterminant](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDeterminant.lean) evaluates determinants on stacks by the Leibniz expansion. An $m\times m$ integer matrix lies column by column as a record table of $(W+1)$-bit words. The order sweep runs over the tuples of $m$ indices below $m$ with an oracle that never reports a relation, so it keeps the tuples with distinct entries, which are the permutations. For each permutation a loop multiplies the entries it names, reading them from the table. The pair check counts the inversions of the tuple with the unary comparison, and the product is negated once for each. `det_rounds` identifies the sum over the rounds with `Matrix.det`. `detFlow_runs` proves that the flow leaves the word `enc (W+1)` of the determinant at every width and restores every other stack.

[HasseMinorBuild](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorBuild.lean) tests one minor of an $M\times c$ integer table. Given lists of selected columns and rows, a double loop copies the selected entries onto the table of the determinant flow, which then holds the submatrix in its own layout (`raw_table`). For an augmented minor a column of ones is laid down first and an extra row is put on top of the row list (`aug_table`). The determinant flow runs, a loop counts the one bits of its word, and a failure is counted when there is none. `rawTest_runs` and `augTests_runs` prove that the failures added are `rawBad` and the sum of `augBad` over the free rows. [HasseMinorSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorSweep.lean) runs a binary odometer over the words of $c+M$ digits. In each round the first $c$ digits select columns and the last $M$ digits select rows. When as many columns as rows are selected, the raw test and the augmented tests for the free rows run. `minors_runs` proves that the sweep adds `minorsBad W P c M` failures and restores every other stack.

[HasseMinorRounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorRounds.lean) connects the failure count to the executable test. `bad_eq_zero_iff` proves that for $-2^W\le x<2^W$ the word `enc (W+1) x` has a one bit exactly when $x\ne0$. `det_range` puts every determinant of size at most $c+1$ in that range when the entries are at most $E\ge1$ in absolute value and $(c+1)!\,E^{c+1}<2^W$. Let a rational matrix take its entries from the table through numberings of its rows and columns. Under this width hypothesis `test_iff_minorsBad` proves that the count is zero exactly when `Exec.test` accepts the matrix. Each selection word names a pair of sets, and each pair of sets is named by a word. `pass_iff_minorsBad` proves the same for `Exec.pass (r+1)`, which tests every restricted alphabet. One sweep over the $r$ inactive columns of the largest alphabet decides it, because a zero digit inserted after the column digits keeps every selection (`minorsBad_widen`).

[HasseGridFilter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean) runs the filter over the grid points $1,\dots,G$. A counted move takes one record off a table (`popWord_runs`). `addTable_runs` adds one table to another record by record and restores the addend. The table of the sweep starts as the table of $D$. Each round adds the table of $B$, so round $j$ holds the matrix at the grid point $j+1$. The round runs the minor sweep and pushes a bit that is set when the failure count is empty. `filter_runs` proves that the flow pushes these bits, the last point on top, and restores every other stack. Suppose that integer tables with entry bounds $E_D$ and $E_B$ give $D$ and $B$ on $c+1$ columns, that $G$ is `gridSize (c+1) M n`, and that $(c+1)!\,(E_D+GE_B)^{c+1}<2^W$. Then `maskBits_eq` proves that the bits are the membership bits of `Exec.grid D B n`.

[HasseGridTables](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridTables.lean) names the tables for a core order of length $h$. `acceptZ h` gives the zero-one matrix in the slot $q$ and the type number $p$: a core type $p<h$ has entry one exactly in slot $2(p+1)$. The outsider type with end points $a$ and $b$ is numbered $h+b+(h+1)a$. It has entry one exactly in the odd slots $q$ with $a\le q/2$ and $b\le h-q/2$. `powerZ` gives $(q+1)^{p+1}$. `matrix_accept` and `integer_power` prove that these are the entries of `matrix (accept c)` and of the power matrix of `Exec.fixed` under the slot and type numbering. Both tables depend on $h$ alone. Write $R$ for the number of types, $M=2h+2$ and $G$ for `gridSize R M n`. Suppose $R!\,(1+G\,M^{R-1})^R<2^W$. Then `fixed_grid` proves that the filter's bits on these tables, with $R-1$ inactive columns, are the membership bits of the grid that `Exec.fixed c` interpolates on.

[HasseGridLayout](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridLayout.lean) lays these tables down on stacks. A builder runs an entry flow once for every type and slot, from the last record to the first, so that the records arrive in the order of `Minor.pTable` (`build_runs`). The power entry converts the slot $q$ from unary to a word and multiplies $p+1$ times (`powEntry_runs`). The zero-one entry compares the type with $h$. For a core type it checks the slot against $2(p+1)$. For an outsider it divides in unary to recover the end points, halves the slot and counts the failed conditions, then pushes the word of one or zero (`acceptEntry_runs`). A counting flow lays down $2h+2$ and $h(h+3)$ in unary, the numbers of rows and inactive columns of the sweep (`types_pred`). `tables_runs` proves that from $h$ and a width on their stacks the flow leaves both tables at that width and restores every other stack. Then `grid_start` gives the start of the grid filter. `gridMask_runs` runs the filter after the tables, and `gridMask_fixed` identifies its bits for a core order $c$ of length $h$ with the grid of `Exec.fixed c`, under the width condition of `fixed_grid`.

[HasseGridSize](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) removes the width and size inputs. Unary products and powers of two (`mulU_runs`, `pow2U_runs`) lay down `points h n`, which is `gridSize R M n`, and `width h n`, which is $R(MR+G+R)$, from $h$ and the number $n$ of labels (`sizes_runs`). `width_ok` proves the width condition of `fixed_grid` at this width, from $R!\le R^R<2^{R^2}$ and $1+G\,M^{R-1}\le2^{G+MR}$. `gridOf_fixed` composes the size flows, the tables and the filter. From $h$ and $n$ in unary, with every other stack empty, the flow leaves on `Mask` the membership bits of the grid that `Exec.fixed c` interpolates on, for every core order $c$ of length $h$ over $n$ labels. It also leaves the sizes and the tables on their stacks. The bits depend on $h$ and $n$ alone, so one run serves every core order of that length.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Determinant | $\le$ `detCost m W` | Leave the word of the determinant of an $m\times m$ table of $(W+1)$-bit records, modulo $2^{W+1}$. Restore the table. |
| Raw minor | $\le$ `rawCost n M c W` | Count a failure when the minor on $n$ selected rows and columns of an $M\times c$ table is zero modulo $2^{W+1}$. |
| Augmented minors | $\le$ `augsCost f n M c W` | Do the same for the augmented minor of each of $f$ free rows. Restore the free rows. |
| Minor sweep | $\le$ `minorsCost M c W` | Run the raw and augmented tests for all $2^{c+M}$ selections of columns and rows. Restore the table. |
| Record move | $4w+3$ | Move the top $w$-bit record of one stack onto another in the same order. |
| Table addition | $N(25w+23)+2$ | Add a table of $N$ records of width $w$ to another record by record, and restore the addend. |
| Grid filter | $\le$ `filterCost M c W G` | Lay down the table of $D$. For each of $G$ grid points add the table of $B$, run the minor sweep and push the pass bit. Drop the table. |
| Grid tables | $\le$ `tablesCost W h` | Lay down $2h+2$, $h(h+3)$ and the zero-one and power tables of the core length $h$ at width $W+1$. |
| Grid sizes | $\le$ `sizesCost h n` | Lay down the number of grid points and the width from $h$ and $n$. |
| Grid stage | $\le$ `gridOfCost h n` | Run the size flows, the tables and the grid filter from $h$ and $n$. |

The bounds `detCost`, `rawCost`, `augsCost`, `minorsCost`, `filterCost`, `tablesCost`, `sizesCost` and `gridOfCost` are explicit closed forms defined in the modules. The determinant enumerates $m^m$ tuples and the sweep $2^{c+M}$ words. The grid size is about $2^{R+M}RM^2+n$ and the width grows linearly in it, so the grid stage is polynomial in $n$ for fixed $h$. These bounds are not yet folded into one uniform bound.

## The controller and its uniform bound

The module below was added in the preceding pass. It does not discharge `Stack.Computes` unconditionally: it reduces the headline to one consumer of the order stage.

[HasseController](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseController.lean) identifies the term of a core order with a natural number. `fixedNat c` is the number of boards of the order, each label used once, and `fixedNat_eq` proves `(fixedNat c : ℚ) = Exec.fixed c`. `terms_eq` writes the count as the sum of the natural terms over the rounds that name core orders. The order stage with a consumer that adds a natural term `g j` to an accumulator word in every such round leaves the encoded sum (`orders_terms`); with the evaluator's terms it leaves the encoded count (`orders_count`), at any width, started from the word of zero. The accumulator word holds the sum modulo its width; the consumer's width must exceed the count.

A `Consumer` supplies the preparation, the round body, the cleanup, the width from the number of labels, and run statements with costs: the preparation reaches a ready encoded store with the word of zero on the accumulator; each round on a core order adds that order's `fixedNat` to the accumulator word; the cleanup returns to the encoded input with the total on the accumulator; and the width holds the total. The controller `body` is the preparation, the order stage, the cleanup, the two scans of the encoded table and width, and the reversal of the accumulator word onto the value port. `body_runs` proves its trace from the encoded input to the halted layout — every port empty but the value port, which holds the reversed word of the count — with the cost `cost`, the sum of its parts. `body_headed` gives the body an entry label of its own.

`computes_of_consumer` turns a consumer into `Stack.Computes` for the body: given the bound `cost + width ≤ f k (L+1)^d` for every cover bound `k`, the framed program computes the count within the bound. The order stage itself costs at most `((2k)^(2k)+1) (2^31 ((2k+1)^6 (n+1)^5 + cp))` transitions for a round body of cost `cp` (`ordersCost_le`, from explicit polynomial bounds on the cover, the census, the sweep and the cleanup). Hence `cost_bound`: a consumer whose rounds cost at most `rc k (L+1)^e` and whose preparation, cleanup and width cost at most `pf k (L+1)^pd` gives the controller bound `factor rc pf k (L+1)^(exponent e pd)`, with `factor` primitive-recursive when `rc` and `pf` are (`factor_primitive`) and `exponent e pd = max (max 5 e) (pd+2)` absolute. `headline_of_consumer` discharges `HasseCoverCountingFPT` from such a consumer.

The consumer of a term stage is constructed in the [next section](#stages-and-the-consumer-of-a-term-stage). What remains is the order's interpolation value on stacks.

## Stages and the consumer of a term stage

The modules below were added in the preceding pass. With the controller they construct the consumer. What remains is one stage: the interpolation value of a core order on stacks.

[HasseStage](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStage.lean) defines a **stage**. A stage computes a natural value `val I j` of the core order of round `j` as a word on its own stack `Out`. Its words have `width I.n` bits, and its width flow lays that number down in unary on `Wd` from the number of labels. In a round it starts from the store `staged`: the loop stacks hold their round contents, the census of the order lies on the census stack, the bit length lies on `Wd`, and `Out` and the stage's scratch stacks are empty. It leaves the word `enc (width I.n) (val I j)` on `Out` and changes no other stack. A stage also states that a word has at least one bit, that the count fits in a word, and bounds on its transitions. Its flows and bounds are kept apart from its run statements, in `StageData`. A **term stage** computes `fixedNat` of the order. An **interpolation stage** computes its **interpolation value** `interpNat`, the number of its tuples of type words. `interpNat_eq` identifies it with the value that `Exec.recover` interpolates, and `fixedNat_interpNat` proves `fixedNat c = interpNat c * ∏ t, (census (kind c) t)!`, since every board is a tuple of type words with its rows labeled.

`termOf` turns an interpolation stage into a term stage by appending the factorial flow on the census stack. `termFlow_runs` runs the interpolation stage and then multiplies its word by the factorial factor of the census, within `termCost`: the stage's own bound plus $(n+T+1)(16w+23+m_w)$ transitions at the bit length $w$.

[HasseConsumer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConsumer.lean) constructs the consumer of a term stage. `consumerOf` is the preparation `preOf`, the round body `roundOf`, the cleanup `postOf` and the bounds below. `roundStore_base` identifies the store of a round with the stage's store `staged` on the accumulator's store. `roundOf_runs` runs the stage and adds its word to the accumulator word with `addToFlow`. `headline_of_stage` turns a term stage into the headline. Rounds costing at most `tc k (L+1)^te`, a width at most `wf (n+1)^ww` and a width flow costing at most `wc (n+1)^wd` give the controller the bound `factor rc pf k (L+1)^(exponent e pd)` with `rc k = tc k + 8(wf+1) + 8`, `pf = wc + 5(wf+1) + 3`, `e = max te (ww+1)` and `pd = max wd ww`. `headline_of_interp` does the same for an interpolation stage, with `rc k = tc k + C (2k+1)^2` for `C = 4(2(wf+1)^2 + 23(wf+1) + 28)` and `e = max te (2ww+1)`: `factor_bound` and `termCost_le` bound the factorial factor, using `mulCost_eq`, $m_w = 2w^2+7w+5$. The count is below $2^(n^2+1)$ (`count_lt_two_pow`), which discharges the width condition of the consumer.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Addition into a word | $8w+8$ | Consume two $w$-bit words. Leave the word of the exact sum modulo $2^w$ on the second one. |
| Preparation | `widthCost n + 3w + 2` | Lay the bit length down in unary from the number of labels, then the accumulator's word of zero at that length. |
| Round | `cost I + 8w + 8` | Run the stage on the store of the round and add its word to the accumulator word. |
| Cleanup | $w+1$ | Drop the bit length. |

The flows restore every other stack. The bounds are in terms of the stage's own.

## Points stages and the grid stage in a round

The module below is new in this pass. It bounds the grid stage within the uniform bound and reduces the interpolation stage to a **points stage**.

[HassePoints](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePoints.lean) mounts the layout registers on a stage's stacks (`Mount`): the core length and the number of labels are the order stage's own stacks `size` and `width`, and every other layout register is a scratch stack of the stage, apart from the loop stacks, the bit length and the output. `gridOn` is the store that the grid stage leaves: the number of grid points and the width on their stacks, the counts, both tables and the membership bits of the grid of a core order (`gridOf_gridOn`). `gridded` is the store of a round after the grid stage. `grid_round` proves that in a round the grid stage runs from `staged` to `gridded` at the cost `gridOfCost h n`. The grid stage takes its core length and number of labels from the order stage's stacks, since `Layout.Input` constrains only the layout stacks.

A **points stage** (`PointStage`) computes the interpolation value of the round's core order from the grid. Its flow starts from `gridded`, with the bit length on `Wd` and the output and scratch stacks empty, and leaves the word `enc (width I.n) (interpNat c)` of the interpolation value on `Out`, changing no other stack, within `cost I`. `interpOf` turns a points stage into an interpolation stage whose flow is the grid stage followed by the points stage's flow, with the same scratch stacks and the cost `gridOfCost (Exec.core I).length I.n + p.cost I` (`interpOf_runs`).

The bit length of the interpolation stage is `interpWidth n = n²+2`. The count is below `2^(n²+1)`, so it fits (`interpWidth_pos`, `interpWidth_count`). Its flow `interpWidthFlow` lays `n²+2` cells down from the number of labels with a unary product and two more cells, in `interpWidthCost n = (2n+2) + mulUCost n n + (n+3)` transitions, at most `2^4 (n+1)^2` (`interpWidth_le`, `interpWidthCost_le`).

The costs of the parts of the grid stage are folded into powers of two. The number of grid points and one is at most `2^(pointsExp h) (n+1)`, and the width and two at most `2^(widthExp h)` times the number of grid points and one (`points_two_pow`, `width_two_pow`). So the size flows, the tables and the grid filter each cost at most `2^e (n+1)^k` with `e` a polynomial in the core length (`bound_sizesCost'`, `bound_tablesCost'`, `bound_filterCost'`). The largest of the three exponents is `gridExp h`, and `gridExp h + 2 ≤ 2^8 (h+1)^4` (`gridExp_le`). Hence `bound_gridOfCost`: the grid stage costs at most `2^(gridExp h + 2) (n+1)^3`. For a core of at most `2k` entries this is at most `gridFactor k (L+1)^3` for `gridFactor k = 2^(2^8 (2k+1)^4)`, which is primitive-recursive (`gridOfCost_bound`, `gridFactor_primitive`). With a points stage whose rounds cost at most `pc k (L+1)^pe`, the rounds of its interpolation stage cost at most `(gridFactor k + pc k) (L+1)^max 3 pe` (`interpCost_bound`).

**`headline_of_points` turns a points stage into the headline.** A points stage on the ports whose rounds cost at most `pc k (L+1)^pe` for a primitive-recursive `pc`, with the stacks of the factorial flow among its scratch stacks, gives `HasseCoverCountingFPT`, with the same side conditions as `headline_of_interp`.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Bit length of the interpolation stage | $(2n+2)+\mathrm{mulUCost}\,n\,n+(n+3)$ | Lay $n^2+2$ cells down from the number of labels in unary. Restore every other stack. |
| Grid stage in a round | $\mathrm{gridOfCost}\,h\,n$ | From the order stage's core length and number of labels, leave the grid store of the round's core order on the layout stacks. At most `gridFactor k (L+1)^3`. |
| Interpolation stage of a points stage | $\mathrm{gridOfCost}\,h\,n+\mathrm{cost}\,I$ | The grid stage, then the points stage. At most $(\mathrm{gridFactor}\,k+\mathrm{pc}\,k)(L+1)^{\max\,3\,pe}$. |

## Pairs, the Lagrange stage and the evaluation stage

The four modules below are new in this pass. They build the second half of a points stage, the Lagrange stage, and reduce the points stage to an **evaluation stage**.

[HassePairs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairs.lean) computes with unreduced pairs of integers over the [register file](#routine-library). A pair is a numerator word and a denominator word on two stacks. Multiplication multiplies componentwise, addition cross-multiplies, negation negates the numerator, and scaling multiplies the numerator by a word. No pair is reduced. Words also move and copy between stacks (`pairMul`, `pairAdd`, `pairNeg`, `pairScale`, `pairMove`, `pairCopy`). Each flow consumes its operand words and pushes the words of the exact integer components of the result on its output pair at every width, modulo the width, and empties every other stack. Each takes exactly its cost: `pairMulCost w = 4w²+26w+22`, `pairAddCost w = 6w²+57w+51`, `pairNegCost w = 8w+8`, `pairScaleCost w = 11w+11+mulCost w`, and `4w+4` and `6w+6` to move and copy.

[HasseLagrange](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrange.lean) builds the Lagrange stage on 42 stacks. Its input is what an evaluation stage leaves: the number `k` of the retained points, a record table whose record `i` holds the point `t i` and the numerator `a i` of `a i / c`, the common denominator `c`, and the pair width `Wp`. The weight of `t i` at zero is `∏ j ≠ i, t j / (t j − t i)`, the same rational as the evaluator's `weight` (`weight_eq`). The stage sums `a i / c` times it as an unreduced pair, by the cross product, and recovers the natural value by one exact division. `lagrange_recover` identifies the unreduced sum with the evaluator's `Exec.recover`. `lagAcc_le_two_pow` bounds both components of the accumulated pair by `2^lagBits k g β`, for `lagBits k g β = k(1+β) + (g+1)k²`, when the numerators and the denominator are at most `A ≤ 2^β` in absolute value and the points are below `G < 2^g`. The flows of the preparation, the outer and inner loops, the record read, the weight multiplication, the term addition and the finish each run at exactly their cost. **`lagrangeFlow_runs`** proves that, from the input store, the stage leaves the word of the value on `Out`, at the output width `w`, empties every one of its stacks and changes no other stack, within `lagrangeCost k Wp w`, whenever `lagBits k g β + 2 ≤ Wp`, the value is nonnegative and below `2^w` and `w ≤ Wp`. The division's own cost depends on the signs of the pair, so the stage's cost is a bound and not an exact count.

[HasseLagrangeTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrangeTime.lean) bounds the cost within a polynomial of the number of pairs and the pair width: **`lagrangeCost_bound`**, `lagrangeCost k Wp w ≤ 2^12 (k+1)^3 (Wp+1)^2` for `Wp ≥ 1` and `w ≤ Wp`. The bounds on the parts are `2^5 (k+1)(Wp+1)` for a point read, `2^7 (Wp+1)^2` for a weight multiplication, `2^9 (k+1)^2 (Wp+1)^2` for the inner loop, `2^11 (k+1)^3 (Wp+1)^2` for the outer loop, `2^5 (k+1)(Wp+1)` for the preparation and `2^7 (k+1)(Wp+1)^2` for the finish. Each follows by expanding the costs.

[HasseEvaluation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEvaluation.lean) defines the **evaluation stage**, which is the remaining obligation of the points stage. An `EvalStage` names, for every input, the retained grid points below `count I`, numerators `nums I j i` over a common denominator `den I j`, a pair width `pwidth I`, a flow, a cost and scratch stacks. Its points must be distinct and positive and enumerate the grid of the round's core order. Its pairs must be the evaluator's point values of the round's order at those points, `(nums I j i / den I j) = Exec.point … (roundP I j)`, with the round's tables `roundD`, `roundB` and the signed census `roundP`. Its denominator must be nonzero, its pair width at least the bit length `interpWidth I.n`, and its magnitudes bounded by `A ≤ 2^β` and `G < 2^g` with `lagBits (count I) g β + 2 ≤ pwidth I`. Its flow must run in a round from `gridded` to the **evaluated store** `Evaluated` within `cost I`: the count, the records, the denominator and the width on the Lagrange stage's four input stacks, the grid's own stacks empty again, and every other stack as the grid stage left it. **`pointsOf_runs`** proves that the evaluation flow followed by the Lagrange stage is a run of a points stage: from the grid store to the word of the interpolation value, restoring every other stack, within `cost I + lagrangeCost (count I) (pwidth I) (interpWidth I.n)`. **`pointOf`** is that points stage. A **bounded evaluation stage** (`EvalStageBounded`) adds primitive-recursive factors `bcount`, `bpwidth` and `bcost` of the cover bound and one exponent `e`, and bounds the count by `bcount k (L+1)^e`, the pair width by `bpwidth k (L+1)^e` and the costs of the rounds by `bcost k (L+1)^e`. **`headline_of_eval`** turns one into the headline through `headline_of_points` and `lagrangeCost_bound`: the rounds of its points stage cost at most `(bcost k + 2^12 (bcount k + 1)^3 (bpwidth k + 1)^2) (L+1)^(5e)` (`EvalStageBounded.lagrange_le`). In the preceding pass the count and the pair width were bounded by functions of the cover bound alone. That form could not be met: `EvalStage.pwidth_unbounded` proves that no function of the cover bound bounds the pair width of any evaluation stage, because the pair width is at least the bit length $n^2+2$ and the antichain on $n$ labels has a cover of size zero (`antichain_cover`). The number of retained grid points also grows with $n$.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Multiply two unreduced pairs | $\mathrm{pairMulCost}\,w=4w^2+26w+22$ | Componentwise. The exact components modulo $2^w$; empty every other stack. |
| Add two unreduced pairs | $\mathrm{pairAddCost}\,w=6w^2+57w+51$ | By the cross product. The exact components modulo $2^w$; empty every other stack. |
| Lagrange stage | $\mathrm{lagrangeCost}\,k\,Wp\,w$ | From the pairs to the word of the value on `Out`. Empty every own stack and change no other stack. At most $2^{12}(k+1)^3(Wp+1)^2$. |
| Points stage of an evaluation stage | $\mathrm{cost}\,I+\mathrm{lagrangeCost}\,(\mathrm{count}\,I)\,(\mathrm{pwidth}\,I)\,(\mathrm{interpWidth}\,I.n)$ | The evaluation flow, then the Lagrange stage. At most $(\mathrm{bcost}\,k+2^{12}(\mathrm{bcount}\,k+1)^3(\mathrm{bpwidth}\,k+1)^2)(L+1)^e$. |

## The point reader

The module below is new in this pass. It is the first piece of an evaluation stage.

[HassePointReader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointReader.lean) reads the grid's membership bits. The grid stage leaves the bits of the grid points $1,\dots,G$ on one stack, the last point on top, and $G$ in unary on another. The reader is one loop. It pops a bit onto a flag. When the flag is set, it prepends the current point, the unary number on the second stack, to a unary list and adds one cell to a unary count. It then drops one cell of the current point. `kept f G` is the list of the numbers $j+1$ with $j<G$ and `f j`, in increasing order, and `point f G i` is its entry $i$. **`reader_runs`** proves that from the bits of `f` and the current point $G$ the reader prepends `ulist (kept f G)` to the list, adds the length of `kept f G` to the count and empties the bits, the current point, the flag and its scratch stack, within `readerCost G = G(2G+10)+1` transitions. **`reader_round`** runs it on the grid store `gridded` of a round. `point_inj` and `point_pos` prove that the points below the count are distinct and positive. **`kept_grid`** proves that they enumerate the evaluator's grid `Exec.grid` of the core order. These are the `hinj`, `hpos` and `himage` obligations of an evaluation stage, for points read from the grid stage's bits. `kept_bound` bounds the number of points by `countFactor k (L+1)` for `countFactor k = 2^(2^4 (2k+1)^2)`, which is primitive-recursive. `readerCost_bound` bounds the reader by `12 countFactor k^2 (L+1)^2`. Both apply to a core of at most $2k$ entries.

| Operation | Transitions | Scope |
| --- | ---: | --- |
| Point reader | $\le G(2G+10)+1$ | Pop the bits of $G$ grid points. Prepend the retained points to a unary list in increasing order, add their number to a unary count, and empty the bits and the unary $G$. At most $12\,\mathrm{countFactor}\,k^2(L+1)^2$ in a round. |

## One active coordinate

[HassePointEvaluation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointEvaluation.lean) proves the last nonempty alphabet case for any finite set of slots, positive multiplicities $m_k$ and integral active entries $z_k$. There are no inactive columns. In each CE row the sum over inactive coordinates vanishes. Applying correctness of the executable solve to that row gives `advance_eq`, so this case can avoid determinant evaluation.

Starting with $x_{0,k}=1$, write $b_s=\sum_k m_k z_k x_{s,k}$. Then

$$x_{s+1,k}=b_s+(s+1)z_k x_{s,k}.$$

`run_pair` proves that reading the zero offset at level $s$ gives $x_{s,k}/s!$. For target $s+1$, `point_pair` gives the point value $b_s/(s+1)!$. Thus the denominator for this case is independent of the sample. If $|z_k|\le Z$ and $s\le n$, `nums_bound` gives $|x_{s,k}|\le ((\sum_i m_i+n)Z)^s$. The dot product has its own bound in `dot_bound`.

`cell_advance` proves a stack trace for one successor entry. The inputs are words for the old numerator, the dot product, the active entry, the successor level and a nonzero common denominator. Three multiplications and one addition push the new numerator and update the denominator, preserving the level and active entry. The cost is exactly $3(7w+7+m_w)+8w+8$. The words encode the two integer components modulo $2^w$. Their mathematical quotient equals the cell read from `Exec.advance`. The shared denominator must be supplied at its old value for each cell. The next section implements this loop for the two slots of an empty core.

`Reader.kept_length_eq` compares the masks from `Grid.fixed_grid` at the proved width. Equal lengths give identical lists, including their order. Consequently `retained_round` identifies the list in each reader run with `retained I`, and `retained_grid` proves the image equation for every round using that one list. The count and point functions in `EvalStage` can remain independent of the round.

## Empty core on stacks

[HassePointStack](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointStack.lean) handles the one-type round. The empty order has two slots and unit multiplicities. At sample $t$ the two active entries are $t$ and $2t+1$. The unique type has population $n$. Theorems `empty_point` and `round_value` identify the numerator divided by $n!$ with the actual perturbed `Exec.point` for an empty order. At zero population the numerator is one. At positive population it is the dot product computed on the last pass.

* `prepare_runs` consumes one unary sample, constructs the entries and initializes both cell numerators, the denominator and the readout to one. The level starts at zero. The unary target is copied to a countdown.
* `dot_runs` preserves the two cells while computing their dot product. `step_runs` runs the cell flow twice using `cell_runs`, the trace underlying `cell_advance`. The first update consumes a copy of the common denominator and discards its result. The second updates the original. `successor` and `levels_runs` prove the array invariant and the exact loop cost $n(\mathrm{stepCost}(W)+1)+1$ at width $W$.
* `finish_runs` pushes the numerator and then the point and clears the work words. `evaluate_runs` reverses the reader list before the sweep so the final records have exactly the original order. The denominator is $n!$ for a nonempty list and one for an empty list. The words encode the exact integer components modulo $2^W$.
* `fromMask_bound` composes the point reader and evaluator. From the mask, grid size $G$, target $n$ and unary width $W=w+1$, it fills the count, flattened `Lagrange.lagRecords`, denominator and width within `maskCost w n G`. This polynomial bound charges all retained samples at the maximum sample $G$.
* `mounted_runs` renames the flow into a caller and also clears five residual grid stacks at the cost of their combined lengths plus five. `prepared_round` proves the resulting `Evaluated` contract given a preparation trace to `loaded` and a `Frame` specifying the caller's wiring and unaffected stacks. It uses `retained_round` to give the same sample order in every round. The preparation must supply the target, pair width, mask, grid size and the register layout. The next section constructs this preparation from `gridded`. Its output represents the point values only in the empty-core case covered by `round_value`.

## Empty-core preparation and bounds

[HasseEmptyWidth](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyWidth.lean) specializes the grid size to $G=n+49$. Put $F=(n+2)(2G+1)$ and $β=(n+2+2G+1)n$. The cell numerators at level $s$ are bounded in absolute value by $F^s$. The sum of the absolute values of the dot product and the scaled cell product at each update is at most $2^β$, before any cancellation. The final numerator and $n!$ also fit that bound. The width $G^4$ covers $β+2$, the output width and the Lagrange requirement with $g=G$ and at most $G$ records.

[HasseEmptyMount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyMount.lean) uses the order loop's label counter as the target. It assigns the seven filled grid stacks to the mask, grid counter and five cleanup registers. With zero inactive columns both tables are empty. The residual nonempty stacks hold the unary grid word length and the two-slot count. Two unary squarings use copies of the grid counter and its square, restoring scratch before the mounted evaluator starts. The four output registers are the Lagrange inputs.

[HasseEmptyBounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyBounds.lean) gives the scratch list and layout mount. For an empty order, `empty_round` runs from `gridded` with empty scratch and output in the underlying store to `Evaluated`. Its points are distinct and positive and its values agree with `Exec.point`. The grid image is `Reader.retained_grid`. The theorem `magnitudes` supplies the Lagrange bounds. The sum of the record count, pair width and transition bound is at most $2^{80}(L+1)^{10}$, so a constant primitive-recursive multiplier suffices. These results specialize the round obligations. The original `EvalStageBounded` quantifies over all inputs, including nonempty orders.

## Recursive targets and integer solves

[HasseChildFrame](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseChildFrame.lean) stores signed target words with the active coordinate first. `suspend` moves that word to a stack with an arbitrary suffix and `resume` moves it back. Each move takes $4w+3$ transitions. Given the negative offset table, `descend` transforms the remaining $r$ words into the exact encoding of `inactiveTarget`. Given the positive table, `ascend` reverses this change. Each shift costs $r(25w+23)+2$ and preserves its offset table. These are separate traces at positive word width, with arithmetic modulo $2^w$. Starting in $[0,n]$, every coordinate at depth $R-r$ lies in $[-(R-r)M,n]$ for offsets of degree at most $M$ (`range_child`). The slot list modification in the existing unary bump flow agrees with the multiplicity change in a cell call (`bump_slots`).

[HasseFrameSolve](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameSolve.lean) identifies the executable arrays with `cells` under `Ready` and gives bounded integer operands. For an offset $a$, write $d_a=\sum_k m_k z_k x_{k,a}$ for the dot product of the old integers with the weighted active entries. At successor level $s+1$, the scaled CE right side is $d_a+(s+1)z_k x_{k,a}$ and the scaled PC right side is $d_a(N_j-a_j)$. The integer matrix $A$ is obtained by applying the two left sides to indicator vectors. With the scaled right sides $b$ in the same row order, `exact_step` proves

$$\det A[i\leftarrow b]=y_i (s+1)\det A,\qquad (s+1)\det A\ne 0,$$

where $y_i$ is the next natural cell. Thus levels can use denominator one. The proof uses the actual square row equivalence, without implementing it on stacks.

From prepared words for these two determinants with the level factor already included in the divisor, `divide_step` runs the signed divider and returns the word of $y_i$. At width $w+1$ it takes at most $15(w+2)+(w+1)(4(w+1)+5)+1$ transitions. It suffices to take $w=\mathrm{bitBudget}+n+\mathrm{solveBudget}$ at $(R,M,n)$. The determinant bound applies to the integer $\det A$ because a nonzero integer denominator has magnitude at least one. The displayed equality then bounds the replaced determinant as well. The width is at most $(\mathrm{bitFactor}+1+\mathrm{solveFactor})(n+1)^2$, with a primitive-recursive multiplier for $R=\mathrm{types}(2k)$ and $M=4k+2$.

[HasseFrameSamples](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameSamples.lean) proves `Ready` for each retained sample with the actual slot and alphabet numbering of the executable grid. For any round, `sample_pair` gives the point value as its integer numerator over one, of magnitude below $2^{\mathrm{bitBudget}(R,M,n)}$. This supplies mathematical record contents. It does not write the records.

[HasseFrameWidth](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean) supplies the general magnitude and output-width inequalities for these records. Let $h$ be the length of the greedy core and $S(h)=1+\mathrm{countFactor}(h)+\mathrm{bitFactor}(\mathrm{types}(2h),4h+2)$. The greedy selection itself witnesses a cover of size $h$. With $t=S(h)(n+1)$, the grid points and count are at most $t$, and a numerator budget of at most $t^2$ bits suffices. Thus $8t^3$ bits cover the Lagrange accumulation and output. This is at most $8S(2k)^3(L+1)^3$ with primitive-recursive multiplier. The width is a formula in $h,n$. Its construction on stacks remains open.

## Retained sample sweep and controller wiring

Tranche 14 works on all core lengths. In [HasseSampleSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleSweep.lean), a single call of the supplied kernel receives the sample in unary and as a word, the label count, core length, census and pair width. It must consume the unary sample, preserve its word, return the signed numerator and restore the other stacks, including arbitrary pending samples and previously written bits. The shared bank reserves 512 additional Boolean stacks for local programs. The choice fixes a finite interface. No proof yet constructs a solver within that interface.

[HasseSampleRound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleRound.lean) reads the mask and reverses the retained list. The loop pops samples until the list is empty. For each it constructs the sample word, calls the kernel and pushes the numerator followed by the sample word. The resulting records are in increasing sample order. After the loop the flow writes the common denominator one, including when no sample was kept.

[HasseSweepBound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepBound.lean) specializes this trace to the exact numerators of the round's perturbed point values. For grid size $G$, pair width $W$ and per-call bound $B$, reading and emitting cost at most $128(G+1)^2W+GB$. [HasseSweepMount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepMount.lean) also drops the grid width, row and column counts and two tables. It shares the order loop's label counter, core length and census and identifies the output with the four Lagrange input stacks.

[HasseSweepStage](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean) packages the remaining obligations as `SampleSweep.Programs`. Given these programs, `bounded` constructs an `EvalStageBounded` with exponent $\max(5,d+1)$ when width preparation plus one point call costs at most $b(k)(L+1)^d$ with primitive-recursive $b$. The theorem `headline` applies the controller to that stage on the specified finite ports. It is conditional. Neither local program is supplied by this reduction.

## Masked width preparation and the single-point solver

Tranche 15 supplies the preparation field of `SampleSweep.Programs`. The flow reads the core length and label count from the masked bank. Its postcondition changes only the pair width. In particular the mask, grid size and census survive, and the temporary stacks are empty again.

* [HasseUnaryPower](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnaryPower.lean) computes a positive unary base raised to a unary exponent by repeated multiplication. The initial value one also handles exponent zero. The loop restores the base and exponent.
* [HasseScale](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScale.lean) constructs the dimensions, sample count factor, degree bound, entry factor and finally `Reader.scale h`. The variable power computes the factor $(M+1)^R$ for $R=\mathrm{types}(2h)$ and $M=4h+2$. The proof of `scaleCost_prim` uses closure under addition, multiplication and exponentiation.
* [HasseWidthBuilder](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthBuilder.lean) multiplies the scale by $n+1$, cubes the result and doubles it three times. This part costs at most twelve times the resulting width. Together, `prepare_correct` and `prep_bound` in HasseScale give the required masked trace at cost at most $\mathrm{prepFactor}(k)(L+1)^3$, with a primitive-recursive factor.
* [HassePointSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointSolver.lean) combines this bound with a supplied point solver of degree $d$ using the sum of the multipliers and degree $\max(3,d)$. Thus `headline_of_solver` is conditional on `SampleSweep.Solver` alone. For an empty core, `empty_numerator` identifies the older two-slot recurrence numerator with the new numerator times $n!$ at every retained point. The theorem `empty_divide` proves that both operands fit the signed sample width and runs the divider on prepared words. Producing those operands on the shared bank and moving the quotient into place remain open.

## Dispatch and the active-first census

Tranche 16 supplies the empty branch of the single-point solver on the shared bank. The other branch starts with the signed target already packed. The theorem `headline_of_nonempty` is conditional on `NonemptySolver`.

* [HasseEmptyOperands](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyOperands.lean) seeds a singleton sample list and runs the two-slot recurrence through all $n$ levels. Before the old record writer would join the point and numerator, the flow drops six temporary words and leaves the scaled numerator and $n!$ on separate stacks.
* [HasseEmptyKernel](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyKernel.lean) maps these stacks to the divider operands. It keeps the caller's point word outside the map. Exact signed division and a final move put the quotient on `total`. The trace consumes the unary point, restores scratch and preserves the context, pending samples and arbitrary output suffix.
* [HasseEmptyTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyTime.lean) proves the kernel contract at sample width $W$ in at most $4096W^3$ transitions. This is at most $4096(8S(2k)^3)^3(L+1)^9$, with primitive-recursive multiplier.
* [HasseActiveCensus](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActiveCensus.lean) scans a copy of the census in increasing type order. Pushing each word puts the last type on top. The proof identifies this order recursively with `Child.rows` and the stack with `Child.packed` of the round's actual target. With $R$ types and $W=w+1$, the exact cost is $3(n+R)+3+n(9W+13)+R(9w+23)+1$.
* [HassePointDispatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointDispatch.lean) tests the core length in one transition. For a nonempty core, it runs the scan within the same $4096W^3$ bound and passes stack `work 0` to the remaining solver. A nonempty solver of degree $d$ thus gives a solver of degree $\max(9,d)$.

## Signed offsets and slot frames

* [HasseSignedOffsets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSignedOffsets.lean) copies a unary tuple from `work 3` in evaluator numbering order. Each digit becomes one word, copied to `work 1` and negated onto `work 2`. Both tables are in active-first order by `signedWords_eq`. For degree $d$, length $r$ and width $W=w+1$, construction takes exactly $3(d+r)+3+d(9W+13)+r(16w+37)+1$ transitions. A shift adds one table to the target on `work 0` and clears both buffers. The total per shift adds $r(25W+23)+2+2(rW+1)$ transitions. The theorem `withOffset_runs` subtracts the offset, invokes a supplied child trace and reconstructs the positive shift from the restored tuple. The child must return the shifted target and tuple. Other work stacks may carry the result.
* [HasseSlotFrames](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotFrames.lean) uses `work 4` for unary multiplicities in slot order and `work 5` for the parent vectors. Each vector contains exactly $M$ delimited runs. Saving copies the vector and bumps the slot indexed on `work 7`. Restoration drops the changed vector and transfers $M$ runs twice, preserving older history. In `withSlot_runs` the overhead around a supplied child trace is at most $4(M(2S+4)+M+2)+4(S+M)+M+7$ for parent sum $S$. The child returns the bumped vector, count and history.
* [HasseSeededSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSeededSolver.lean) starts at the nonempty branch's packed root. Two copies of the core length and two pushes put $M=2h+2$ on `work 10`. A counted loop seeds the all-one vector. This preserves the point, target, context, pending samples and output suffix within the degree-nine budget. The theorem `headline_of_seeded` requires a `SeededSolver` from this store.

## Offset sweep on the point bank

* [HasseBankSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBankSweep.lean) starts the odometer on `work 3` with $r$ digits equal to $M$, using the slot count on `work 10` and inactive dimension on `work 11`. The sweep accepts exactly the offsets of degree at most $M$. The identities `roundDigits` and `roundDegree` use the evaluator's alphabet numbering. The wrapped tuple is dropped, including for $r=0$. With body bound $c$ the cost is at most $2r+3+r(2M+4)+(M+1)^r(c+6rM+2r+7+r(2(M+1)+6)+5)+1+rM+r+1$.
* [HasseTupleFrames](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTupleFrames.lean) moves the tuple to `work 19` above an arbitrary history. Two transfers of exactly $r$ runs recover it in order, leaving older frames untouched. Only the current tuple's size enters the cost.
* [HasseShiftSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseShiftSweep.lean) composes the sweep, signed shifts and tuple frames. On an accepted tuple the supplied child receives the packed inactive target minus the offset and an empty tuple stack. It must return that target, the saved tuple and the parent dimension. The flow restores the tuple and target before the next decrement. The per-accepted-round bound is twice `shiftCost w r M` plus $2(M+r)+2+2(r(2M+4)+r+2)$ and the child budget. The invariant allows results on other work stacks.
* [HasseRootCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootCount.lean) counts the census entries, restores the census and drops one count cell for the active coordinate. Starting from `seededRoot` this takes $4n+9R+3$ transitions and establishes `SweepReady`. The packed target still contains its active word.

## Active frames, child scheduling and root return

* [HasseActiveFrames](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActiveFrames.lean) uses the sample width to move the active signed word from `work 0` onto `work 20` above earlier words. The remaining target is the restriction along the left inclusion. Suspension preserves `SweepReady`. Given a body trace between suspended stores, the wrapper restores the active word in $8W+6$ extra transitions including suspension. For a positive child dimension, `descend_runs` drops one dimension cell and replaces it after the child in two transitions.
* [HasseSlotLoop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotLoop.lean) visits slots $M-1$ down to zero. A false delimiter on `work 21` separates the current counter from older counters. After each decrement the remaining run is copied to the bump index. Each child receives the bumped vector, with the parent saved on `work 5`. It must preserve those frames. For parent sum $S$ and child bound $c$, write $B=c+4(M(2S+4)+M+2)+4(S+M)+M+7$. The loop including setup takes at most $1+2M+2+M(2M+3+B+1)+1$ transitions.
* [HasseChildSchedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseChildSchedule.lean) runs one scalar call then the slot loop at each accepted offset, using the same supplied child code. Its bound is `c + sweepTime M r (callTime w M r (slotTime M S c))` for $W=w+1$. The intermediate stores may carry results. This is a trace composition theorem. It does not construct the recursive child or identify a result array.
* [HasseRootReturn](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootReturn.lean) identifies the round target at the counted dimension. After restoration, `releaseRoot` drops the packed target, slot vector, slot count, inactive count and unary point. It keeps the encoded point, supplied result on `total`, context, pending samples and output suffix.
* [HasseSuspendedSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSuspendedSolver.lean) bounds counting, suspension, resumption and cleanup together by $4096W^3$ on retained points. A bounded solver between the two suspended stores therefore gives a `SeededSolver` of degree $\max(9,d)$ and the headline. The solver must compute the numerator and restore its frames.

## Signed branching and zero coordinates

* [HasseActiveRoute](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActiveRoute.lean) reads one word of width $W=w+1$ from the suspended stack. A sign test handles negative values directly, including the least signed integer. For nonnegative values the sign of the negation distinguishes positive from zero. Both paths undo the negation. All three continuations start with the entire original store, at an overhead of at most $14w+27$ transitions.
* [HasseDimensionRoute](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDimensionRoute.lean) uses an empty result stack to request another coordinate. Each descent records a true bit on `work 22`, drops one dimension cell and suspends the next word. An empty alphabet writes one. A negative coordinate writes zero. A zero coordinate leaves the result stack empty. After a result arrives, a second loop restores one target word and one dimension cell per true bit, stopping at the caller's false delimiter.
* [HasseZeroChain](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroChain.lean) proves `childRoute_runs` for packed signed targets within range. The output is the word of the numerator of `Exec.point`, with every other stack restored. The bound is $B+3w+12+r(22w+47)$ for dimension $r$. The hypothesis `PositiveTrace` requires a run of cost at most $B$ only at the first strictly positive coordinate reached. It is vacuous on a path ending at a negative coordinate or the empty alphabet.
* [HassePositiveSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePositiveSolver.lean) proves the signed range at sample width for the initial census and every target satisfying `Child.Range` and connects this dispatch to the suspended root. The wrapper and dispatch overhead fit $4096W^3$. A bounded `PositiveSolver` gives a `SuspendedSolver` of degree $\max(9,d)$, hence the conditional `headline_of_positive`.

## Recursive returns and cell records

* [HasseContinuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseContinuation.lean) implements a single finite loop. A call pushes a scalar (false) or cell (true) bit on `work 23` and a delimiter on `work 22`. An empty result triggers signed descent. A positive coordinate issues a scalar call on the smaller alphabet. A nonempty result triggers rewind and selection of the return handler. An empty tag stack exits. `Segment` composes portions of this loop by quantifying over the remaining run, so recursive calls do not enlarge the flow syntax.
* [HasseRecursiveCall](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecursiveCall.lean) proves `child_segment` for both tags. For signed targets in range, it delivers the numerator word of `Exec.point` to the selected handler on the original caller store. The hypothesis `ResumeTrace` covers the first positive coordinate after any zero coordinates. It is vacuous for negative and empty terminal cases. For word width $w+1$, dimension $r$, positive segment bound $B$ and handler bound $n$, the bound from the marked store is $B+3w+14+r(25w+56)+n$.
* [HasseScalarReturn](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScalarReturn.lean) moves a returned word from `total` onto `work 24` for a scalar or `work 25` for a cell in $4w+7$ transitions, preserving older words. `stored_child` includes this operation before the supplied continuation.
* [HasseReturnInduction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReturnInduction.lean) proves `ReturnLaw.calls` by induction on the dimension. The local proof after storing the scalar may use child traces for all valid frames at the smaller dimension. `positiveOfReturns` constructs a `PositiveSolver` given two fixed continuation flows, an invariant and depth budget satisfying the law at each retained sample, and a uniform time bound. Tranche 24 supplies the invariant and handlers parametrized by one post-initialization flow. Its correctness and budget remain open.
* [HasseCellBank](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCellBank.lean) wires the returned cells and a second bank on `work 26` to the record routines. Given a unary address on `work 27`, reads push the indexed word onto `total` and writes replace exactly that word from `total`, consuming the index and preserving older arrays. The costs are `Records.readCost` and `Records.writeCost`. This does not compute addresses from offsets or prove a complete level update.

## Remaining obligations

The following reductions describe the obligations at the earlier checkpoints.
[Tranche 30](#tranche-30-binary-machine-bound) supplies candidate witnesses.
Tranche 96 [checks these machine witnesses](#all-input-machine-checks).

[HasseBitAddress](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBitAddress.lean) proves `headline_of_computes`. A sufficient remaining witness is a **single** choice of finite stack and label types, entry label and program body, together with `Nat.Primrec f` and `Stack.Computes entry p f d` for one absolute $d$. For every valid input and every cover bound $k$, the body must run from the separated unary size and comparison table to the trim label with only a big-endian word left. Its value must be the count. The body transitions plus that word's length must be at most $f(k)(L+1)^d$.

1. The core orders and the offset vectors are now enumerated on stacks, the order sweep reads its comparisons from the input table, and the census of types for an order runs on stacks. The order stage passes each core order's census to a consumer. The minor tests of the grid filter now run on stacks, and one sweep decides them on every restricted alphabet (`maskBits_eq`). The tables of $D$ = `matrix (accept c)` and $B$ = `integerMatrix`, the grid size and the width are laid down from the core length and the number of labels, and `gridOf_fixed` gives the grid of `Exec.fixed c` on a stack. One piece of this step remains. For nonempty cores the point evaluation `Exec.point` must run on stacks. Its recursion over alphabet sizes builds the arrays indexed by offset vectors at each size and solves them. The initial records on stack 25 contain the numerators of the level-zero entries. Successor levels still require a stack implementation.
2. Flows now call the signed routines of the [register file](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseALU.lean), exact division and the record table on their own stacks. They move words between table records and the unit, and the factorial factor of each order's term runs on stacks. Determinants of table entries run on stacks, and `det_range` bounds every minor that the grid filter tests by the entry bound. For the grid filter a width flow computes the width from the core length and the number of labels, and `width_ok` proves it sufficient. The general division and pair widths now have mathematical bounds. Construct the recursive division width on stacks, assemble the matrix and right sides, run the determinant flows on them and supply the resulting words to the verified division trace. Account for all intermediate values and the total cost.
3. The consumer is built from a term stage ([HasseConsumer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConsumer.lean)), the term stage from an interpolation stage ([HasseStage](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStage.lean)), the interpolation stage from a points stage ([points stages](#points-stages-and-the-grid-stage-in-a-round)), and the points stage from an evaluation stage and the Lagrange stage ([evaluation stage](#pairs-the-lagrange-stage-and-the-evaluation-stage)). The remaining witness is exactly one **bounded evaluation stage** (`EvalStageBounded` in [HasseEvaluation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEvaluation.lean)). It is an evaluation stage: a flow that, in a round `j < rounds I` with `valid I j = true` on the core order `c = pick (Exec.core I) (tuple I j)`, starts from the store `gridded r ρ I j Wd (interpWidth I.n) b`: the round's store with the grid's bits, sizes, counts and tables of `c` on the layout stacks `ρ`, the bit length `n²+2` on `Wd`, and `Out` and the scratch stacks empty. It ends in the evaluated store within `cost I`: on the Lagrange stage's four input stacks, the number of retained points, a record per point holding the point and the numerator of its value over a common denominator, the denominator's word and the pair width; the grid's stacks empty again and every other stack restored. Its points must be the retained grid points of the order, and its pairs the evaluator's point values `Exec.point (perturb D B t) 1 (signed census)`, with `D` and `B` the round's tables. Its count, pair width and cost must be bounded by primitive-recursive factors of the cover bound times one power of the input length and one, as `bcount k (L+1)^e`, `bpwidth k (L+1)^e` and `bcost k (L+1)^e`. The [point reader](#the-point-reader) provides its points and their count on stacks, with `hinj`, `hpos` and `himage` and the bound on the count. The empty-core branch now has a concrete preparation, frame, width, magnitude estimates and uniform bound. For larger alphabets, supply a `PositiveSolver`. Supply the continuation from the completed initial bank in `positiveOfBanks`. It must compute the active base value, update successor levels, construct the scaled rows and determinant tables on stacks, and feed the bounded divider. Restore the suspended state with the numerator on `total`. The wrapper returns it to the sample traversal. Width preparation is proved. Bound the intermediate arithmetic and supply the uniform cost proof for one solver call. The general sweep uses denominator one even for empty cores. The empty branch now supplies that normalization on the shared bank. The Leibniz flow works on prepared tables. The recursive solves can normalize after each cell, while the Lagrange stage uses unreduced pairs. Its widths must come from the input, with every intermediate value bounded. The Lagrange stage, the points stage from the two stages, and the headline from a bounded evaluation stage are done.

The [research report](research/reports/2026-11-29-hasse-vertex-cover-fpt/) also discusses jump profiles, modular width and other applications. The audit includes the Lean lemmas in both report trees. This receipt concerns the Hasse vertex-cover counting headline only.

## Tranche 101 on nibbles

**PARTIAL. Fresh Lean UNVERIFIED.** GitHub and the clean checkout
agreed at `09e85b6cbc17a509b771c7d185422181c0ca64a2`. Both hosted
checks were queued. The [queue guard](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py)
reported a 12,884,901,888-byte cgroup limit. This is half the
required `-M24576` cap. Physical RAM was also below twice that cap.
No Lean command ran, even for the version query. There is no new
compilation, axiom output or kernel replay. No Lean file changed.

### Matching the earlier audit to current sources

We reconstructed the [tranche 97 driver](#tranche-97-verification-totals)
using its original 31 roots and audit template with the current report
sources. All three published fingerprints matched, for the sorted
module names, the driver body with its ordered source inputs, and the
generated file. This ties the earlier receipt to these 488 modules.
It does not recheck the archived compiler output.

All 3,292 named requests in that driver survive. The current plan
adds 317 requests on the same modules. The other 408 modules have
1,086 named requests, including 1,081 public proofs. Of those modules
342 can run before the 64 certificate groups, the positive sum and
the exact clocks. The source scan covered 8,815 named declarations.
It found no `sorry`, `admit` or `native_decide` outside comments or
strings in 896 modules, three standalone drivers and 13 generated
drivers. The generator reproduced all 65 certificate files.

The [queue](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py) now accepts earlier
audits at specified module counts. Each uses the roots of the actual
build prefix, including isolated modules, with every public proof in
scope. No module is compiled twice. The first 618 modules form the
shortest prefix containing all 488 from the old receipt. The next
two intervals each add 106 modules. The first three drivers check
declarations only. The existing ten drivers retain their typed
examples and [tranche 100 digests](#matching-source-declarations-to-modules).

| Build prefix | Modules outside the 488 | New public proofs outside the 488 | All named requests | All public proofs |
| ---: | ---: | ---: | ---: | ---: |
| 265 | 0 | 0 | 2,682 | 2,383 |
| 618 | 130 | 388 | 4,002 | 3,638 |
| 724 | 236 | 692 | 4,306 | 3,942 |
| 830 | 342 | 1,009 | 4,623 | 4,259 |
| 896 | 408 | 1,081 | 4,695 | 4,331 |

The [log checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) resolves all
259 local `#print axioms` requests in 63 modules to unique source
names. The two private reports in `HasseFixedCoreCount` now enter
the same dependency comparison as the public reports. A different
owner with the same short name fails. Log checks also reject named
diagnostics such as `error(lean.unknownIdentifier):` and
`warning(lean.deprecated):`. The dependency allowlist remains
`propext`, `Classical.choice` and `Quot.sound`.

To reproduce these source checks, run the following from the report
directory in a checkout containing the recorded revision.

```bash
python3 -B - <<'PY'
from check_clock_queue import DRIVER as d, audit_stages
from hashlib import sha256
from pathlib import Path
import re, subprocess

record = (d['LEAN'].parent/'VERIFY-187.md').read_text()
archive = record.split('### Tranche 97 verification totals\n',1)[1].split('## Tranche 96 ',1)[0]
roots = archive.split('roots=(\n',1)[1].split(')',1)[0].split()
old = subprocess.check_output(['git','show','dab65a08b3:lean/HasseCoverAudit.lean'], text=True)
paths, graph, _ = d['plan']()
owners = d['dependency_closure'](graph, roots)
files = [f for f in paths if f.stem in owners]
source = d['source_owners'](files)
names = [n for n in re.findall(r'^#print axioms (\S+)',old,re.M) if n in source]
assert (len(roots),len(owners),len(names)) == (31,488,3292)
floor = sum(p for n,(_,p) in source.items() if not n.startswith('_private.'))
head, _, body = d['audit_sections'](old)
body = body.replace('theorems ≥ 1626',f'theorems ≥ {floor}')
modules = ',\n    '.join(chr(96)+m for m in sorted(owners))
text = '\n'.join([*('import '+r for r in roots), head+modules+body,
                  *('#print axioms '+n for n in names)])+'\n'
stamp = sha256(text.encode())
for f in files:
    stamp.update(f.stem.encode()+b'\0'+sha256(f.read_bytes()).digest())
driver = text+f'#eval IO.println "Clock audit complete {stamp.hexdigest()}"\n'
for digest in [sha256(('\n'.join(sorted(owners))+'\n').encode()), stamp, sha256(driver.encode())]:
    assert digest.hexdigest() in archive
    print('Matched', digest.hexdigest())
assert files[-1] == paths[617]
for name, scope in audit_stages(True,[265,618,724]):
    d['cleaned'](Path(name+'.lean'),scope.source)
    covered = {p.stem for p in scope.files}
    new = [f for f in scope.files if f.stem not in owners]
    entries = d['source_owners'](new)
    print(name,len(covered),len(covered-owners),len(entries),
          sum(p for n,(_,p) in entries.items() if not n.startswith('_private.')),
          len(scope.names),scope.minimum,sha256(scope.source.encode()).hexdigest())
assert set(names) <= set(scope.names)
print('Other requests on original 488',len((set(scope.names)-set(names)) & source.keys()))
PY
```

On a host meeting the memory requirements, add
`--prefix 265 --prefix 618 --prefix 724` to the [serial command](#coverage-of-the-declaration-audit)
with `--milestones`. Keep the same options with `--resume`.
For a single source listing use `python3 -B check_clock_lean.py
--prefix 618 --driver`. Here the restart test used synthetic
logs and objects for all 909 commands. Interruption at
`HasseEdgeExact` left only that module and the final driver to
repeat. A second restart invoked nothing.

### Bounding the remaining bits by curvature

The [orbit computation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_orbits.c)
uses $B=2^{15}$. For $0\le r<B$ the low 15 bits of $p(r+Bj)$ are
constant and the next 15 advance by $p'(r)$ modulo $B$. This follows
by expanding modulo $B^2$. On each orbit the code slides a window
of 1,848 terms, removing one popcount and adding the next. Reversing
a window replaces a stride $v>B/2$ by $B-v$. The stride $B/2$ just
alternates. Two tables used successively cover the other strides.
This counts $[0,60555264)$, after which direct evaluation removes
the prefix before each job and adds the last five arguments.

Write $\{x\}=x-\lfloor x\rfloor$. The [remaining bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_curvature.py)
use the identity
$$
\sum_{j>w}\{z/2^j\}=\operatorname{popcount}(\lfloor z/2^w\rfloor)+\{z/2^w\},
\qquad w=30.
$$
Each bit contributes a geometric series. On each interval $[a,a+n)$,
terms above the varying bits follow exactly from the common high
quotient and the sum of $p$ by forward differences. For a varying
modulus $m=2^j$, set $x_i=p(a+i)/m$, $d_i=\Delta x_i$, $e_i=\Delta d_i$.
The initial forward differences through the degree are nonnegative,
with the first three positive. Thus $d_i,e_i$ are positive and
nondecreasing.

Both $\sum_{i<n}\{x_i\}$ and $\sum_{i<n}\{-x_i\}$ are at least
$$
n/2-1/(8d_0)-(x_n-x_0)/2.
$$
Indeed the left endpoint of an increasing unit sawtooth on each
interval of length $d_i$ contributes at least its integral average
minus $d_i/2$. For the negative sign use right endpoints and prepend
$x_{-1}=x_0-d_0$, omitting the last interval. In either case the
lengths increase weakly and sum to at most $x_n-x_0$. On any interval
the integral of the centered sawtooth is at least $-1/8$, by its
periodic quadratic primitive. Summation by parts against the
decreasing inverse lengths gives the stated loss $1/(8d_0)$.

For even $4\le K\le n$, let
$g(v)=\min_y K^{-1}\sum_{j<K}\{y+jv\}$ and $D(v)=1/2-g(v)$.
The minimum puts one term at zero. For each choice of that term the
sum is affine between consecutive Farey fractions of order $K-1$,
with limiting endpoint values at least the actual values. Therefore
$g$ dominates the chords of its endpoint minima. Trapezoids for $D$
give an upper bound $\mu$ on its mean, rounded up to millionths.
The deficit is periodic, even by reversal, and nonnegative by averaging
over $y$. It is $(K-1)/2$-Lipschitz since a change of stride by $h$
can be accompanied by a translation making every increment nonnegative
with mean $(K-1)|h|/2$.

For $L=n-K+1$, both fractional sums are also at least
$$
L(1/2-\mu)-\mu/e_0-\frac{K^2-1}{12}(d_n-d_0).
$$
Use all $L$ windows, in which each term appears at most $K$ times.
Majorize each window of $x$ by its secant and each window of $-x$
by its tangent through indices $r=K/2-1$ and $r+1$. Raising a value
by $u\ge0$ increases its fractional part by at most $u$. The error
at index $j$ is a nonnegative combination of the second differences.
Its coefficient sum, obtained on unit curvature, is $j(K-1-j)/2$
or $(j-r)(j-r-1)/2$, respectively. Averaging in $j$ gives
$(K-1)(K-2)/12$ or $(K^2-4)/24$, the latter no larger. Summing each
translated second difference over starts costs at most $d_n-d_0$.

The absolute slopes $v_i$ of these lines have nondecreasing increments
at least $e_0$ and total change at most $d_n-d_0$, including the next
window for the final increment. Replacing $D(v_i)$ by its integral
average up to $v_{i+1}$ costs at most $(K-1)(v_{i+1}-v_i)/4$ by
Lipschitz continuity. This combines with the line errors to give
$(K^2-1)/12$. The integral of $D-\mu$ on any interval is at most
$\mu$ by periodicity and nonnegativity of $D$. Summation by parts
as above bounds the sum of averages by $L\mu+\mu/e_0$.
The two signs give two-sided bounds since $\{x\}+\{-x\}\le1$.
The code takes the best lower bound at each modulus. For the integral
estimate it floors the two penalties inside the numerator over two
and subtracts one. For a window it floors the reward and subtracts
the floors of two penalties and two extra units. In each case the
extra loss covers both rounding errors. Subtracting the final
$\{z/2^w\}$ terms loses strictly less than $n$ in the lower bound,
so an integer lower bound $A$ on the fractional sums gives
$A-n+1$ on the higher bits.

| Weighted quantity | Lower | Upper |
| --- | ---: | ---: |
| Low 15 bits | 4,299,742,801,496 | 4,299,742,801,496 |
| Next 15 bits | 4,585,322,233,815 | 4,585,322,233,815 |
| Low 30 bits | 8,885,065,035,311 | 8,885,065,035,311 |
| Positive tails $Q$ | 19,448,841,429,688 | 55,156,878,225,793 |
| Common inspections $S$ | 172,033,803,185,619 | 207,741,839,981,724 |

The independent interval for $Q$ is 37.1% narrower than the
[low-24-bit interval](#counting-the-low-24-bits). Only after computing
all the bounds did the script compare each proposed job total with
its interval. All 9,970 distinct jobs matched, representing 10,107
occurrences. The ordered rows had SHA-256
`c496da41b6126d3ded340aca5b646cc8604305614cb7cfc23040ed604871e47f`.
Two runs agreed on that digest. The six new tests include short exact counts,
tied phases, Farey trapezoids and comparisons with independent orbit
prefixes. The five clock-bound tests also passed.

The fixed charge is 152,584,961,755,931. The new lower endpoint
clears the paired three-label threshold for another digit by
10,098,585,635 steps. The adaptive threshold is 11 steps lower.
For each machine the endpoints now agree in **731 of 745** leading
digits for three labels. For four to six labels the common lengths
remain 1,030 of 1,044, 1,030 of 1,045 and 1,030 of 1,046 respectively.
This is a numerical bound, without a full Lean reduction.

From the report directory use a private scratch directory `$work`.
The orbit table takes 512 MiB and the native code requires POPCNT.

```bash
set -euo pipefail
export HASSE_ORBIT_LIB="$work/orbits.so"
cc -std=c11 -O3 -mpopcnt -Wall -Wextra -Werror -fPIC -shared \
  -o "$HASSE_ORBIT_LIB" check_edge_orbits.c
python3 -B -m unittest -v test_edge_bounds test_edge_curvature
nice -n 10 python3 -Bu check_edge_curvature.py "$HASSE_ORBIT_LIB" | tee "$work/curvature.log"
nice -n 10 python3 -B - "$work/curvature.log" <<'PY'
from check_edge_bounds import N, batches, baselines, check_clocks, visits, HERE
import json,sys
pairs, valuations, _, _, charges, _ = map(sum, zip(*batches(), strict=True))
totals = list(map(sum, zip(*visits(), strict=True)))
fixed = totals[9]+pairs*322*N-valuations+charges
assert fixed == 152584961755931
bases = baselines(totals)
lo, hi = [fixed+int(x) for x in next(line for line in open(sys.argv[1])
                                     if line.startswith("Positive bounds ")).split()[2:]]
print('Inspection bounds', lo, hi)
check_clocks(json.loads((HERE/'clock-predictions.json').read_text())['one_edge'], bases, lo, hi,
             unfixed=(14,14,15,16))
PY
```

## Tranche 100 on nibbles

**PARTIAL. New Lean UNVERIFIED.** The clean checkout and the fetched
draft matched at `1e1a9531e02ff099f3ec2c063bf3b590e0acab3d`. Both
hosted checks were queued. The [serial runner](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py)
now checks the tightest cgroup v2 limit on the lane's path. The guard
reported 12,884,901,888 bytes, below the required `-M24576`. The host
also has less than twice that cap in RAM. No Lean process ran and the
cap was never lowered. The [488-module receipt](#tranche-97-verification-totals)
remains the last combined build. The work below supplies no new
compiled axiom reports or kernel replay.

### Matching source declarations to modules

The [driver](lean/HasseCoverAudit.lean) now emits one `Owned` row for
each compiled constant attributed to a report module. It records the
module, theorem status, axiom dependencies and full name. The
[checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires unique rows, all modules, consistent totals and axiom union,
agreement with each named `#print axioms` response and matching
recursive companions. Only `propext`, `Classical.choice` and `Quot.sound`
are allowed. Across stages it compares the dependencies of names
identified in source. A generated constant can change owner as the
set of imports grows.

The source inventory covers the following explicitly named declarations.
The compiled audit also checks generated constants and instances outside
this subset when it runs.

| Source declarations | Public | Private | Total |
| --- | ---: | ---: | ---: |
| Theorems and lemmas | 4,331 | 1,079 | 5,410 |
| Other named declarations | 3,109 | 296 | 3,405 |
| Total | 7,440 | 1,375 | 8,815 |

Each smaller audit now uses a lower bound on theorem entries from its
own imports. Previously the full lower bound of 4,331 also applied to
smaller scopes. The headline, production and degree drivers respectively
cover 265, 322 and 283 modules with minima 2,383, 2,613 and 2,477.
The complete driver still requests 4,695 named reports including all
4,331 public proofs and 1,769 public sample proofs.

All ten drivers and the inventory regenerated byte for byte. The
static check found no `sorry`, `admit` or `native_decide` outside
comments and strings in the 896 report modules, three standalone
drivers or generated drivers. All 65 certificate sources reproduced.
The table records source checks only. Both count columns include
private names.

| Generated driver | Named declarations | Proofs | SHA-256 |
| --- | ---: | ---: | --- |
| `IndependentAudit` | 8,486 | 5,082 | `31133d76b47e708fc35315f4c3f3b3b74b1156aa7bfe64c03045a9436df9c5e0` |
| `CountAudit1` | 8,492 | 5,087 | `37fe007b57071075608b99a738ccdcd33fa4e3a949d4956260ea585583fa28a9` |
| `CountAudit2` | 8,497 | 5,092 | `4e20cfb1cea10a2a0f140742392941e9a1b291efa3a9c9b939a357418019b9fa` |
| `CountAudit4` | 8,507 | 5,102 | `912bb801599d966828e6062ec3db0c41123bce54b87037863c3bfe68ffdcd2ef` |
| `CountAudit8` | 8,527 | 5,122 | `23fe718b4f4f547645931e6f64d79ced93539a831bae0447e55ca98b15cb6a38` |
| `CountAudit16` | 8,567 | 5,162 | `fffadc5ba80554964c206dfea27da0ee61d7cd0918e52358761229fc44536c0e` |
| `CountAudit32` | 8,647 | 5,242 | `adbdc84946e0b972d54d0be3a9070a0d36b21559d0822973479db5a31cfbed55` |
| `CountAudit64` | 8,807 | 5,402 | `cc56a713e8af93f8a4a89b176b7c253c13184f49d62f7b572c8899520b9c056b` |
| `CountAuditpositive` | 8,808 | 5,403 | `f90ee93ad0d4aa678af40499b0e70b5fcd2f6a66470e225b4a98892481df8d24` |
| `CompleteAudit` | 8,815 | 5,410 | `99a4dd515043df54c7870f2a42e25087beeb050445711c949d8b32a0750ded67` |

The sorted inventory had SHA-256
`f25d9a3b7025556e3efd0dbf475e98c1ef98550b84d0b3a3eb46f718b5831ae8`.
For the [driver generation and staged build commands](#coverage-of-the-declaration-audit)
keep `-M24576` and use a host meeting the memory requirements for
any compilation. The following reproduces the table and inventory
digest from the report directory without invoking Lean.

```bash
python3 -B check-machine.py
python3 -B - <<'PY'
from hashlib import sha256
from check_clock_queue import audit_stages
from check_clock_lean import DRIVER
for name, audit in audit_stages(True):
    owners = DRIVER['source_owners'](audit.files)
    print(name, len(owners), sum(p for _, p in owners.values()),
          sha256(audit.source.encode()).hexdigest())
    if name == 'CompleteAudit':
        rows = ''.join(f'{m}\t{int(p)}\t{n}\n' for n, (m, p) in sorted(owners.items()))
        print(sha256(rows.encode()).hexdigest())
PY
```

### Reusing the degree-six subtotal

[Group 63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
is the first stage after the independent modules. Its new `row252`
uses `Block252.sum_eq 16` and `Block252.total` for the single
`Job.count` in batch 252. It checks the actual singleton job list
and the packed total by kernel decision, avoiding a second reduction
of the sixteen slices. The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_certificates.py)
checks the coefficients, endpoints, packed word and all sixteen full
entries against the separate block sources. The [previously checked
subtotal](#tranche-97-lean-checks) remains **6,150,368,727**. The new
join and the full reduction of 37,278,589,560,845 remain **UNVERIFIED**.

### Counting the low 24 bits

Write $B=4096$ and group the arguments of an integer polynomial $p$
by residue modulo $B$. In one group starting at $a$, the binomial
expansion gives

$$p(a+Bj)\equiv p(a)+Bj p'(a)\pmod{B^2}.$$

Thus the low 12 bits are constant and the next 12 advance by
$v=p'(a)\bmod B$ modulo $B$. The [C routine](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_residues.c)
tabulates prefix sums for the cycles of length $B/\gcd(v,B)$,
including the constant cycle when $v=0$. Adding one per term makes
prefixes strictly increasing even at zero. A decrease detects a wrap
in a partial cycle. Subtracting the length removes the extra units.

The [slice check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_residues.py)
also recovers each low byte by the earlier period-256 method. For
bits above the low 24 it splits each slice into 16 subintervals
and applies the [endpoint bounds](#bounds-before-reading-the-slice-counts)
to each nonempty one after dividing by $2^{24}$ and rounding down.
It checks inclusion in the earlier interval for every slice before
reading any proposed amounts.

| Common weighted contribution | Set bits |
| --- | ---: |
| Low 12 bits | 3,386,966,773,002 |
| Next 12 bits | 3,662,369,294,777 |
| Low 24 bits | **7,049,336,067,779** |

The low byte alone gave 2,185,117,876,853. The positive tail interval
narrowed by 17.5%. Adding the independently recomputed fixed charge of
152,584,961,755,931 gives the inspection bounds.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| Positive tail bits | 8,895,418,983,329 | 65,676,787,740,466 |
| Common inspections | 161,480,380,739,260 | 218,261,749,496,397 |

Every proposed count fell within its own interval across 159,520
distinct slices, 161,712 with multiplicity. Both runs gave identical
output with SHA-256 `e3533013c8e16f3dc2badc31b1766f2e94902e1c20d0dc044d0d71b989086ce6`
for the sorted residue rows. The common leading digits for both
predictions remain 730 of 745, **1,030 of 1,044**, 1,030 of 1,045
and 1,030 of 1,046 for three through six labels. This is numerical
evidence. It does not prove the exact total.

From the report directory with a fresh private `$work` outside the
checkout, run the following on a host supporting POPCNT.

```bash
export HASSE_RESIDUE_LIB="$work/residues.so"
cc -std=c11 -Wall -Wextra -Werror -O3 -mpopcnt -fPIC -shared \
  -o "$HASSE_RESIDUE_LIB" check_edge_residues.c
python3 -B check_edge_residues.py "$HASSE_RESIDUE_LIB"
python3 -B - <<'PY'
from check_edge_bounds import N, batches, baselines, check_clocks, visits, HERE
import json
pairs, valuations, _, _, charges, _ = map(sum, zip(*batches(), strict=True))
totals = list(map(sum, zip(*visits(), strict=True)))
fixed = totals[9]+pairs*322*N-valuations+charges
assert fixed == 152584961755931
lo, hi = fixed+8895418983329, fixed+65676787740466
print('Bounds',lo,hi, flush=True)
bases = baselines(totals)
check_clocks(json.loads((HERE/'clock-predictions.json').read_text())['one_edge'], bases, lo, hi)
PY
```

### Probe 45

Job 33 ran the last rewind (phase 3) of a division row in sample 11,
with samples numbered from zero. The [scheduler](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
computed the entry states of 56 slices. The [native loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
shared control and read both immutable zero pages afresh. It checked
120,867,331,368 page pairs, 560 further vector pairs and 9,119 bit
pairs in 785.03 seconds with nine workers and exited zero. The
**990,145,178,719,135** new positions make up the half-open interval
$[246042746928657288549134550300225,246042746928657289539279729019360)$.

The [incremental restart](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
from job 33 and the [reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py)
from 10,098 original interiors and 51,181 ordered runs agreed at
both stops. The two 71,729,120-byte streams matched byte for byte.
The [union](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_union.py)
adds 13,977,948,526,831,507 positions from the two historical zero
logs, taken at their recorded hashes. They were not rerun.

| Evidence | SHA-256 |
| --- | --- |
| Native rows for probe 45 | `e05cd8377b2bcd183d699a2db7fbdbee711eab73c2ff5e3b1758fdb5930722b5` |
| Probe-only, two terms, 83,638,268,658,335,735 positions, 6,753 gaps | `2594ef6ffe1b4ede144acc0e82a8ca0719980756f46c9f1b6254938076e077f4` |
| Probe-only, first halt, 88,763,690,001,647,687 positions, 72,948 gaps | `a12588d8b156c2c2c3b7513e92b3ed9f428b706bcba688690267e4e5f10ca896` |
| Combined, two terms, 97,616,217,185,167,242 positions, 6,752 gaps | `90b55d8b559d56fc4086c478f3ed05b32be237c2d637fa6c5a866670a24181ca` |
| Combined, first halt, 102,741,638,528,479,194 positions, 72,947 gaps | `e08dece95cfc344bd695c9182f4593dbeac07a3e09a0fe3e0c717d32af86ca16` |

The complement through first halt contains **54,806,021,878,359,603,163,957,843,057,358,691**
positions, including 10,011 interiors in 46,798 ordered runs. The
946 sample gaps consist of 588 in padding, 245 between windows and
113 later interiors. The final division retains 12 padding gaps and
five between windows. The first outside gap is still
$[24752891320555456,36401296292042942)$. Resume from the **probe-only**
checkpoint at **job 34** for probe 46, the subtraction in sample 11.

### Checking all published restarts

The [reverse check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_history.py)
reconstructed the return fields from arithmetic cuts and the final
rewind suffixes from the factorial digits. It matched the published
SHA-256 values of 33 sample logs and three final logs, covering
**3,472 sample slices** across 83 probes and **224 final slices**
across four probes. Starting from checkpoint 34 it put the retired
sample interiors back one at a time, checking lengths, counts and
digests at both stops of all **29** published checkpoints. Restoring
the four final interiors then recovered the original orders of 6,787
and 72,986 gaps, including the individual runs of each rewind.

Three grouped executions agreed on all 9,800 rows (SHA-256
`f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2`),
all 49 call quadruples and the first halt. One used grouped advances,
one used 2,240 saved returns from 61 probes and the third used all
3,472 digest-matched sample predictions. The 56 fresh rows agreed
with the grouped rows after changing their label. The predictions
add no observations to physical coverage.

### Reproducing restart 34

Use the [sample ten inputs](#reproducing-the-sample-ten-checks) with
its output directory as `$prev`, a fresh private `$work` and the
original ordered stream in `$ordered90`. To regenerate only the
starting checkpoint use `python3 -B check_probe_checkpoint.py "$ordered90"
--first 33 --end 33 --save-base "$work/inc33"` and set
`inc33="$work/inc33"` in place of the assignment below.

```bash
set -euo pipefail
ulimit -c 0
export TMPDIR="$work"
inc33="$prev/inc33"
cc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/check_div_gap" check_div_gap.c
log="$work/probe45.log"
python3 -B check_div_gaps.py "$work/check_div_gap" \
  --later --first 33 --end 34 --jobs 9 > "$log"
python3 -B check_probe_resume.py "$inc33" "$log" \
  --first 33 --end 34 --save "$work/inc34"
python3 -B check_probe_checkpoint.py "$ordered90" --first 33 --end 34 \
  --logs "$log" --save "$work/rebuilt34"
cmp "$work/inc34" "$work/rebuilt34"
python3 -B check_zero_union.py "$work/inc34" --checkpoint 34 --historical
python3 -B check_probe_history.py "$work/inc34" --checkpoint 34
python3 -B check_live_dispatch.py --save "$work/grouped.rows" > "$work/grouped.log"
sed -n 's/^ProbeReturn 45 /Division 45 /p' "$work/grouped.rows" | cmp - "$log"
python3 -B check_live_dispatch.py --initial "${first[@]}" --native "${later[@]}" \
  "$probe38" "$probe39" "$prev"/probe{41,42,43}.log "$log" \
  --save "$work/mixed45.rows" > "$work/mixed45.log"
cmp "$work/grouped.rows" "$work/mixed45.rows"
tail -n +2 "$work/mixed45.log" | cmp - "$work/grouped.log"
sha256sum "$log" "$work/inc34" "$work/mixed45.rows"
```

### Tranche 100 focused checks

All **143 distinct tests passed without skips**. These comprise 76
phase and receipt tests, 35 queue, driver, block and residue tests,
27 bounds, scalar, live and zero tests and five reverse checks.
The residue tests cover all 4,096 strides, including the constant
cycle, wraparound and empty slices. The reverse tests reject altered
tape fields, changed suffix words, overlapping gaps and incorrect
orders, counts, digests or stops. The [queue test](research/reports/2026-11-29-hasse-vertex-cover-fpt/test_clock_milestones.py)
uses synthetic objects and logs for the 906 commands. After interruption
at `HasseEdgeExact`, the restart repeated only that module and the
final audit. The next restart issued no commands. The time-bound
check verified 94 size bindings and fields and 50 polynomial
differences across 11,316 nonzero coefficients. Shell syntax passed.
All 20 SHA-256 values in this tranche matched the regenerated files
or accounting logs. The 58 checkpoint values at the two stops also
matched the published records.

Use the [tranche 97 native environment and receipt list](#tranche-97-verification-totals)
and the [scalar library](#direct-signed-inspection-count). In the
phase command replace `InputTests.test_source_scope_and_membership`
with `PhaseTests ResourceTests InputTests` and append
`ReceiptTests.test_scoped_logs ReceiptTests.test_combined_audit`.
With the residue library above, run the remaining checks as follows.

```bash
export HASSE_SCALAR_LIB="$work/scalar.so"
python3 -B -m unittest -v test_clock_queue test_clock_lean test_clock_milestones \
  test_edge_block252 test_edge_residues
python3 -B -m unittest -v test_edge_bounds test_edge_scalar test_live_returns \
  check_zero_pair_tests check_zero_finish_tests
python3 -B -m unittest -v test_probe_history
python3 -B check-time-bounds.py
bash -n check.sh
```

### Tranche 100 manuscript

The [paper](preprints/hasse-vertex-cover-fpt/paper.tex) gives the
new coverage and the numerical contribution from the low 24 bits.
Two builds in separate private directories with cached Tectonic,
`SOURCE_DATE_EPOCH=1797292800` and `--only-cached --untrusted --keep-logs`
gave byte-identical [PDFs](preprints/hasse-vertex-cover-fpt/paper.pdf)
and identical extracted text. Each has four US Letter pages, 58,254
bytes and all 14 fonts embedded. Neither log showed warnings, errors
or box diagnostics. The rendered last page was checked visually.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `663163f7dc60e6416388a2a81c72e75f74653c60ff3a721831c97ef5da5c1abd` |
| `paper.pdf` | `e1efa3cf4d86720c64f429c3d67e6eac2fa143b29f396801310bb122d7855586` |

## Tranche 99 on nibbles

**PARTIAL. New Lean UNVERIFIED.** The initial fetch, draft PR and
clean worktree agreed at `720a3d737236301c549749f394702c9ae5078e07`.
Both hosted builds were queued. The required `-M24576` exceeds the lane's
12 GiB cgroup limit and half the host's 32,386,544 KiB of RAM. The
serial runner's memory check deferred before the version query. No
Lean process ran and the cap was never lowered. The [488-module
audit](#tranche-97-verification-totals) remains the last combined
Lean receipt. No new axiom output or kernel replay is claimed.

### Coverage of the declaration audit

The [standalone driver](lean/HasseCoverAudit.lean) now requests an
individual axiom report for every public theorem or lemma identified
in the two report trees. The [source check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
found **4,331 public proofs**, including 1,769 sample proofs. Compared
with the [previous plan](#two-stages-of-the-declaration-audit), the
352 additional requests cover 332 proofs, six previously unrepresented
modules with definitions and 14 more definitions checked locally.
Each of the 896 modules owns a named request. The driver requires at
least 4,331 theorem entries. Its threshold is checked against the
source inventory. Private declarations still fall under the driver's
module-wide axiom scan.

The previous generated drivers omitted the standalone driver's 37
typed examples. The [planner](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_lean.py)
now retains 30 examples before the long counts. The complete driver
retains all 37 and adds one for the four exact grids together.
The [queue](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py)
checks 259 local reports in 63 modules. For the 257 public names
it also requires agreement with the combined dependencies. The two
private names are local to `HasseFixedCoreCount`. Repeated audits must
preserve the dependency sets and recursive companions already seen.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed.

With `--milestones` the queue first checks 830 modules independent of
the expensive groups. It then adds groups in increasing source size,
starting with `span63`. Each intermediate driver checks a typed
`Span` example for every included group. A separate stage checks
`totalJobs Job.count = 37278589560845` via `positive_bits` before
compiling `HasseEdgeExact`. The final driver uses the joined results.
The planner reproduced all 65 certificate sources byte for byte.
Every row below describes generated code. The bit column sums proposed
counts with multiplicity.

| Stage | Modules | Requests | Public proofs | Examples | Weighted slices | Proposed bits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Independent | 830 | 4,623 | 4,259 | 30 | — | — |
| 1 group | 831 | 4,624 | 4,260 | 31 | 16 | 6,150,368,727 |
| 2 groups | 832 | 4,625 | 4,261 | 32 | 176 | 61,650,599,653 |
| 4 groups | 834 | 4,627 | 4,263 | 34 | 496 | 171,037,172,361 |
| 8 groups | 838 | 4,631 | 4,267 | 38 | 1,792 | 578,533,053,370 |
| 16 groups | 846 | 4,639 | 4,275 | 46 | 8,320 | 2,577,196,288,279 |
| 32 groups | 862 | 4,655 | 4,291 | 62 | 36,256 | 10,212,254,183,653 |
| 64 groups | 894 | 4,687 | 4,323 | 94 | 161,712 | 37,278,589,560,845 |
| Positive sum | 895 | 4,688 | 4,324 | 95 | 161,712 | 37,278,589,560,845 |
| Complete | 896 | 4,695 | 4,331 | 38 | 161,712 | 37,278,589,560,845 |

All ten generated drivers matched a second generation byte for byte.
The source checks found no `sorry`, `admit` or `native_decide` outside
comments and strings in the report modules, three standalone drivers
or generated drivers. The [restart test](research/reports/2026-11-29-hasse-vertex-cover-fpt/test_clock_milestones.py)
used synthetic objects and logs for the actual module order. After
interruption at the last module, only that module and the complete
audit ran again. A further restart issued no commands.

| Generated driver | SHA-256 |
| --- | --- |
| `IndependentAudit` | `32be46fb92dbd0eebf1196f447f30cb760b801d4db784dcab5b9fafd53bb265e` |
| `CountAudit1` | `18d0e91c2b3a695d6a5a15608c4e890acfe5ef01eaaa8a1f23dd43073b082620` |
| `CountAudit2` | `3f49ef6e7812099dc0c5bfbdd41908cfebb9d1c179ae8d5b2b25ad34cf8894a9` |
| `CountAudit4` | `b769201afc607e3544e867f5cea6c17b3f5f733e1bc0fb06065e4ff5b660df39` |
| `CountAudit8` | `8cfc69abbdaed1d65826d08b8db578c82da55aec33d1c26711a1fa95ad90e076` |
| `CountAudit16` | `bf7c0b36f4cf27064e08c64add4964339e4097faf30cb32b7cad2cb1ff57452b` |
| `CountAudit32` | `1a167e854c6195c0e772fa96a493cf368acbe8e24cc63aafeaede01c664fc54d` |
| `CountAudit64` | `40ba168ffddc1fe8c795177062cc17ed56b7ef50e3f56c14dcf4d0d85c728670` |
| `CountAuditpositive` | `236cffb18ded25c5ab6bc9d030a0ce0e44fceb9dfc01e3ef523c8400c7059fcd` |
| `CompleteAudit` | `2e98378d5768508a5a6da90445b90016fca6a04d1d59a71a9fae3a615c7ee256` |

From the report directory, use private scratch `$work` outside the
worktree. The following commands only read and generate sources.

```bash
set -euo pipefail
python3 -B check-machine.py
for stage in independent positive complete; do
  python3 -B check_clock_lean.py --stage "$stage" --driver > "$work/$stage.lean"
done
for k in 1 2 4 8 16 32 64; do
  python3 -B check_clock_lean.py --groups "$k" --driver > "$work/groups$k.lean"
done
sha256sum "$work/"{independent,positive,complete,groups{1,2,4,8,16,32,64}}.lean
```

Only on a host with sufficient memory, use the [pinned compiler and
packages](#two-stages-of-the-declaration-audit) with the same flags
including `-M24576`. Add `--resume` to continue with identical inputs.

```bash
python3 -B check_clock_queue.py "$work/queue" --compiler "$compiler" \
  --packages "$packages" --milestones
```

### Bounds before reading the slice counts

The [numerical check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_bounds.py)
uses the normalized positive polynomials and the slice cuts. Every
Horner suffix is positive at the first argument of its job. By
induction from the leading coefficient it remains positive and
nondecreasing. For an integer polynomial $p$, the low byte of $p(t)$
repeats after 256 arguments. Summing one period and accounting for
partial periods gives exactly **2,185,117,876,853** set bits in these
bytes over the weighted jobs.

For the higher bits, divide the endpoint values of every nonempty
slice by 256 and round down to get $a,b$. If $a=b$, its popcount is
fixed. Otherwise let $k$ be the bit length of $a\mathbin{\mathrm{xor}}b$
and $c$ the popcount of their common prefix. The interval contains
both sides of the carry between the two halves of the $k$-bit suffix.
The minimum is $c+1$ unless the first suffix is all zeros, giving $c$.
The maximum is $c+k-1$ unless the last suffix is all ones, giving $c+k$.
Multiplying these bounds by the slice length and adding the low bytes
gives an interval for each proposed slice.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| Positive tail bits | 3,005,645,538,852 | 71,837,099,148,359 |
| Common inspections including the fixed charge of 152,584,961,755,931 | 155,590,607,294,783 | 224,422,060,904,290 |

The checker recomputed the affine, paired and exceptional charges.
It priced point one, any points past the common interval, widening
of negative words and the fixed grid work. Subtracting both grid
endpoints from the corresponding full time endpoints gave the same
non-grid charge. The adaptive clock adds 11. Only then did the check
read the saved predictions and compare each base plus the [previous
scalar result](#direct-signed-inspection-count) with its prediction.

For **every** value in the inspection interval the leading digits of
both predicted times agree with the saved times. The matching lengths
are 730 of 745, **1,030 of 1,044**, 1,030 of 1,045 and 1,030 of 1,046
for three through six labels respectively. The four-label calculation
fixes one more digit than the earlier bound. Finally all 159,520
distinct proposed slice counts (161,712 with multiplicity) lay inside
their own intervals. These bounds do not prove the exact sum.
Run `python3 -B check_edge_bounds.py` in the report directory.

### Probes 41 through 43

Jobs 30 through 32 added **4,717,696,281,880,026** distinct positions.
Together with the earlier probe 40, they cover all four probe interiors
of sample 10. The surrounding intervals still contain gaps.

For probes 41 and 42 the [native scheduler](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
calculated slice entries. For probe 43 the [running caller](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
supplied the control state and all six tapes at entry. It calculated
56 slice starts relative to that entry. As the caller accepted
the parallel results in order, it checked each slice start against
the preceding return and the last return against the expected cut.
The [AVX2 loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
read both immutable zero pages afresh. It shared control across
positions. All three runs exited zero. The time for probe 43 includes
the grouped execution through first halt.

| Probe | Scan | Positions | Page pairs | Further vector pairs | Remaining bit pairs | Workers | Seconds |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 41 | Subtraction | 990,145,178,718,969 | 120,867,331,368 | 560 | 8,953 | 9 | 379.78 |
| 42 | Restore | 1,572,565,427,293,342 | 191,963,553,096 | 1,288 | 1,182 | 10 | 602.10 |
| 43 | Comparison | 2,154,985,675,867,715 | 263,059,774,880 | 168 | 7,747 | 10 | 822.89 |

The global intervals are half open.

- Probe 41 covered $[224333092787893410188852342820161,224333092787893411178997521539130)$.
- Probe 42 covered $[229760506323084379778922894690177,229760506323084381351488321983519)$.
- Probe 43 covered $[235187919858275349368993446560193,235187919858275351523979122427908)$.

| Restart | Stream | SHA-256 |
| ---: | --- | --- |
| 31 | Native rows for probe 41 | `27df6a3df4b3d0984411011c818bf1c5369ae35d55f204ef730c27218c3318e7` |
| 31 | Probe-only, two terms, 78,920,572,376,455,543 positions, 6,756 gaps | `e3acaa62bd31c155a48371424092494e8c2216bb1c9b6ecaf32bb95e015bc6ec` |
| 31 | Probe-only, first halt, 84,045,993,719,767,495 positions, 72,951 gaps | `188a755d65d7e40cbff5fb9c5300a4ff4a85209a79928e31aebee629d8733a1c` |
| 31 | Combined, two terms, 92,898,520,903,287,050 positions, 6,755 gaps | `cea8abdae7cdbf390329c396af766f04694d44fdbdd8ced8d615412123080ce1` |
| 31 | Combined, first halt, 98,023,942,246,599,002 positions, 72,950 gaps | `1081440edb7f540e630955456d042ca2fa9fd14182f91fee0afef44510474098` |
| 32 | Native rows for probe 42 | `a69ce015aa200156b96dbd751d17edec9d691200397d9d5d40e98abf02cc0189` |
| 32 | Probe-only, two terms, 80,493,137,803,748,885 positions, 6,755 gaps | `f6acc7365dba96037f535f5fb9c8adf83888e22ca5bebf1435862cc00a6a6ad4` |
| 32 | Probe-only, first halt, 85,618,559,147,060,837 positions, 72,950 gaps | `78c96210b2215eef900653c74c03f651063e2b50dfb747ae6489904a6a35e1d8` |
| 32 | Combined, two terms, 94,471,086,330,580,392 positions, 6,754 gaps | `3a8a95f629a1887f442e01f2f1191aaaa27829392501c758577e7be512441167` |
| 32 | Combined, first halt, 99,596,507,673,892,344 positions, 72,949 gaps | `2209b287e58615421f14c58e45f750263378444da862fe098c0fc0e5dce68fe5` |
| 33 | Native rows for probe 43 | `0a116a1d5b809a8497035e31803cbc6ffe25fd84c68c9a8b00de0cd8353229d3` |
| 33 | Probe-only, two terms, 82,648,123,479,616,600 positions, 6,754 gaps | `75f68a0bed916b90eb5fb643ee18602c0764ef71fc760124b42aef032b5351ec` |
| 33 | Probe-only, first halt, 87,773,544,822,928,552 positions, 72,949 gaps | `36a752122f53c415ab1b531e98c03fa58b09604733ae9f0d6bee163110b93307` |
| 33 | Combined, two terms, 96,626,072,006,448,107 positions, 6,753 gaps | `a6114a9b916b3bfe6d40cca7e927d7ecc23df88452568a865d73542d99598685` |
| 33 | Combined, first halt, 101,751,493,349,760,059 positions, 72,948 gaps | `4ce0920ce57a1cfd53021c67d458860f8f8fafdf62862f1222573ef4ef791993` |

The [incremental check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
started from job 30 for each prefix and also from jobs 31 and 32
for the respective next probe. At both stops all digests agreed with
[reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py)
from the original ordered intervals. Each full stream matched byte
for byte. The [combined totals](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_union.py)
include the two historical zero logs by their published hashes once,
adding 13,977,948,526,831,507 positions. The earlier logs are inputs
to the accounting. They were not rerun.

The live probe 43 run used 2,128 saved returns from 59 probes plus 56
new returns. Loading the new log afterwards gave 2,184 saved returns
from 60 probes. The grouped execution, the live launch and the saved
log runs after each probe agreed on all **9,800** rows (SHA-256
`f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2`),
all 49 quadruples of call boundaries and the first halt at
54,806,021,878,359,603,266,699,481,585,837,885. The 168 native rows
matched the corresponding grouped records after changing the row label.
Only individually observed positions count toward physical coverage.

Through first halt the combined union now covers **101,751,493,349,760,059**
positions with **72,948 gaps**. The complement includes 10,012
interiors in 46,799 ordered runs. The 947 sample gaps consist of
588 padding gaps, 245 between windows and 114 later probe interiors.
The final division retains 12 padding gaps and five between windows.
The first outside gap remains $[24752891320555456,36401296292042942)$.
Resume at job 33 for probe 45 using the probe-only checkpoint.
Continuous physical replay through halt remains open.

### Reproducing the sample ten checks

Use the report directory, a fresh private `$work`, the [two historical
arrays](#probe-38), the [two tranche 98 logs](#probe-39) in `$probe38`
and `$probe39` and the original ordered stream in `$ordered90`.
The starting `$inc30` is the probe-only checkpoint. If needed,
recreate it with `python3 -B check_probe_checkpoint.py "$ordered90"
--first 30 --end 30 --save-base "$inc30"`.

```bash
set -euo pipefail
ulimit -c 0
cc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/check_div_gap" check_div_gap.c
python3 -B check_live_dispatch.py --save "$work/grouped.rows" > "$work/grouped.log"
nice -n 10 python3 -B check_div_gaps.py "$work/check_div_gap" \
  --later --first 30 --end 31 --jobs 9 > "$work/probe41.log"
nice -n 10 python3 -B check_div_gaps.py "$work/check_div_gap" \
  --later --first 31 --end 32 --jobs 10 > "$work/probe42.log"
logs=("$work/probe41.log" "$work/probe42.log")
prior=("--initial" "${first[@]}" "--native" "${later[@]}" "$probe38" "$probe39")
nice -n 10 python3 -B check_live_dispatch.py "${prior[@]}" "${logs[@]}" \
  --run-probe 43 --jobs 10 --exe "$work/check_div_gap" \
  --log "$work/probe43.log" --save "$work/launch43.rows" > "$work/launch43.log"
cmp "$work/grouped.rows" "$work/launch43.rows"
tail -n +3 "$work/launch43.log" | cmp - "$work/grouped.log"

logs=()
previous="$inc30"
for probe in 41 42 43; do
  end=$((probe-10))
  log="$work/probe$probe.log"
  logs+=("$log")
  sed -n "s/^ProbeReturn $probe /Division $probe /p" "$work/grouped.rows" | cmp - "$log"
  python3 -B check_probe_resume.py "$inc30" "${logs[@]}" \
    --first 30 --end "$end" --save "$work/inc$end"
  if (( end > 31 )); then
    python3 -B check_probe_resume.py "$previous" "$log" \
      --first "$((end-1))" --end "$end" --save "$work/step$end"
    cmp "$work/inc$end" "$work/step$end"
  fi
  python3 -B check_probe_checkpoint.py "$ordered90" --first 30 --end "$end" \
    --logs "${logs[@]}" --save "$work/rebuilt$end"
  cmp "$work/inc$end" "$work/rebuilt$end"
  python3 -B check_zero_union.py "$work/inc$end" --checkpoint "$end" --historical
  python3 -B check_live_dispatch.py "${prior[@]}" "${logs[@]}" \
    --save "$work/mixed$probe.rows" > "$work/mixed$probe.log"
  cmp "$work/grouped.rows" "$work/mixed$probe.rows"
  tail -n +2 "$work/mixed$probe.log" | cmp - "$work/grouped.log"
  previous="$work/inc$end"
done
```

### Tranche 99 focused checks

All **97 tests passed without skips**. The 46 phase tests took
259.505 seconds. The other 51 took 123.588 seconds. They included
native checks at reduced width for all four scan phases, bad returns,
restart corruption, the full synthetic schedule and all 32,896
nonempty subintervals of the byte range. The clock tests also rejected
the same erroneous offset applied to both predicted times.
The time-bound checker verified 94 size bindings and fields and 50
polynomial differences across 11,316 nonzero coefficients. The shell
syntax check passed. All 28 SHA-256 values in this tranche were
matched against the generated files and accounting logs.

Use the [native executables, environment and 44 phase tests](#tranche-97-verification-totals)
and the [scalar library](#direct-signed-inspection-count) as in
[tranche 98](#tranche-98-focused-checks). Add `ReceiptTests.test_scoped_logs`
and `ReceiptTests.test_combined_audit` to the phase list. Then run the
remaining checks in the report directory.

```bash
export HASSE_SCALAR_LIB="$work/scalar.so"
python3 -B -m unittest -v test_clock_lean test_clock_queue test_clock_milestones \
  test_edge_bounds test_edge_scalar test_live_returns check_zero_pair_tests check_zero_finish_tests
python3 -B check-time-bounds.py
bash -n check.sh
```

### Tranche 99 manuscript

The [paper](preprints/hasse-vertex-cover-fpt/paper.tex) now gives
the updated individual coverage, the extra four-label digit and the
scope of the earlier Lean subtotal. Two builds in separate private
directories with cached Tectonic, `SOURCE_DATE_EPOCH=1797292800` and
`--only-cached --untrusted --keep-logs` produced identical [PDFs](preprints/hasse-vertex-cover-fpt/paper.pdf)
and identical extracted text. Both have four US Letter pages, 58,267
bytes and all 14 fonts embedded. Neither log contained warnings,
errors or box diagnostics. The rendered last page was checked visually.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `d6325889034812b12b25603876c84e925bf32c6dec641af61d339331a92aa907` |
| `paper.pdf` | `14d29beff9fe3548ab7f4a551e5896119a01b53f5bc7ecee52929db333018425` |

## Tranche 98 on nibbles

**PARTIAL. No fresh Lean verification.** The initial fetch, draft PR
and clean checkout agreed at `dab65a08b33706e521461e0ac956b0ad96ebd823`.
Both hosted jobs were queued. The required 24 GiB cap exceeds half
of 32,386,544 KiB physical RAM. The lane has a 12 GiB cgroup limit.
No Lean process was launched and no lower cap was substituted.

The [grid-bound experiment](#tranche-97-verification-totals) was private
on bakkie. The fetched branch, PR comments, available task records and
local scratch supplied no completion receipt. Its final process status
is unknown. **Discarded for this tranche.** No experimental change or
result is used. The committed [grid bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeDrainBounds.lean)
retain SHA-256 `2fb17afe48571128a9b3a719b6d625aaa30757c5733ff5638cb1953781140f44`.

### Two stages of the declaration audit

The [planner](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_lean.py)
reproduced the exact tranche 97 driver, completion marker and sorted
module digest. Its 488 modules and 3,292 requests are subsets of
the first stage. The other 408 modules account for 1,051 requests.
Of those, 342 modules and 979 requests can be checked before any
`HasseEdgeProof` group. The remaining 66 modules comprise the 64
groups, [their sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean)
and [the exact clocks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean).

| Static plan | Roots | Modules | Named requests | Driver SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Independent of the long counts | 86 | 830 | 4,271 | `51823b64ad3cbc9f63065760bcd8594377d3cb63d8bdbabcae0f4cc7236bb6e6` |
| Complete | 84 | 896 | 4,343 | `54db91a729a5fcc2e3fac3261cf9bf17b334e01e8584deb0221bc93c0a6997a4` |

The complete plan covers both report trees, all three driver source
checks and 1,769 public sample proofs. The source scan found no
forbidden proof tokens outside comments and strings. The first order is a byte-identical
prefix of the second. All nine local dependency checkouts matched
the manifest pins with no tracked changes. These are static checks.
No fresh axiom output, kernel replay or controller execution in Lean
is claimed.

The [serial queue](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py)
uses one worktree lock and compiles each report module once in order.
It runs the first driver before starting the long counts. Only successful
attempts enter the saved prefix. A restart checks the pinned inputs,
compiler, commands, logs, driver sources and object hashes in order.
The drivers check the named axiom reports, declaration union and
source-bound completion markers. The interruption and corruption tests
used **synthetic** outputs. The queue has not yet run with Lean.
It does not perform the separate kernel replay or execution phases
of [the full checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py).

For the static plans, use the report directory and a private directory
`$work` outside the checkout.

```bash
set -euo pipefail
for stage in independent complete; do
  python3 -B check_clock_lean.py --stage "$stage" --order > "$work/$stage.paths"
  python3 -B check_clock_lean.py --stage "$stage" --driver > "$work/$stage.lean"
done
head -n 830 "$work/complete.paths" | cmp - "$work/independent.paths"
sha256sum "$work/"{independent,complete}.lean
```

On a host with enough RAM, use the installed pinned compiler binary
and a prebuilt Lake packages directory. Add `--resume` only to continue
the same queue with the same inputs. The flags are `-M24576 -j2
--trust=0 -DwarningAsError=true`, including the memory cap on the
version query.

```bash
python3 -B check_clock_queue.py "$work/queue" --compiler "$compiler" --packages "$packages"
```

### Direct signed inspection count

**Numerically checked, Lean reduction open.** The
[Python driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_scalar.py)
recovered each oriented minor from its values at $0,\ldots,6$ and
compared the result with its determinant at $60{,}555{,}268$. At
most six columns are affine, so seven values suffice. The 26,025
visits give 16,682 different signed polynomials. We retained their
multiplicities and counted the two signs separately.

For $t=2,\ldots,60{,}555{,}268$ the [scalar loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_scalar.c)
counts one value at a time, then advances the differences in ascending
order. For a $b$-bit signed word the loop counts all $b$ bits, adds
$321-b$ if the sign is negative and charges two for zero. Here
$b\in\{64,128,192,256\}$. Evaluating the polynomial with absolute
coefficients at the right endpoint bounds the value strictly below
$2^{b-1}$ in magnitude. The differences can be taken modulo $2^b$
because each update is an addition. At every stop Python evaluated
the entire difference table anew and compared every limb.

The run used eight workers, Python 3.12.3 and GCC 13.3.0. It returned
zero after 1,628.89 seconds, with peak RSS 103,328 KiB. It evaluated
1,010,182,964,094 polynomial and point pairs representing
1,575,950,823,675 visits. The sum was computed before looking up
the proposed slice values.

| Contribution | Count |
| --- | ---: |
| Affine and constant visits | 2,961,841,881,949 |
| Nonlinear visits $R$ | 186,901,709,434,827 |
| All 321-bit inspections $S$ | **189,863,551,316,776** |
| Positive unpaired tails $Q$ included in $R$ | **37,278,589,560,845** |

After cancellation and normalization the same computation matched
all 159,520 distinct slices of 9,970 jobs. With multiplicity there
are 161,712 slices of 10,107 jobs. It reproduced all 64
[certificate group sources](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_certificates.py)
and the [joining source](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean)
byte for byte. No packed polynomial fields or parity recursion were
used to obtain the direct sum. This comparison neither compiles
the sources nor proves the proposed controller times.

| Scalar evidence | SHA-256 |
| --- | --- |
| Signed rows in coefficient order, including multiplicities and slices | `5455897f5b33b68428cb475058f1e4641093b1692fc567d80dd3274d4cf26ea7` |
| Native library | `412d2e120d532301eea796971df9e0c9c54a0c366142e1751ade9a761832f00a` |
| Run log including timings | `3661266ab16f1f23013f887fcd4d4bdba548abb34af51293e3ca1411ed8e66c0` |

Use the report directory on a host with POPCNT. The row digest is
independent of worker completion order.

```bash
set -euo pipefail
cc -O3 -mpopcnt -fPIC -shared -std=c11 -Wall -Wextra -Werror \
  check_edge_scalar.c -o "$work/scalar.so"
nice -n 10 python3 -Bu check_edge_scalar.py "$work/scalar.so" \
  --workers 8 --full > "$work/scalar.log"
```

### Four grid prices from the signed count

At 21, every forward difference through the degree has the sign
of the leading coefficient. Addition preserves this condition, so
there are 7,926 negative words per point from 21 onwards. The first
20 points add 1,075 negatives beyond that rate. Adding the first
point and up to three extra points to $S$, widening each negative
word and adding the [fixed cost](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_growth.py)
gave these numerical matches to [the proposed grid clocks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean).

| Labels | Inspections at actual width | Grid transitions |
| ---: | ---: | ---: |
| 3 | 319706316430859650156 | 710165170465262000532056530098754 |
| 4 | 319706326990010300323 | 710165205647893852300841982062874 |
| 5 | 319706337549161104112 | 710165240830526866069319012620044 |
| 6 | 319706348108312103984 | 710165276013161041837506810872637 |

```bash
python3 -B - "$work/scalar.log" <<'PY'
import json, re, sys
from pathlib import Path
from check_edge_scalar import END, polynomials, differences, at, cost
from check_grid_growth import dimensions, fixed
text = Path(sys.argv[1]).read_text()
assert text.splitlines()[-1] == "Scalar rows SHA-256 5455897f5b33b68428cb475058f1e4641093b1692fc567d80dd3274d4cf26ea7"
total, = map(int, re.findall(r"^Affine \d+ nonlinear \d+ all (\d+)$", text, re.M))
weights = polynomials()
rate = correction = 0
for p, w in weights.items():
    assert at(tuple(map(abs, p)), END+3) < 2**320
    ds = differences([at(p, 21+i) for i in range(len(p))])
    assert all(d*p[-1] > 0 for d in ds)
    rate += w*(p[-1] < 0)
    correction += w*sum((at(p,t) < 0)-(p[-1] < 0) for t in range(1, 21))
assert (rate, correction) == (7926, 1075)
expected = json.loads(Path("clock-predictions.json").read_text())["one_edge"]
assert [r["n"] for r in expected] == [3, 4, 5, 6]
for row in expected:
    n = row["n"]
    _, _, width, size = dimensions(2, n)
    assert size == END+n-3
    extra = sum(w*cost(at(p,t)) for t in (1, *range(END+1, size+1)) for p,w in weights.items())
    inspections = total + extra + (width-320)*(size*rate + correction)
    grid = fixed(2, n) + inspections
    assert grid == int(row["grid"])
    assert f"gridTicks 2 {n} = {grid}" in Path("HasseEdgeExact.lean").read_text()
    print(n, inspections, grid)
PY
```

### Probe 38

On sample 9, job 28 checked the subtraction over
$[208050852182320501418640687210113,208050852182320502991206114503284)$.
All 56 native slices returned successfully in 652.12 seconds with
ten workers. The 191,963,553,096 full page pairs, 1,288 further vector
pairs and 1,011 remaining bit pairs add **1,572,565,427,293,171**
positions. The slices use calculated entry states and shared control.

The [incremental restart](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
and the [reconstruction from the original intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py)
gave byte-identical probe streams. The full stream retains 10,016
compressed interiors with 46,803 runs. The [outside-gap check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_union.py)
applied the two historical logs by their published hashes once.
The first remaining gap starts at 24,752,891,320,555,456.

| Job 29 checkpoint | SHA-256 |
| --- | --- |
| Native probe 38 rows | `47af6d793d7a471013983dc3aa125d885a6c08c89c123c3f7ad0312217ca0fad` |
| Probe-only two terms, 75,775,441,521,869,030 positions, 6,758 gaps | `a6a2ee0990c45b73243ceb894404dad99bfe7ee3c4b13c394163b784ad3853ec` |
| Probe-only first halt, 80,900,862,865,180,982 positions, 72,953 gaps | `03eedb4f66b4d2234e9f0505b4d317c2e7a740971c2ac42d0b3e8fa08979e7ce` |
| Combined two terms, 89,753,390,048,700,537 positions, 6,757 gaps | `4cd5884f2e65713164574064e651c2527b27c6e8f8636ada00c935ece34b02df` |
| Combined first halt, 94,878,811,392,012,489 positions, 72,952 gaps | `473e83b0ad241572d8c02481e2949eeb1528e1e3450b09f0ac966b244f699a0e` |

The [live interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
now accepts native returns directly. At each selected cut, it reads
the current control and six tapes. It checks both source decrements,
both destination increments, the two unchanged registers and every
suffix, then continues from the returned zero lengths. A separate
grouped run, a run using the 56 new rows and one using 1,960 logged
returns agreed on all four boundaries for all 49 calls and all 9,800
return rows through halt. The return stream kept SHA-256
`f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2`.
This checks how the observations join the grouped computation.
It does not turn unobserved spans into physical observations.

For reproduction, use the [native dispatch commands](#reproducing-the-dispatch-check)
with `--later --first 28 --end 29 --jobs 10` and the job 28 restart.
The following commands use the eight first-probe logs in tranche
order from 83 through 90 and the six later probe logs for 5, 6, 7,
9, 10 and 11. The respective concatenated hashes are
`acd0552eb753b36e51d8c1f6034c94926c9a00e75aca0da99b0645d2ffdf8680`
and `09995a913a676de2ca16a2584431438d1f2dc44079e07787784a6039c2c33a27`.
Omit both historical arrays and `--initial` to check only probe 38.

```bash
python3 -B check_live_dispatch.py --save "$work/grouped.rows" > "$work/grouped.log"
python3 -B check_live_dispatch.py --initial "${first[@]}" \
  --native "${later[@]}" "$work/probe38.log" --save "$work/native.rows" > "$work/native.log"
cmp "$work/grouped.rows" "$work/native.rows"
tail -n +2 "$work/native.log" | cmp - "$work/grouped.log"
python3 -B check_zero_union.py "$work/inc29" --checkpoint 29 --historical
```

### Probe 39

Job 29 completed the later probes of sample 9. It covered
$[213478265717511471008711239080129,213478265717511473163696914947673)$
with 56 slices and seven workers in 1,252.82 seconds, exit zero.
There were 263,059,774,880 full page pairs, 168 more vector pairs
and 7,576 bit pairs. This adds **2,154,985,675,867,544** positions,
bringing the increase for the two probes to **3,727,551,103,160,715**.

Both incremental routes, starting at job 28 or 29, matched the
reconstruction from the original ordered intervals byte for byte.
At first halt 10,015 interiors remain in 46,802 ordered runs.
The 950 sample gaps consist of 588 padding gaps, 245 between windows
and 117 later probe interiors. The final division still has 12 padding
gaps and five between windows. The first remaining gap outside division
is unchanged. Restart at job 30 for probe 41.

| Job 30 checkpoint | SHA-256 |
| --- | --- |
| Native probe 39 rows | `e27dff70d3c32e75851e61f5f854b8d44ad2efb2c44088c9aacd6f65c31a5e37` |
| Probe-only two terms, 77,930,427,197,736,574 positions, 6,757 gaps | `c4bee13ec1776c44788b8dbb4f1026fda8817ec8ef12742a25158542158b4a2a` |
| Probe-only first halt, 83,055,848,541,048,526 positions, 72,952 gaps | `a1851cd694bb94931c789259e662c0164cd631aeb65d9847e8f6108470629e9e` |
| Combined two terms, 91,908,375,724,568,081 positions, 6,756 gaps | `757c94f8b32ee49daf087b0c42baa42b859c4313fbde96a7580a1747f09fe78f` |
| Combined first halt, 97,033,797,067,880,033 positions, 72,951 gaps | `20be0a6bd4d53c16e37e1c846d4bb4a55f1f753fbcdb183711982012c1836b36` |

The 112 new records agreed with the grouped replay after replacing
the record label. Adding the probe 39 log to the mixed replay above
gave **2,016** logged returns across 57 probes. The 9,800 return
rows and 49 sets of call boundaries still matched byte for byte.
No grouped interval is credited as individually observed.

Use the same historical arrays as for [probe 38](#probe-38) and
the unchanged ordered stream after the first 49 probes. Retain the
probe-only stream for future restarts. The last command accounts for
the two historical zero words and restores without changing this stream.

```bash
set -euo pipefail
ulimit -c 0
cc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/check_div_gap" check_div_gap.c
nice -n 9 python3 -B check_div_gaps.py "$work/check_div_gap" \
  --later --first 29 --end 30 --jobs 7 > "$work/probe39.log"
python3 -B check_probe_resume.py "$work/inc29" "$work/probe39.log" \
  --first 29 --end 30 --save "$work/inc30"
python3 -B check_probe_resume.py "$work/inc28" "$work/probe"{38,39}.log \
  --first 28 --end 30 --save "$work/both30"
python3 -B check_probe_checkpoint.py "$ordered90" --first 28 --end 30 \
  --logs "$work/probe"{38,39}.log --save "$work/rebuilt30"
cmp "$work/inc30" "$work/both30"
cmp "$work/inc30" "$work/rebuilt30"
python3 -B check_live_dispatch.py --initial "${first[@]}" \
  --native "${later[@]}" "$work/probe"{38,39}.log --save "$work/mixed39.rows" > "$work/mixed39.log"
cmp "$work/grouped.rows" "$work/mixed39.rows"
tail -n +2 "$work/mixed39.log" | cmp - "$work/grouped.log"
python3 -B check_zero_union.py "$work/inc30" --checkpoint 30 --historical
```

### Tranche 98 focused checks

All **77 tests passed without skips**. The 44 phase tests took
172.657 seconds. The other 33 tests took 85.115 seconds and included
queue restarts, scalar counts, live returns and corrupted receipts.
The time-bound checker verified 94 size bindings and fields and
50 polynomial differences across 11,316 nonzero coefficients.
The shell syntax check passed.

To repeat, compile the [scalar library](#direct-signed-inspection-count)
and use the three native binaries, environment and
[44 phase tests](#tranche-97-verification-totals) from tranche 97.
After `ReceiptTests.test_wrong_consistent_unit_clock`, finish with
these commands in the report directory.

```bash
export HASSE_SCALAR_LIB="$work/scalar.so"
python3 -B -m unittest -v test_clock_lean test_clock_queue test_edge_scalar \
  test_live_returns check_zero_pair_tests check_zero_finish_tests
python3 -B check-time-bounds.py
bash -n check.sh
```

### Tranche 98 manuscript

The [source](preprints/hasse-vertex-cover-fpt/paper.tex) and
[PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) report the combined
physical coverage and distinguish the direct positive count from the
proved subtotal. The [proof map](lean/docs/hasse-vertex-cover-fpt.md)
links the all-input results, empty trace, one-edge calculations and
their different verification scopes.

Two separate cached Tectonic 0.17.0 builds with identical source,
`SOURCE_DATE_EPOCH=1797292800`, `--only-cached --untrusted --keep-logs`
produced byte-identical four-page PDFs. All 14 fonts were embedded.
The text extractions agreed. The rendered last page was inspected.
There were no TeX errors or layout warnings.

| File | SHA-256 |
| --- | --- |
| Final TeX | `f71644e97bb2c643197071eb5bbd7094c610500601314504d47c85f97860c6bb` |
| Final PDF | `a15725ddd41fd63dadfdb23feb8d39b61f98dc9edef44af4fff0193b7ee101bf` |

## Tranche 97 on bakkie

The initial fetch and clean checkout agreed at
`208db739ff58a4f60d070fc7a7c966420e43d834`. Both hosted builds
were queued. The draft stayed on the original PR branch.

### Probe 33

Job 24 used the [native checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
with 12 workers. It completed all 56 slices of the sample 8 subtraction
in 476.025 seconds, exit 0. The two inputs supplied 120,867,331,368 page
pairs, 560 further vector pairs and 8,607 further bit pairs, covering
990,145,178,718,623 new positions in
$[180913784506365653468287927860033,180913784506365654458433106578656)$.
Control is shared within each slice and entry states are calculated.
The rows matched the [grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
after substituting the record label. All 9,800 grouped returns had
the same digest as in tranche 96. Grouped replay adds no observations.

The [job 25 checkpoint](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
uses the original prefix boundary for compatibility. Its two stops
matched a [reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py)
from the original ordered stream with the historical observations
identified by their published digests. The full streams were byte
identical, including the 10,020 remaining compressed interiors with
46,807 ordered runs. The 955 sample gaps comprise 588 padding gaps,
245 between windows and 122 later probe interiors. The final division
retains 12 padding gaps and five between windows.

| Job 24 evidence | SHA-256 |
| --- | --- |
| Native rows | `ac3ec77466abcb0fa34e7ec03a08c2405690ee2b20c5aaafa00cb9df98beda6e` |
| Two terms, 69,485,179,812,696,696 positions, 6,762 gaps | `311c529af85c9d006c1da4707ad6cc127fcb96c8801100ed3862108e225de7c5` |
| First halt, 74,610,601,156,008,648 positions, 72,957 gaps | `a4ce327f953e9e7295cbcbe63cef9d13c610a15a3330fee578bae7e87858ce8f` |

To reproduce, use the [dispatch commands](#reproducing-the-dispatch-check)
with the job 24 input stream, `--first 24 --end 25` and the single new log.
The next sample probe is 34, job 25.

### The first zero word

The [clock proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchZero.lean)
places the test and push for every successful pair in the compiled
header-to-halt transcript, even for arbitrary unused branch code.
The [continuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchRestore.lean)
locates both restores, the second word, all four empty tests, the pop
and the following true push. See the [cut table](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-first-gap-outside-division)
for the half-open intervals.

The [native pair run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_pairs.c)
continued the earlier scalar observations at clock 10,774,942,793,723,948.
The 2,119 ordered slices took 2,067.298 seconds with eight workers and
returned code 0. Each lane reads one source mark and writes and reads
back one zero. There were 284,376,498,391 full pages of 8,192 pairs,
six further vectors of 256 and 151 final pairs. The first register was
empty after all 2,329,612,274,820,759 pairs. Both destinations had
height 2,329,680,994,297,496. The empty test is the next action.

The [pair check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_pairs.py)
compared the two ordered indices at job 25 and advanced the first
uncovered clock to 15,434,167,343,365,466. This adds **4,659,224,549,641,518**
positions, shortening one gap. The following figures count this prefix
once and exclude the later restores and second word.

| Job 25 with the first word | SHA-256 |
| --- | --- |
| Native rows | `f2c8e1300133b2e28e7625abd07231d69fee1365add95a55267f6b8db81a25d6` |
| Two terms, 74,144,404,362,338,214 positions, 6,762 gaps | `5d76d78178b66a8fdfea428843b924e30625cac32f8f595f68877dfca7aff90b` |
| First halt, 79,269,825,705,650,166 positions, 72,957 gaps | `bba5d5c5fcb57a7c53f89a0703c0e3721a749d4466c9c7c01bb86fcd315129ec` |

Run in the report directory with the unchanged probe-only stream
`inc25` in a private directory. Use a fresh output filename. For an
interrupted run retain the log, supply it with `--after-prefix` and
append the new rows before auditing.

```bash
set -euo pipefail
ulimit -c 0
cc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/check_zero_pairs" check_zero_pairs.c
nice -n 8 python3 -B check_zero_pairs.py run "$work/check_zero_pairs" \
  --jobs 8 --pairs 2329612274820759 > "$work/zero.log"
python3 -B check_zero_pairs.py audit "$work/inc25" "$work/zero.log" \
  --checkpoint 25 --pairs 2329612274820759
```

### The last degree-six job

[The independent computation](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-degree-six-job-in-batch-252)
uses the polynomial of batch 252. The [block](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeBlock252.lean)
starts from seven differences and packs 16,384 fields of 213 bits
each. Fifteen slices contain 3,784,704 values apiece. The sixteenth
contains 3,784,707. The [sum proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeValue252.lean)
covers the clipped partition and proves that every field is in range.
The [kernel comparisons](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRange252.lean)
recover all sixteen full naturals. The first is 338,979,995. Their
sum is **6,150,368,727**. The block, sum proof and remaining comparisons
compiled separately in 13, 13 and 105 seconds, respectively, measured
from the build queue at one-second resolution. The Python source test
also compared the exact job, coefficient list, packed word and every
individual slice with group 63 of the generated certificates.

### Tranche 97 Lean checks

All compiler commands on bakkie, including the version query, used
Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with
`-M49152 -j2 --trust=0 -DwarningAsError=true`. The nine package
revisions matched the manifest. A single import graph used a fresh
object directory and private per-module logs. To advance new branches
while rebuilding unchanged imports it also had access to the 357
tranche 96 objects, after checking each source hash, compiler flags
and successful log. Each rebuilt predecessor object had to match the
previous SHA-256. Pilot files that passed in private scratch were
copied byte for byte to the report. The source and log checks reject
`sorry`, `admit`, `native_decide`, warnings, errors and unexpected
axioms. Unsuccessful attempts do not count as receipts.

The [dispatch driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_lean.py)
includes the actual imports of the two new word proofs and requests
all 19 new public theorems. The compiled driver found 11,461 stored
entries, 11,442 declarations and 7,127 theorem entries in 224 modules.
It counted 11,360 replay-eligible entries and identified 82 recursive
companions. Its 123 named reports and declaration union used only
`propext`, `Classical.choice` and `Quot.sound`. All four boundaries
of each sample and all 9,800 predicted returns at the 196 probes
matched independent Python calculations and the grouped run.
The eligibility counts describe a scan, without claiming a separate
replay of all those kernel declarations.

| Dispatch evidence | SHA-256 |
| --- | --- |
| Generated driver | `538df352f1d037567c6871dfd8518631ad5b3de8143aca29988965253d6e8e24` |
| Lean output | `8c48793c6d631cde07f6016437f76feef3964f8ebff9576e13b868f470154947` |
| Return rows only | `f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2` |

Reproduce with the [dispatch commands](#reproducing-the-dispatch-check)
at this revision. Using the same compiler flags and search path, also
compile the following short driver as `Subtotal.lean` after importing
the [three job files](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeBlock252.lean)
and their dependencies in build order. All four axiom reports gave
exactly the standard three. The source and output hashes were
`c958333bd32df928c3c79eef841e407993c5d51e087442fa82f6616f99957f4d`
and `60cede7491fa0381667897ad70b65c1501435ff66a9550f6051c79b8b3da747d`.

```lean
import HasseEdgeRange252
import HasseEdgeValue252

namespace HasseCounting.Stack.Minor.Tails.Block252

theorem subtotal :
    (∑ i ∈ Finset.range 60555267, bits i) = 6150368727 :=
  (sum_eq 16).symm.trans total

#print axioms first
#print axioms total
#print axioms sum_eq
#print axioms subtotal
end HasseCounting.Stack.Minor.Tails.Block252
```

The [scoped declaration driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_lean.py)
with roots `HasseEdgeRange252 HasseEdgeValue252` reported 329 modules,
13,712 stored entries, 13,694 declarations and 8,446 theorem entries.
There were 13,611 replay-eligible entries and 83 recursive companions.
All 2,796 requested axiom reports matched. The union over declarations
was again exactly the three standard axioms. The driver binds the
ordered input names and their source hashes to its completion marker.

| Degree-six audit | SHA-256 |
| --- | --- |
| Generated driver | `fd9a0fbed3f435b06d4250c0af7ba6b625ad52908cb121e96ee71528f02b3208` |
| Lean output | `7fd9d9f6c56f205657b5da4c471ed6501d6ebf9e6a8ba14e8b4c9672d9d29eb3` |
| Driver body and ordered inputs | `e152ac0953ca274b688977b0aa6a0381900d52ad91f34492a83adc2429c8a9eb` |

In the report directory, set the object path and compiler flags as in
the dispatch commands. Compile the files in `paths` in order, reusing
only objects already built from the same sources in this run.

```bash
roots=(HasseEdgeRange252 HasseEdgeValue252)
python3 -B check_clock_lean.py "${roots[@]}" --order > "$work/paths"
python3 -B check_clock_lean.py "${roots[@]}" --driver > "$work/BlockAudit.lean"
# After the listed modules are built
lean -M49152 -j2 --trust=0 -DwarningAsError=true --root="$work" \
  "$work/BlockAudit.lean" > "$work/BlockAudit.out" 2>&1
python3 -B check_clock_lean.py "${roots[@]}" --check "$work/BlockAudit.out"
```

### Combined scope on bakkie

The [clock driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_lean.py)
also checked the union of 28 import trees, including the two scopes
above, the earlier counting machines, the sharpness proof, and new
arithmetic, order, mask, minor and packing proofs. The **469** distinct
modules comprise 112 additional modules and the 357 from tranche 96.
At selection time 235 had fresh successful builds here, including 123
rebuilt from that prior set. The remaining 234 had matched predecessor
receipts. Rebuilding continued in the same graph. This is a scoped
declaration audit with a fresh driver. It does not certify every
report module.

The combined run returned 17,307 stored entries, 17,273 declarations,
10,836 theorem entries, 17,137 replay-eligible entries and 136 recursive
companions. All 3,261 named checks matched. The axiom union was exactly
`Classical.choice`, `Quot.sound`, `propext`. For reproduction use the
same three commands as for the degree-six audit, replacing `BlockAudit`
with `ClockAudit` and using the following root order.

```bash
roots=(
  AuxiliaryLift
  BinaryTreeProductionSize
  CoMoMExactLoop
  ExactBumpScore
  HasseCommonTime
  HasseDispatchPaired
  HasseDispatchRestore
  HasseDrainHalt
  HasseEdgeChildren
  HasseEdgeClock
  HasseEdgeFixed
  HasseEdgeNonsingular
  HasseEdgeOutputs
  HasseEdgePairDepth
  HasseEdgePivotData
  HasseEdgeRange252
  HasseEdgeReject
  HasseEdgeSigns
  HasseEdgeValue252
  HasseEdgeWeights
  HasseProbePrefix
  HasseSuffixCover
  JumpMoments
  ModularJumpExchange
  ModularMarkerOrder
  ModularPrefix
  ModularRankPolynomial
  VertexCoverGap
)
```

| Combined scope | SHA-256 |
| --- | --- |
| Generated driver | `45e8e9c3813710268d8a4eac3d662db6a2bc2b2ed28e8b70919b408799b862b4` |
| Lean output | `a61f95b5d6760cbb35787b0af95e52743f12fe11ccf38ff7a04e3376202b9fed` |
| Driver body and ordered inputs | `46e25b615fe89a3fa5f2408c7f2b8500395b8cef9dc5d4fb38d48a7cb50ff08e` |

### Probe 34

Job 25 continued at the next probe of sample 8. With eight workers,
the 56 native slices returned code 0 in 886.820 seconds. They added
1,572,565,427,292,996 positions over
$[186341198041556623058358479730049,186341198041556624630923907023045)$.
The two inputs used 191,963,553,096 full page pairs, 1,288 further
vector pairs and 836 bit pairs. The results agreed with the grouped
run and the Lean records after changing the record label. Two
incremental routes, from jobs 24 and 25, matched the reconstruction
from the original stream byte for byte. The full complement retains
10,019 interiors in 46,806 ordered runs. There are 954 sample gaps,
121 of them later probe interiors. The 17 final gaps are unchanged.

| Job 26 probe-only restart | SHA-256 |
| --- | --- |
| Native rows | `72035c2f53b9eb758d71d3e6e7cae53a545ef00062624cc87d30a75f1b028b5b` |
| Two terms, 71,057,745,239,989,692 positions, 6,761 gaps | `3959957ca12e820a7ba46ba02e86037f6ecc4cc3f8ed1dbb75b380acf6883ba0` |
| First halt, 76,183,166,583,301,644 positions, 72,956 gaps | `11d52ae3c1731c05fe61fbd6f9af460effa8dfdc776a80f35cbdc8eebd530343` |

Use the same [dispatch commands](#reproducing-the-dispatch-check) with
`--first 25 --end 26` and `--jobs 8` for this native job. The restart
excludes both zero words so that the two lines of work can advance
independently.

### Closing the first outside gap

The [continuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_finish.py)
began on the first empty test. With ten workers, its 3,185 rows took
2,728.468 seconds, exit 0. For **each** of the two restores and the
second word it checked 2,329,680,994,297,496 units, made up of
284,384,886,999 full pages, six further vectors and 152 final units.
A restore unit reads a unary mark. A pair unit reads one mark, transfers
it and checks a zero write, accounting for two actions. The four empty
tests and the drop were executed literally. The continuation accounts
for 9,318,723,977,189,989 positions.

Together with the first word, this covers the adjacent intervals
$[10774942793723948,15434167343365466)$ and
$[15434167343365466,24752891320555455)$, **13,977,948,526,831,507**
new positions. The [union check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_union.py)
matched the whole original first row to the ordered transcript at
both stopping points. It checked the next true push (word 9), removed
exactly one gap and left the next interval
$[24752891320555456,36401296292042942)$ untouched. The push was already
observed. Each run uses calculated states and shares control within
a slice. No single process executed every transition up to this clock.

| Job 25 with both words and restores | SHA-256 |
| --- | --- |
| Native continuation | `848daf266e16def871a52139acd71cae1b6a2e38952a9c8794180ffa13b10210` |
| Two terms, 83,463,128,339,528,203 positions, 6,761 gaps | `44f00059db9d3c7c575e57bdf5ac1f3acd5b7c43226f5d88e4f9d2e54c3399c9` |
| First halt, 88,588,549,682,840,155 positions, 72,956 gaps | `f19a1a47c22b92741848bee3fd56eac5d36e06df30509d77fa379e274a9af214` |

Use the [first-word commands](#the-first-zero-word) and continue
as follows. The last command assumes the two historical native
executions. It reconstructs the predicted row digests at the original
slice sizes and verifies the accounting independently of access to the
two native logs. Both modes returned the same counts, bounds and hashes.
The historical command alone gives no new evidence of execution.

```bash
cc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/check_zero_restore" check_zero_restore.c
nice -n 10 python3 -B check_zero_finish.py run "$work/check_zero_restore" \
  "$work/check_zero_pairs" --jobs 10 > "$work/finish.log"
python3 -B check_zero_union.py "$work/inc25" "$work/zero.log" "$work/finish.log" --checkpoint 25
python3 -B check_zero_union.py "$work/inc25" --checkpoint 25 --historical
```

Keep the numbered probe-only streams unchanged. For each later
published restart `N`, apply the same union to `incN` with
`--checkpoint N`. Applying it to a stream already missing the first
row fails the ordering and digest checks.

For the job 26 restart, both complete native logs gave the following
two stops.

| Job 26 with both words and restores | SHA-256 |
| --- | --- |
| Two terms, 85,035,693,766,821,199 positions, 6,760 gaps | `b7ba52c5584c3f194fd835300d68d1b4892f783d8cb71f9c64d9e2c579dc4611` |
| First halt, 90,161,115,110,133,151 positions, 72,955 gaps | `d791c73237fa7312a192a677e36ea1475df0c40ced17f9da4f47c1774cc0f4b1` |

### Probe 35 and the combined restart

Job 26 completed the three later interiors of sample 8. Its 56 slices
returned code 0 in 762.753 seconds with eight workers. They checked
263,059,774,880 page pairs, 168 more vector pairs and 7,401 bit pairs,
adding 2,154,985,675,867,369 positions in
$[191768611576747592648429031600065,191768611576747594803414707467434)$.
All 168 native division rows for probes 33 through 35 agreed with the compiled
predictions and the grouped replay after substituting the record label.
Together they add 4,717,696,281,878,988 distinct positions before the
outside gap is included.

The updates from job 24 and job 26 and the independent reconstruction
from the original intervals matched byte for byte. The 953 sample
gaps contain 588 padding gaps, 245 between windows and 120 later probe
interiors. The final division still contains 12 padding gaps and five
between windows. The native pair and continuation logs and their
historical reconstruction gave identical combined results.

| Job 27 evidence | SHA-256 |
| --- | --- |
| Native probe 35 rows | `3ab014c47e46ab71ce162b54982b6b5dd6bcab9b74c5dae073b8155690410d2f` |
| Probe-only two terms, 73,212,730,915,857,061 positions, 6,760 gaps | `5e46a8773b14a0697cc7d69fe0e58cfc2ddae09b19c75321aae7f3d20efad396` |
| Probe-only first halt, 78,338,152,259,169,013 positions, 72,955 gaps | `0fcc30df42677a50ed8561bc9286d8ad480e959d64da7d7391427929a0c3f225` |
| Combined two terms, 87,190,679,442,688,568 positions, 6,759 gaps | `377120635303f03566d3d51f1dd044d364914834e80716b182df46f7b5b0e9ec` |
| Combined first halt, 92,316,100,786,000,520 positions, 72,954 gaps | `1c605751d5e1437185316a23ba345edade7c440562b4b23277579d195b26f60c` |

To reproduce probe 35 use `--first 26 --end 27 --jobs 8`.
The probe-only result `inc27` is the starting stream for probe 37.
No grouped row is counted as an individually checked position.

### Probe 37

Job 27 checked the first later interior of sample 9, covering
$[202623438647129531828570135340097,202623438647129532818715314058895)$.
Its 56 slices ran with ten workers in 246.075 seconds, exit 0.
There were 120,867,331,368 full page pairs, 560 further vector pairs and
8,782 bit pairs. These add **990,145,178,718,798** positions.
The native rows matched the grouped replay and Lean predictions
after changing only the record label. Across four probes the increase
was **5,707,841,460,597,786**, or **19,685,789,987,429,293** including
the outside gap.

Incremental updates from jobs 24 and 27 and a reconstruction from
the original ordered intervals gave identical streams. Applying the
outside run to the new probe-only restart with both logs or with the
historical reconstruction gave the same two unions. The 952 sample
gaps comprise 588 padding intervals, 245 between windows and 119 later
probe interiors. There are still 17 gaps in the final division.

| Job 28 evidence | SHA-256 |
| --- | --- |
| Native probe 37 rows | `227c2d0902212f9e74954d6fe351ee8a3a09a33624cdc6cb222c47bec8ce0ae4` |
| Probe-only two terms, 74,202,876,094,575,859 positions, 6,759 gaps | `c5436f82bfa565bafeadb18d9de952369da689e36e74120497074e38de06e97d` |
| Probe-only first halt, 79,328,297,437,887,811 positions, 72,954 gaps | `c39bb87f6809aaac795602378ffd711c0ff0fd5983d4890b055e66a267345e89` |
| Combined two terms, 88,180,824,621,407,366 positions, 6,758 gaps | `2a67c079eaf94bd8fa19ac1b0c62f20d9c1b1e952db93f003635c1d21fbe719c` |
| Combined first halt, 93,306,245,964,719,318 positions, 72,953 gaps | `bac42f18d49279660eab655c0510ded7013494ddb4dab7e5c94c5e2c5e771049` |

The last job used `--first 27 --end 28 --jobs 10`. For probe 38 start
with `inc28` and `--first 28 --end 29`. Compare the probe-only result
with the independent reconstruction before recording its two digests
in `BASES`. Apply the [outside run](#closing-the-first-outside-gap)
once to this probe-only stream to obtain the cumulative counts.

### Three-label threshold

The [unit calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeUnit.lean)
checks $5688W^2+206049W+839536$ at all four actual pair widths. For
three labels it supplies the full recursive charge at each of the
60,555,267 retained points. For four through six labels it supplies
the unit part. The [controller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeController.lean)
costs 4,810, 9,323, 18,074 and 34,024 ticks, respectively.
The [root sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReduction.lean)
keeps the two exceptional points explicit. Its general budget theorem
requires the grid and point equalities in `EdgePrices`.

The [three-label proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeThree.lean)
discharges both equalities with the actual inspection sum $I$ left
in the clock. The paired budget is `threeFixed` plus $I$. The adaptive
budget is eleven larger. Each of 65,536 masks at each of 60,555,268
points visits at most seven words. A word costs at most $W+3$ at grid
width parameter $W$, so $I\le18{,}504{,}402{,}695{,}640{,}517{,}705{,}728$.
Lean proves the paired threshold exceeds $2^{2471}$ and even the
adaptive threshold is at most $2^{2472}$. This determines the first
successful power of two for both machines without a sign census or
a numerical value for $I$.

Use the [degree-six audit commands](#tranche-97-lean-checks) with
`roots=(HasseEdgeThree)` and driver name `ThreeAudit`. The 366-module
scope includes `HasseEdgeUnit`. Lean reported 14,576 stored entries,
14,554 declarations, 9,145 theorem entries, 14,476 replay-eligible
entries and 78 recursive companions. All 2,928 named reports matched.
The declaration union contained only `Classical.choice`, `Quot.sound`
and `propext`. An earlier run rooted at `HasseEdgeUnit` matched 2,892
reports in 355 modules with the same union. These scopes overlap
the 469-module audit.

| Three-label audit | SHA-256 |
| --- | --- |
| Driver | `75781bf59c3e26260b26bb276f40baec5a5720aad7f6be6604d45582d0d2b7c0` |
| Lean output | `67a2c330223ca96b5f1923862fd537e749427aecc536802c469457d2365ecd65` |
| Driver body and ordered inputs | `b5c3fd8383ad92b415091b2ac6f1b409202d2f7763657b962c1b6e79807c052d` |

### Tranche 97 manuscript

The [source](preprints/hasse-vertex-cover-fpt/paper.tex) and
[PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) report the initial
word proofs, physical coverage through job 28 with both words and
restores, the three-label threshold and the one-edge subtotal.
The complete bit sum remains open.
Two clean private builds with cached Tectonic 0.17.0, `--only-cached
--untrusted` and `SOURCE_DATE_EPOCH=1797292800` gave identical four-page
PDFs. All 14 fonts were embedded. The extracted figures and the rendered
last page were checked. Fontconfig warned about host family rules.
TeX reported no errors or layout warnings.

| File | SHA-256 |
| --- | --- |
| TeX | `d77d2f88d8bef16b8662c694f16fdb20f0170e8dbbdc9cda0b98402e1c15dea3` |
| PDF | `680c7d4eba9b66ea5f994007a037ee0dfe5b71b069956c8f1c91159bfca35ffe` |

### Tranche 97 verification totals

The [route calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRoute.lean)
first hit deep recursion in the kernel. Exchanging the two closing
charges with the subcalls still symbolic removed that reduction.
The revised proof and the [recurrence](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRecurrence.lean)
passed. The driver rooted at `HasseEdgeRecurrence` matched 2,895 axiom
reports in 358 modules. The [machine equation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeEquations.lean)
identifies the sparse determinant for even row and column reorderings.
The [level sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeLevels.lean)
reduces all advances to the first charge and the common difference.
Together those two roots gave 2,916 matched reports across 367 modules.
Both declaration unions used only the three standard axioms.

After a queue run exited with status 143, the same graph resumed
from successful logs, with no concurrent second build. The final
combined driver waited for **488 fresh module builds**. This includes
all 357 from tranche 96, rebuilt with byte-identical objects, and 131
more. All 71 changed or added report modules are in the scope. The
earlier overlapping 469-module and three-label checks had covered
475 modules, 369 then fresh and 106 then using prior receipts.

The combined driver checked **3,292 distinct named reports** and found
exactly `Classical.choice`, `Quot.sound` and `propext` across declarations.
There were 17,580 stored entries, 17,537 declarations, 11,052 theorem
entries, 17,400 replay-eligible entries and 137 recursive companions.
The driver was regenerated from the final sources and its output
checked again. Use the [degree-six audit commands](#tranche-97-lean-checks)
with driver name `FullerAudit` and these roots in order.

```bash
roots=(
  AuxiliaryLift
  BinaryTreeProductionSize
  BoundedFibreDegree
  CartierDigitArithmetic
  CayleyCarry
  ClockBinomial
  CoMoMExactLoop
  ExactBumpScore
  ExtensionFibre
  FacetDeficit
  HasseCommonTime
  HasseDispatchPaired
  HasseDispatchRestore
  HasseDrainHalt
  HasseEdgeEquations
  HasseEdgeLevels
  HasseEdgeOutputs
  HasseEdgePairDepth
  HasseEdgePivotData
  HasseEdgeRange252
  HasseEdgeThree
  HasseEdgeValue252
  HasseEdgeWeights
  HasseProbePrefix
  HasseSuffixCover
  JumpMoments
  ModularJumpExchange
  ModularMarkerOrder
  ModularPrefix
  ModularRankPolynomial
  VertexCoverGap
)
```

| Final combined check | SHA-256 |
| --- | --- |
| Sorted module names, one per line with final LF | `825999611da4be8b045ae84dfc64d1285ad9a9557379aa912d231ba9d5bc822d` |
| Generated driver | `3c803cda66a83f508b7fe4aa7b6e49a9e542e387b608128276c455c9b1a7d5dc` |
| Lean output | `93ced3a76e57de7dd3a2107614fcc9aa3e5f12b86d38e7814a2ca67e379e1bf0` |
| Driver body and ordered inputs | `475fb1579f4cda2fd79fef195698f57394771122ab73cdb6c8fb85370d6f5ba0` |

A separate `HasseEdgeDrainBounds` experiment had no successful
receipt at cutoff. The trial source was set aside in private scratch
and the PR keeps the original file. No result from that run is used.

The static plan passed for 896 report modules and three drivers,
with 4,343 distinct axiom requests, including 1,769 public sample
proofs. **The complete audit remains open.** The global driver has
only the static check in this run. The complete one-edge bit total
and continuous physical replay through halt remain open too.

All **59** focused Python tests passed without skips. The 44 phase
tests took 58.175 seconds and the other 15 took 10.062 seconds.
The time-bound checker verified 94 size bindings and fields and
50 polynomial differences. The shell syntax check passed. To repeat
from the report directory with the three native binaries in `$work`,
run the following in Bash.

```bash
set -euo pipefail
ulimit -c 0
export TMPDIR="$work" HASSE_DIV_EXE="$work/check_div_gap"
export HASSE_ZERO_PAIRS_EXE="$work/check_zero_pairs"
export HASSE_RESTORE_EXE="$work/check_zero_restore"
python3 -B check_verify_phases.py -v InputTests.test_source_scope_and_membership \
  ReceiptTests.test_{affine_grid_sums,div_bits,div_receipts} \
  ReceiptTests.test_{edge_advance_prices,edge_advance_samples,edge_components} \
  ReceiptTests.test_{edge_pivot_certificate,edge_tail_batches,edge_visit_batches} \
  ReceiptTests.test_{final_cuts,final_order,final_probes} \
  ReceiptTests.test_{final_reconciliation,gap_borders,geometric_initializer_and_clipping} \
  ReceiptTests.test_{grid_increments,grid_valuation,large_edge_masks} \
  ReceiptTests.test_{live_dispatch,live_div_gaps,native_prefix} \
  ReceiptTests.test_{paired_executable,paired_production,paired_targets} \
  ReceiptTests.test_{parallel_bit_counts,positive_certificate_sources,probe_advance} \
  ReceiptTests.test_{probe_batches,probe_checkpoint,probe_cuts} \
  ReceiptTests.test_{probe_inverse,probe_lean,probe_progression} \
  ReceiptTests.test_{probe_resume,probe_schedule_cli,published_probe_counts} \
  ReceiptTests.test_{resume_logs,resume_tapes,sample_two_restart} \
  ReceiptTests.test_{short_solves,signed_clipped_valuations,slice_encoding} \
  ReceiptTests.test_wrong_consistent_unit_clock
python3 -B -m unittest -v test_clock_lean check_zero_pair_tests check_zero_finish_tests
python3 -B check-time-bounds.py
bash -n check.sh
```

## Tranche 96 empty paired execution

On bakkie the fetched draft head matched the clean
checkout at `2620d639cffedfe730d84c374e8012556c75e0ac`. Both hosted
checks were queued. The following exact execution concerns the original
paired controller and the single input `[false]` encoding the empty
poset. The [all-input bounds](#all-input-machine-checks) were verified separately.

### What the trace proves

At `40308af5e` the [controller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchPlacement.lean)
fixes the body, framing and compilation path to the evaluation call.
Only the code after a failed empty-core test is a parameter. The
[proof map](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-empty-input-from-header-to-halt)
lists the clocks from header through readout. At `eaec981b6` the
[short traces](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchEnds.lean)
account for 63 steps to interpolation and 94 from its return.
The [grid](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchFilter.lean)
takes 758,147 steps including both determinant tests at every point.
The table from the compiled evaluation call contains all 49 records
in order. [Reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchReconstruct.lean)
uses the constant-one interpolation identity and the positive-result
clock. Reconstruction and readout together take
53,742,248,825,462,111,908,385,802,131,601,414 transitions.

At `e710729ac` the [composed proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchHalt.lean)
starts with the empty encoding and needs no placement, grid, continuation
or intermediate state as a premise. The sparse interpreter accepts the
one-bit output exactly for budgets at least
54,806,021,878,359,603,266,699,481,585,837,885. The unbounded walk
has a proof of termination which Lean erases. At run time the loop
stops on the program counter alone. It calls its observer on every
successive pair, including the last step. Pausing at any clock
through halt and resuming from those sparse cells preserves the
entire result, including the order of the cells.

At `03fd9ddb7` the [paired specialization](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchPaired.lean)
fills the unused branch with the census packer, initialization, root
count, active recursive solver and release. Both code and site equal
the production definitions by reflexivity. The TM2 output is one and
all other stacks are empty. Every observer, including one sensitive
to order, sees the same result as iterating the compiled transition.
For each of the 196 probes $p$ and every
$0\le j\le \mathrm{hi}(p)-\mathrm{lo}(p)$, the full configuration
appears **if and only if** the scan budget is $\mathrm{lo}(p)+j$.
For strict inequality the next configuration and action word 793
occur there in the same chronological transcript.

These are statements proved about the individual-step loop. We did
not run all its iterations physically or materialize that transcript.
The [grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
again returned one at precisely this clock. Its 49 sets of boundaries
and all 9,800 probe returns matched the Lean output byte for byte.
The returned rows also matched tranche 95, with SHA-256
`f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2`.
Neither the proof nor the grouped replay increases individual coverage.

### Scoped Lean checks

The [probe driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_lean.py)
uses `HasseDispatchHalt`, `HasseStepIndex`, `HasseDispatchLater` and
`HasseProbePrefix`. Lean 4.35.0 ran with
`-M49152 -j2 --trust=0 -DwarningAsError=true` in a single serial queue.
All nine package revisions matched the manifest. We checked the
source digests against successful compiler logs and scanned the
sources for `sorry`, `admit` and `native_decide` with no matches.

**VERIFIED within this scope.** All 222 modules have fresh build
logs on bakkie. We first compiled nine additional modules against
the 213 dependency objects from tranche 95 after checking the source
hashes. The same serial queue rebuilt all 213 dependencies from
source into an empty directory. Every object was byte-identical to
the one used for the new proofs. Several compiler shells exited with
status 143. We resumed at the incomplete module, checking source
digests and successful logs before counting any result. The two
drivers below also compiled afresh. The output digests exclude
compiler command lines and exit status markers.

The combined audit counts 222 modules, 11,377 stored entries,
11,358 declarations and 7,076 theorem entries. All 104 requested
axiom reports matched. The combined union contains only `propext`,
`Classical.choice` and `Quot.sound`. The 11,276 declarations eligible
for a separate kernel replay and 82 recursive companions exhaust
the inventory. No separate replay was run.

The [executable driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_executable.py)
imports a 198-module subset. It emits 161 verbatim definitions from
63 further production files in dependency order, then the complete
body of `HasseDispatchPaired` after the imports. All ten named axiom
reports used only the same three axioms. This driver checks the
selected declarations in a single environment. Its result alone
does not verify the omitted proofs or the complete production imports.

| File | SHA-256 |
| --- | --- |
| Scoped Lean driver | `668ef03e7b9ec31c1d125d44165522e6ec7e9cb2f657435dec799b021dc06c0c` |
| Scoped Lean output | `f2ed52b04807ab4177c0ec7f0c12c1d7a4b654930706766df8a1f67d26c7142c` |
| Paired executable driver | `2402c58c63593c93e156de9df250b165302b403e281ffd0473ef3ccaf25fa877` |
| Paired executable output | `c79d94d1cd4d00fcc12e76ac9ea4d19d83f7db19108ed679a5da19bf8df9317d` |

To reproduce, run `python3 -B check_probe_lean.py --order` in the
report directory and build the listed sources in order. Use the
pinned Lean, manifest dependencies and flags above throughout. Run
each driver script with `--driver`, compile the generated file and
pass its Lean output to the same script with `--check LOG`. The
digests above use Lean output alone, without shell commands or exit
status lines. The native log check is separate.

### All-input machine checks

**VERIFIED on bakkie.** The source at `c5de0ceae5f64b3755c068f9c63797cc5447a44d`
passes the following three overlapping Lean checks. They use 333
distinct report modules. Including the [probe check](#scoped-lean-checks)
gives 357. The executable-only test is no longer needed to establish
the connection to the production definitions.

* **Headline.** The existing five-root driver in
  [check-machine.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  checked 12 types. They cover `countingFPT`, `finiteCountingFPT`,
  `countingTime_four`, `pairedCountingTime`, `adaptiveCountingTime`,
  `adaptiveCountingFPT`, both raw machine bounds and both primitive
  recursion proofs, `commonTime` and `commonCountingFPT`.
  For either [fixed machine](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCommonTime.lean)
  every stack alphabet is equivalent to `Bool`. On every valid input
  of length $L=n^2+n+1$, the output agrees with `Exec.countBits`
  within $2\,\mathrm{adaptiveFactor}(k)(L+1)^4$ transitions for
  **every** upper bound $k$ on the Hasse vertex-cover number.
  No parameter, cover or proof is supplied to the machine.
* **Production.** Importing [HasseDispatchPaired](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchPaired.lean)
  brings in the actual positive solver, framed controller and
  interpolation site. `pairedTrace` and `adaptiveTrace` give runs
  for every input. The exact halt clock and continuous observer in
  `EmptyPaired` concern the empty input. The dispatch bounds also
  cover the empty-core and full-core shortcuts.
* **Degree.** [The clock comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProperClock.lean)
  gives the exact extra $q(3h+5)$ transitions for $0<h<n$, where
  $q$ counts compatible core orders. [The degree proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineDegree.lean)
  gives `MachineTime M d ↔ 4 ≤ d` for each of the two machines.
  The obstruction already occurs at $k=1$ on one edge with isolated
  labels. It uses a lower bound, independent of the still unchecked
  exact bit totals for that family. Other counting algorithms may
  have smaller exponents.

The build exposed problems in previously written modules. In particular
we kept the per-offset and per-slot charges inside their finite sums,
supplied the missing dot-input import, made the shift index depend only
on its counter bound and proved the operand degree by composing cost
certificates before substituting the concrete time functions.
The size checker now reads the value of the certificate carrying
that degree proof. The original target statement is unchanged.

| Check | Modules | Stored entries | Declarations | Theorems | Named axiom reports | Eligible for replay | Recursive companions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Headline | 265 | 12,268 | 12,251 | 7,482 | 12 | 12,197 | 54 |
| Production | 322 | 13,783 | 13,763 | 8,480 | 742 | 13,688 | 75 |
| Degree | 283 | 12,641 | 12,623 | 7,714 | 685 | 12,562 | 61 |

All three used the serial build and flags above. Each module has a
fresh successful compiler log matching its source digest, with zero
occurrences of `sorry`, `admit` or `native_decide` in the checked
sources. Each driver compiled with zero errors or warnings. Its
combined axiom union was exactly `propext`, `Classical.choice` and
`Quot.sound`. The last two drivers also requested `#print axioms`
for every public named sample theorem in their respective imports.
The counts of replay-eligible declarations do not indicate a separate
`leanchecker` run. The remaining report modules and the full simulation
suites were outside this check.

| Check | SHA-256 of generated source | SHA-256 of compiler output |
| --- | --- | --- |
| Headline | `d42bfee1cb763fb89b957609e51f9e68205b16dab20416fbd66ea3c330dc9108` | `e6a1fa65ff4e5ae9e94d3e80328dac3f9494cfbe58a634e964c551516279ae56` |
| Production | `4ec209b72bebc74c6adf94f8873bffd6040d610280cbc4e73480406e391ca39a` | `8a921e2c25d05d5dc5aecd9e2d7999f7b5e5eca25b4c58f872c9830bd9cca1d8` |
| Degree | `29a99a3ab48e337ff9957ce936a55c0fe5d5b1f4062a47ab445df0e3fa8b9b1a` | `48ffd49b9de8fe4868557d4f7e29bdb79160b212e53783b16c4cd47e39bb3c45` |

To reproduce with [check_paired_executable.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_executable.py)
at `aa98a079f` or later, select `--headline`, `--production` or
`--degree`. Use the same selection with `--order` to list the sources,
`--driver` to emit the audit and `--check LOG` to validate the raw
compiler output. Build the sources in the listed order into a fresh
object directory, reusing shared dependencies across selections.
Use the pinned dependencies and `-M49152 -j2 --trust=0 -DwarningAsError=true`
for every Lean invocation, including the generated drivers.

### Tranche 96 native probes

Starting from the published job 18 checkpoint, native jobs 18 through 23
read both sources at 9,435,392,563,756,344 distinct new positions, using
1,151,781,318,688 page pairs, 4,032 additional vector pairs and
32,056 further bit pairs. The tests start from calculated states
and share control within each slice. The 336 returned rows agreed
with the fresh grouped replay and Lean predictions after changing
the record label. Their concatenated SHA-256, with the native
`Division` label and line feeds, was
`c1d616505d8e4d7e32e5105bdb270c9dc1870278e96694d3aaab50f15e12a3ed`.

The two-term stream covers 68,495,034,633,978,073 positions with 6,763 gaps.
Through first halt, 73,620,455,977,290,025 positions have individual checks and
72,958 gaps remain. These gaps include 956 in the sample
divisions, with 588 padding gaps, 245 between windows and 123 later
probe interiors. The final division still has 12 padding gaps and
five between windows. A physical replay of every individual step remains open.

At each new checkpoint we reconstructed both stops from the original
ordered stream, with the previous observations identified by their
published digests. Both streams agreed byte for byte with the
incremental check from job 18. The immediately preceding restart also gave identical bytes.
At job 24 the full stream has 71,730,216 bytes, including the
3,330,803 bytes for two terms. It retains 10,021 compressed
interiors with 46,808 ordered runs. Continue at probe 33 in
sample 8 with `--first 24 --end 25`.

#### Probe 25

Job 18 checked the subtraction in sample 6. All 56 native slices
passed in 604.464 seconds. The interval
$[137494476224837896747723512899905,137494476224837897737868691618164)$
contains 990,145,178,718,259 new positions. The two sources supplied
120,867,331,368 page pairs, 560 further vector pairs and 8,243 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 25 log | `bd6ba9db961d82a526757496037ec08f4d357630ac1ababe84d3a3a0032caf2b` |
| Two terms, 60,049,787,248,939,988 positions, 6,768 gaps | `6df1f4fcb5bd8c3548f33b37cd9f42e0bbc7451f34ca7add0706a6d730495dc4` |
| First halt, 65,175,208,592,251,940 positions, 72,963 gaps | `ab2d88e6b93cce90d40abb93d60ee0873ec8ff30d35144408d53bc23949a8a55` |

#### Probe 26

Job 19 checked the first rewind in sample 6. All 56 native slices
passed in 885.639 seconds. The interval
$[142921889760028866337794064769921,142921889760028867910359492062553)$
contains 1,572,565,427,292,632 new positions. The two sources supplied
191,963,553,096 page pairs, 1,288 further vector pairs and 472 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 26 log | `6e85b0270107e24ba93bd320cad643a1ab3be736fcfebc6dda1e9d4855e6a018` |
| Two terms, 61,622,352,676,232,620 positions, 6,767 gaps | `a79bc0d0720231596b3590b9146ae45311dfff8a28ee418917faec1fdb62e05a` |
| First halt, 66,747,774,019,544,572 positions, 72,962 gaps | `9d578de7f86c7ab37ac9dad4a797148e5db156607f26a79981964c36331e48e0` |

#### Probe 27

Job 20 checked the comparison in sample 6. All 56 native slices passed in 996.635 seconds. The interval
$[148349303295219835927864616639937,148349303295219838082850292506942)$
contains 2,154,985,675,867,005 new positions. The two sources supplied
263,059,774,880 page pairs, 168 further vector pairs and 7,037 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 27 log | `764597d41ae0fb536b05baa53265f8425a4565121ee96a352ab2e3243cfb63f0` |
| Two terms, 63,777,338,352,099,625 positions, 6,766 gaps | `cddec4feaa8d0e20c82993f0a3f5a722f343ad0bc86f60f43e2a0695bea8d82c` |
| First halt, 68,902,759,695,411,577 positions, 72,961 gaps | `7f7abf2f6fe4b21c9b62aff999cae13adbad06469159ccc3dfda981149e55a3c` |

#### Probe 29

Job 21 checked the second rewind in sample 7. The native launcher
exited with status 143 after 13 and 42 ordered returns. We kept the completed
rows and restarted at the next slice. The final 14 slices passed in
162.462 seconds. All 56 returned rows passed validation. The interval
$[159204130365601775108005720379969,159204130365601776098150899098412)$
contains 990,145,178,718,443 new positions. The two sources supplied
120,867,331,368 page pairs, 560 further vector pairs and 8,427 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 29 log | `47272517d5e068b3a2396f97e1a0c8a7506bd559914fb80f401121b521667395` |
| Two terms, 64,767,483,530,818,068 positions, 6,765 gaps | `6525ae646f441a4e5ff075e0a927d30c6a8dade30d54b78efde235194202219e` |
| First halt, 69,892,904,874,130,020 positions, 72,960 gaps | `e3bffa8639c3cd90e6803de6682a8d524b5dd23a57826395ca111cf997133e6e` |

#### Probe 30

Job 22 checked the subtraction in sample 7. An earlier launch exited with status 143 before returning a row. All 56 native slices passed in 609.770 seconds. The interval
$[164631543900792744698076272249985,164631543900792746270641699542801)$
contains 1,572,565,427,292,816 new positions. The two sources supplied
191,963,553,096 page pairs, 1,288 further vector pairs and 656 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 30 log | `5d53e8cd9f88590bd784c0eb4c5083966c1443a4560818479553b9da093c64d1` |
| Two terms, 66,340,048,958,110,884 positions, 6,764 gaps | `e9e9bf6a27957e4ebef78e4d58614913e9ae4a280db07759e6495e14b228c49f` |
| First halt, 71,465,470,301,422,836 positions, 72,959 gaps | `7472c7e37fb72cd8375f6843f7ffb6736a7e24000be2e6182860bdeb38293904` |

#### Probe 31

Job 23 checked the first rewind in sample 7. The native launcher
exited with status 143 after 36 and 50 ordered returns. We kept the completed
rows and restarted at the next slice. The final 6 slices passed in
70.079 seconds. All 56 returned rows passed validation. The interval
$[170058957435983714288146824120001,170058957435983716443132499987190)$
contains 2,154,985,675,867,189 new positions. The two sources supplied
263,059,774,880 page pairs, 168 further vector pairs and 7,221 further bit pairs.

| Stream | SHA-256 |
| --- | --- |
| Probe 31 log | `c9d6324f60a71d7d448420046aacc086a8b12397f0ba2fdd5772b84554f2ea76` |
| Two terms, 68,495,034,633,978,073 positions, 6,763 gaps | `d0f72737385b26a62ef0d7e5cc6bd1dc94843b5813f8b628082ed3ef80ea20cb` |
| First halt, 73,620,455,977,290,025 positions, 72,958 gaps | `a61b109b99e7017307d009bce2c25d8f3de6bdf4effc70bbde227a83b2f9a4d4` |


### Checking the new native logs

The first two reconstructions read the historical ordered file
directly. From probe 27 on, the independent checker cached the
newly reconstructed prior intervals, records and ordered table in
private scratch. It checked the source digest, round trips and cache
digests. Each new stop used the original intervals and all new rows
from job 18. It never read the incremental result to construct its
own. Whole-file comparisons covered both stopping points.

The [native launcher](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
now accepts `--after-prefix PATH`. It checks every saved row against
the requested cuts and expected returns, including the final line
feed, and emits only the missing suffix. Preserve the original log and
execution evidence. A match alone cannot establish who ran the prefix.
We checked both of probe 29's saved prefixes with the same validation function after
recovery. Their SHA-256 digests in order are
`c51fae2dfe7e1b61f1a5f550f48c513b0c13cdcd12aa71f4cfef403ffd87b3c7`
and `96d606e45a2a3d07af8b8136a9b4b5a13e4fe5c0b517ae39042b42248eb1dd56`.

Probe 31 used this option twice, first with 36 rows and then with
50. The saved prefixes have SHA-256
`73bec642090b73c63c1a9802528eed8acbdda130af010f22019849375a4315a1`
and `c71b6c417819bfe733884f07fd2389239d2e50c27bd7cdbd119992504b0956aa`.
The combined 56 rows match the independent clocks and states
for that probe.

For a clean reproduction use the [preceding commands](#reproducing-the-dispatch-check)
on this revision. Replace restart 11 with 18 throughout the native
block, including the initial filename `inc18`. Use jobs 18 through 23.
Include `ReceiptTests.test_native_prefix` and
`ReceiptTests.test_paired_executable` in the focused tests.
For an interrupted job with a nonempty complete prefix, preserve
that prefix, then run the following in the report directory.

```bash
nice -n 8 python3 -B check_div_gaps.py "$work/check_div_gap" --later \
  --first "$j" --end "$((j+1))" --jobs 12 \
  --after-prefix "$work/prefix" > "$work/suffix"
cat "$work/prefix" "$work/suffix" > "$work/job$j.log"
```

Use the same row and restart checks as for an uninterrupted job.

### Tranche 96 checks and manuscript

The [batch arithmetic](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchLater.lean)
checks the phase, physical subdivisions and disjoint intervals of
probes 25, 26, 27, 29, 30 and 31. Only completed native jobs with
matching logs and both reconstructed stopping points contribute to
the totals above. The first gap still starts at 10,774,942,793,723,948.

The 27 focused tests passed, including the production, headline and
degree driver checks and rejection of missing and
duplicate declarations in the executable selection, missing axiom
reports, unapproved axioms and mismatched return rows. The shell
syntax check and the size audit passed for 94 bindings and fields
and 50 polynomial differences. The static check covered 890 report
modules and three drivers, with 4,318 distinct axiom requests.
These inventory totals include modules outside the Lean build.
The 357 freshly checked report modules include all 58 report sources
added or edited in this tranche. We checked the inventory of the
[combined driver](lean/HasseCoverAudit.lean) statically. Its 29 new
`#print axioms` requests all occur among the 806 distinct names
checked by the four scoped audits. The combined driver itself was
not compiled with all 890 modules.

### Tranche 96 manuscript

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) and
[four-page PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
give the common quartic bound, its sharpness for the two machines,
the exact surcharge on proper cores and the empty-input halt clock.
They distinguish the formal proof from the physical observations. Two clean cached Tectonic 0.17.0
builds with `SOURCE_DATE_EPOCH=1797292800` and
`--only-cached --untrusted` produced identical PDFs. Fontconfig
warned about host family rules. TeX reported no errors or layout
warnings. All 14 fonts were embedded. We checked the counts in
the extracted text and inspected the rendered last page.

| File | SHA-256 |
| --- | --- |
| TeX | `aeb8649dd0fc6e6d59b4d8df92160103f0b513f6bf0b1150e3955a9391b77e5f` |
| PDF | `a9af4821b54fd3dfc537fe7fd37a8050783fce91c36cf92d17157e05291d7990` |

## Tranche 95 live division dispatch

**PARTIAL.** The clean worktree on bakkie matched the fetched draft
head `66376dd29997557c21e0b4028843749df0ef822c`. Both hosted checks were
queued. Local work began with [grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
at `88404f1f4`. The replay takes the actual sample operands from
the empty-input Python controller. It executes both sign tests and
the three setup scans. The resulting six tapes go to the unsigned
interpreter once per call. The seventh register is empty. The next
cut always uses the preceding return, including at changes of probe.
After the last cut, one spare instruction tests the time of the
failed factor read. The caller consumes the returned tapes and resumes
the sample loop. Reconstruction and the saved continuation reach
first halt with output one at step 54806021878359603266699481585837885.

All 49 calls agreed with the four predicted boundaries per call.
The 9,800 returned rows matched the independent cuts. Their SHA-256
with the `ProbeReturn` label and line feeds was
`f8472fd660712cd6284ecf03609c59a1b3ac8bf5e1f82ef798226586500c3df2`.
The replay is grouped and adds no individual coverage.

### Compiled dispatch and transcript

**VERIFIED within the following scope at `44b9e5dd2`.** The fresh
build on bakkie started in an empty object directory. The two
roots were [HasseDispatchLog](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchLog.lean)
and [HasseProbePrefix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbePrefix.lean).
We checked the nine dependency revisions against the manifest
and ran one serial queue with Lean 4.35.0 and
`-M49152 -j2 --trust=0 -DwarningAsError=true`. Each of 134 report
modules had a successful build log matching its source digest.
The sources had zero occurrences of `sorry`, `admit` or `native_decide`.

The [scoped driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_lean.py)
counted 4,579 stored entries, 4,572 declarations and 2,820 theorem
entries. All 52 axiom reports matched. Across the entire closure
the union was `propext`, `Classical.choice` and `Quot.sound`.
The driver counted 4,512 declarations eligible for separate kernel
replay and 60 recursive companions. No separate replay was run.
Its 49 clock rows and 9,800 return rows matched the live Python
run and the independent predictions byte for byte.

| File | SHA-256 |
| --- | --- |
| Generated driver | `6b3275b61d1faede213fe63befb42f9deecea6785e872b04908d681854c66437` |
| Successful audit log | `f0ed4e03ec63375f316fabcc89f8851892fe7dbef6c652ffff0535e60c17efd4` |

The [signed trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchSetup.lean)
starts with two ones. It reaches the first unsigned dispatch in
$7(W+1)$ transitions. The [row proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchRows.lean)
derives the complete file, the machine label and the clock at any
interior column. The [caller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchChain.lean)
supplies an initial trace and 48 segments between signed calls.
[Alignment](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchAlignment.lean)
then places every slice endpoint at its absolute clock, including
the right endpoints. For a supplied continuation from the last
return to halt, `Caller.continuous` gives one linked transcript
of the stated length. At every interior position it identifies
both configurations and word 793. The proof of `read_write`
also identifies the ordered physical addresses of the two reads
and two writes. These theorems are conditional. The grouped run
does not discharge the trace premises in Lean.

### Sparse interpreter

**VERIFIED within this scope at `4a4ea1a31`.**
[HasseDispatchRun](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchRun.lean)
adds a statement about the interpreter itself. For any probe offset
through the inclusive right endpoint, `Caller.live_run` gives zero
unused fuel, the next instruction and the full store. Resuming
with the returned list of cells for any further fuel gives exactly
the result of the uninterrupted run, including the order of the
cells. This needs the caller alone. Given the last continuation,
`Caller.live_halt` also proves the unused fuel and final store
when the supplied budget exceeds the halt clock.

We extended the same clean build to 139 modules with roots
`HasseDispatchRun` and `HasseProbePrefix`. Every source digest and
compiler log passed the same checks. There were 4,754 stored
entries, 4,747 declarations and 2,934 theorem entries. All 54 axiom
reports matched and the union remained the three standard axioms.
Of the declarations, 4,687 were eligible for separate replay and
60 were recursive companions. We did not run that separate replay.
Both comparisons of clock rows and predicted returns passed again.

| File | SHA-256 |
| --- | --- |
| Generated driver | `e0f00c2c1b40cce416c6fc0220da3257479830f330cde748a503acc889e54123` |
| Successful audit log | `90641a4fdd5a479de49acdc29876b27cdabbeba21b2daadc8429dd6a8fb5d2d5` |

### Grid exit proof

**VERIFIED within this scope at `6b9a34ee8`.** The final roots are
[HasseDispatchLocal](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchLocal.lean),
[HasseDispatchBatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchBatch.lean)
and [HasseProbePrefix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbePrefix.lean).
The same fresh serial build on bakkie checked 213 report modules.
The final audit matched every source hash to its successful compiler
log, with the same flags and dependency pins as above. There were
no warnings or errors in those successful runs and no `sorry`,
`admit` or `native_decide` in the claimed sources.

The driver counted 11,228 stored entries, 11,209 declarations and
6,962 theorem entries. All 77 requested axiom reports matched.
Across the closure the union was `propext`, `Classical.choice`
and `Quot.sound`. The 11,127 declarations eligible for separate
kernel replay and the 82 recursive companions account for all
11,209 declarations. We did not run that additional replay.

| File | SHA-256 |
| --- | --- |
| Generated driver | `4ec044ac5619f3c0d7388117f206c7b3e03fe98674f2b960a2d232256d53f751` |
| Successful audit log | `1db9418f0b7a46283d8cd5f8b2413fa6a766b4624d80d6377677f2b5327707b8` |

The [proof map](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#proof-map-for-the-compiled-instructions)
distinguishes three statements.

1. Start with an actual placement of the compiled evaluation call,
   the loaded all-true grid of size 49, zero labels and an empty
   core. The census and unrelated stacks may vary. `Sweep.local_position`
   derives the machine label and every stack at all offsets in the
   196 probes. Its elapsed time $n$ satisfies
   $n+758210=\mathrm{lo}(p)+j$. The 758,210 is the offset of the
   published schedule. The proof does not require an earlier run.
   `Sweep.local_table` derives the complete return at
   $1063773052897491358313679454236471-758210$ transitions.
2. Supply the trace from the initial state to the loaded grid
   at 758,210 steps. [Width construction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchGrid.lean)
   reaches the mask reader at 10,774,805,354,764,982. [The sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchCaller.lean)
   establishes the signed caller, including all 48 connecting
   traces. The nonempty branch is arbitrary and never taken.
   [The exit](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchExit.lean)
   supplies the last record, the failed test and the denominator.
   `Sweep.delivered` returns the table in interpolation order at
   the stated absolute clock without any reconstruction premise.
3. Supply a further 53742248825462111908385802131601414 transitions
   from that table through first halt. `Sweep.through_halt` then gives
   one linked transcript for the full run, with the two configurations
   and word 793 at every probe instruction. Instantiating the placement,
   header and reconstruction traces for the paired controller remains
   open. The grouped replay and the individual source checks do not
   constitute this instance.

### Changes to imported proofs

We resumed the same queue after each correction. The dependency
changes with consequences for reading the statements are these.

* Parentheses in [loop metering](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMetered.lean),
  the [offset sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetSweep.lean),
  the [cover](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoverFlow.lean)
  and the [census](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusFlow.lean)
  put one successful loop test inside each summand and leave
  one failed test outside. The unparenthesized sums had put
  the successful test outside the sum. The compiled code is unchanged.
* `Cons.makeTerm` and `Cons.makeConsumer` construct stages indexed
  by `interpNat` and `fixedNat`. Lean requires `noncomputable` on
  these constructors. Their paired and adaptive callers already
  carried that qualifier. The instruction definitions were unchanged.
* [Flow checkpoints](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowCheckpoint.lean)
  now use explicit maps for the entry rewrites and the projected
  control labels for sparse-store equality. Other fixes include
  resolving empty-list notation, exposing the zero branches and
  specifying the count in the [inner interpolation loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrange.lean).

### Probe 15

Job 11 completed the four probe interiors of sample 3. The first
rewind ran in 667.266 seconds with 12 workers and returned zero.
All 56 native rows matched the grouped replay. The 263,059,774,880
page pairs, 168 additional vector pairs and 6,457 bit pairs covered
2,154,985,675,866,425 positions in
$[83220340872928200847017994199745,83220340872928203002003670066170)$.
These tests read both sources per position from calculated states
and shared control within slices.

The [incremental audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
checked the two inherited digests at job 11 and removed exactly this
gap. Of the 968 remaining sample gaps, 135 were later probe interiors.

| Stream | SHA-256 |
| --- | --- |
| Probe 15 log | `98ab569c14c657951b17d185f6e8838e17c3b1d478e81e8b65320ed581a0a131` |
| Two terms, 49,624,249,506,467,650 positions, 6,775 gaps | `f6cccc0dfe3a038b8c4f3be5fbccdd164fc4a552a93ca88d9f62946bd24ce46c` |
| First halt, 54,749,670,849,779,602 positions, 72,970 gaps | `af2eee8168c0cb3cd15013a7b2951f0a4f1909af45af4bab7df0bc941ec4549b` |

The [independent reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py)
from the ordered stream at job zero recovered the original 10,098
interiors and 51,181 ordered runs. Both digests agreed at jobs 11
and 12. The full streams at job 12 were byte-identical.

### Probe 17

Probe 16 was in the previous batch of 49 first probes. Job 12 is the
subtraction in sample 4. Its 56 native slices completed in 331.341
seconds. They covered 990,145,178,717,877 positions in
$[94075167943310140027159097939777,94075167943310141017304276657654)$
with 120,867,331,368 pairs of pages, 560 further pairs of vectors and
7,861 further pairs of bits. The job 11 and 12 incremental restarts
produced identical output. The 967 sample gaps included 134 later
probe interiors.

| Stream | SHA-256 |
| --- | --- |
| Probe 17 log | `050dae43b1e6b53c3cc888e99ffb077fb0883551487548fc04bb7d6c88328b1c` |
| Two terms, 50,614,394,685,185,527 positions, 6,774 gaps | `f6bee86128643eb132d524e78a71e9f221f2ffc2cfe9fc8a9817702ec9a865ec` |
| First halt, 55,739,816,028,497,479 positions, 72,969 gaps | `69a501d6bdea98b2ec15e4e87a10888d3714dd6344cb9f889f19a1cf7aa3d1e6` |

The reconstruction from the original ordered stream also agreed at
job 13. Both new logs matched the Lean predictions after replacing
the record label.

### Probe 18

Job 13 is the first rewind in sample 4. The 56 slices completed in
436.341 seconds with 12 workers and agreed with Lean and Python.
They read 191,963,553,096 page pairs, 1,288 further vector pairs
and 90 further bit pairs. The interval
$[99502581478501109617229649809793,99502581478501111189795077102043)$
contains 1,572,565,427,292,250 positions. Incremental restarts from
jobs 11 and 13 gave identical streams. The 966 sample gaps include
133 later probe interiors.

| Stream | SHA-256 |
| --- | --- |
| Probe 18 log | `2f0928491cfaa8710bcb9e6c172f3e810408059be42dacb1f78a346a1002a6ee` |
| Two terms, 52,186,960,112,477,777 positions, 6,773 gaps | `a3e024f89b9faff47467c4c8fe6ecc1e0e0491d7dde7db8cab18784e6202a763` |
| First halt, 57,312,381,455,789,729 positions, 72,968 gaps | `9f627701dff37840e06cb6d0d19246730db8ffacd3504d23d1f8fb49de948dcc` |

The independent reconstruction also recovered the two job 14
streams byte for byte.

### Probe 19

Job 14 is the comparison in sample 4. The 56 slices span
$[104929995013692079207300201679809,104929995013692081362285877546432)$.
The native check ran for 543.095 seconds and returned zero.
The 263,059,774,880 page pairs, 168 additional vector pairs and
6,655 additional bit pairs account for 2,154,985,675,866,623 positions.
Reloading the stream at job 14 or at job 11 gave identical bytes.
All four probes in sample 4 now have native checks. Its 12 padding
gaps and five gaps between windows remain.

| Stream | SHA-256 |
| --- | --- |
| Probe 19 log | `a1fd3ff1005a25266973461a8019d8e6fd75a9ec1fbbf4e49c37f233ae55d36e` |
| Two terms, 54,341,945,788,344,400 positions, 6,772 gaps | `43677c3e1f31eadf70502a44b373b1741a24e72787256340887bfe29e9cfaa9b` |
| First halt, 59,467,367,131,656,352 positions, 72,967 gaps | `972337f84288f45fe2096cb7076669953f74beac655380d555873f7238269c1e` |

### Probe 21

Sample 5 already included probe 20 in the first batch. Job 15
tested the second rewind at probe 21. Both sources passed in all
56 slices, covering
$[115784822084074018387441305419841,115784822084074019377586484137911)$.
The return code was zero after 269.864 seconds. The 120,867,331,368
page pairs, 560 additional vector pairs and 8,054 additional bit
pairs cover 990,145,178,718,070 positions.

| Stream | SHA-256 |
| --- | --- |
| Probe 21 log | `9ff4cf5720f88056237fb250d8db2284aa52badf808b401ee446d34f91fb7d89` |
| Two terms, 55,332,090,967,062,470 positions, 6,771 gaps | `057f3d008986fda2f2cc5c7cda6b84e602949479da8f05e209907f4acc872c4e` |
| First halt, 60,457,512,310,374,422 positions, 72,966 gaps | `3453106e66825f3b62c86537c92f98a49db3eac447feaa8169a494549ec151d8` |

### Probe 22

Job 16 tested the subtraction in sample 5. All 56 slices passed
in 466.911 seconds. Across the interval
$[121212235619264987977511857289857,121212235619264989550077284582300)$
the two sources supplied 191,963,553,096 page pairs, 1,288 further
vector pairs and 283 further bit pairs. This covers
1,572,565,427,292,443 new positions.

| Stream | SHA-256 |
| --- | --- |
| Probe 22 log | `e324c31f5e73d25e23bf2402107de8b306847b8bf4b8611543a92218c20ee275` |
| Two terms, 56,904,656,394,354,913 positions, 6,770 gaps | `16767ec16d534ac1265f0f1ebce78e47299350cfefc6bc261455a37c8828637d` |
| First halt, 62,030,077,737,666,865 positions, 72,965 gaps | `6406cd951366f2c7eede8e54900d1fc2c4a76bde25864587b4f5fd32f266fe56` |

### Probe 23

Job 17 tested the first rewind in sample 5. All 56 slices passed
in 557.261 seconds. The 263,059,774,880 page pairs, 168 further
vector pairs and 6,848 further bit pairs cover
2,154,985,675,866,816 new positions in
$[126639649154455957567582409159873,126639649154455959722568085026689)$.

| Stream | SHA-256 |
| --- | --- |
| Probe 23 log | `1a2d3f654ed4459cfc27a650fad2d90d601b3d3525e16607197e9a5a80d5c44f` |
| Two terms, 59,059,642,070,221,729 positions, 6,769 gaps | `37c660f25a55cd0a22654d89faab9e8f35c0a78a4668648526115d1cfdd61349` |
| First halt, 64,185,063,413,533,681 positions, 72,964 gaps | `747f7d961aff717fa757964121a79f4ad673e0411ea41350cfa23156f1d4077c` |

### Cumulative coverage and restart

The seven native jobs returned zero. The 392 native rows agreed
byte for byte with the Lean and Python predictions after replacing
the record label. The driver also matched all 9,800 grouped returns
and all four boundaries of every sample call. The 1,414,841,093,568
page pairs, 4,200 additional vector pairs and 36,248 further bit
pairs account for exactly 11,590,378,239,620,504 distinct new
positions. `Dispatch.counts` checks the subdivision and disjointness
in Lean. Actual observations come from the native logs.

At each of jobs 12 through 18, reconstructing both stops from the
original ordered stream agreed byte for byte with the incremental
result starting at job 11. Starting at the immediately preceding
restart gave the same bytes. At job 18 the stream through first
halt has 71,730,874 bytes, including the first 3,331,461 bytes
for two terms. The full stream retains 10,027 compressed interiors
and 46,814 ordered runs within 72,964 gaps. The separate final
division check retains 12 padding gaps and five intervening gaps.

Of the 962 sample gaps, 588 are padding, 245 lie between windows
and 129 are later probe interiors. Probe 24 was in the earlier
batch of first probes. The next job is 18, probe 25 in sample 6.
Use `--first 18 --end 19` with the saved job 18 stream and that new
log. The uninterrupted individual run through halt remains open.

### Focused tests

The 23 focused tests passed on bakkie in 23.580 seconds. These
include rejection of a shifted clock, a changed buried bit, a
wrong control label and missing, reordered or repeated output rows.
Shell syntax and the independent size audit passed, including
94 bindings and fields and 50 polynomial differences. The full
source inventory passed static checks for 883 report modules and
three drivers, with 4,289 distinct axiom requests. Only the
213-module scope above has a fresh Lean build and audit here.
The headline and one-edge clock proofs remain **UNVERIFIED**.

### Tranche 95 manuscript

The [source](preprints/hasse-vertex-cover-fpt/paper.tex) and
[four-page PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) report
the live sweep, the observation count and the open surrounding traces.
Two clean cached Tectonic 0.17.0 builds with `SOURCE_DATE_EPOCH=1797292800`
and `--only-cached --untrusted` gave identical bytes. Fontconfig
warned about host family rules. TeX reported no errors or layout
warnings. All 14 fonts were embedded. The extracted counts and the
rendered last page were checked.

| File | SHA-256 |
| --- | --- |
| TeX | `490cc63a51fb29854dd8781072dd60978f5d219f50d66d9b819d622ec39c02b9` |
| PDF | `1d812026255878c952b77601d218fb7e7477b6ffefcaa1705d823799a6258e13` |

### Reproducing the dispatch check

Run from the [counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
with assertions enabled. Set `work` to a fresh private directory
with an absolute path. Use the pinned Lean 4.35.0 binary, initially
setting `LEAN_PATH` to only the pinned package libraries. Use
`6b9a34ee8` for the final audit, `4a4ea1a31` for the 139-module
audit or `44b9e5dd2` for the 134-module audit.

```bash
set -euo pipefail
umask 077
mkdir "$work/objects" "$work/logs"
export TMPDIR="$work" LEAN_PATH="$work/objects:$LEAN_PATH" LEAN_NUM_THREADS=2
python3 -B check_probe_lean.py --order > "$work/paths.txt"
python3 -B check_probe_lean.py --driver > "$work/ProbeAudit.lean"
while IFS= read -r path; do
  name=$(basename "$path" .lean)
  lean -M49152 -j2 --trust=0 -DwarningAsError=true --root="$(dirname "$path")" \
    -o "$work/objects/$name.olean" "$path" > "$work/logs/$name.log" 2>&1
done < "$work/paths.txt"
lean -M49152 -j2 --trust=0 -DwarningAsError=true --root="$work" \
  "$work/ProbeAudit.lean" > "$work/probe-audit.log" 2>&1
python3 -B check_probe_lean.py --check "$work/probe-audit.log"
```

For the native comparison use the final revision. On bakkie we
reused the previously saved ordered stream and job 11 restart,
checking their digests. The first two Python commands below recover
these files from scratch.

```bash
set -euo pipefail
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -Wall -Wextra -Werror -mavx2 check_div_gap.c -o "$work/check_div_gap"
python3 -B check_gap_order.py --end 49 --save "$work/ordered90"
python3 -B check_probe_checkpoint.py "$work/ordered90" --first 11 --end 11 \
  --save-base "$work/inc11"
python3 -B check_live_dispatch.py --save "$work/live.txt" > "$work/live.log"
grep '^ProbeReturn ' "$work/probe-audit.log" | cmp - "$work/live.txt"
grep '^Sample ' "$work/probe-audit.log" | cmp - <(grep '^Sample ' "$work/live.log")
logs=()
for j in 11 12 13 14 15 16 17; do
  n=$((j+1))
  p=$((4*(j/3)+1+j%3))
  nice -n 8 python3 -B check_div_gaps.py "$work/check_div_gap" --later \
    --first "$j" --end "$n" --jobs 12 > "$work/job$j.log"
  grep "^ProbeReturn $p " "$work/probe-audit.log" | \
    sed 's/^ProbeReturn /Division /' | cmp - "$work/job$j.log"
  logs+=("$work/job$j.log")
  python3 -B check_probe_resume.py "$work/inc11" "${logs[@]}" \
    --first 11 --end "$n" --save "$work/inc$n"
  python3 -B check_probe_checkpoint.py "$work/ordered90" --first 11 --end "$n" \
    --logs "${logs[@]}" --save "$work/rebuilt$n"
  cmp "$work/inc$n" "$work/rebuilt$n"
  if (( j > 11 )); then
    python3 -B check_probe_resume.py "$work/inc$j" "$work/job$j.log" \
      --first "$j" --end "$n" --save "$work/from$j"
    cmp "$work/inc$n" "$work/from$j"
  fi
  python3 -B check_final_order.py "$work/inc$n" --end 4
done
export HASSE_DIV_EXE="$work/check_div_gap"
python3 -B check_verify_phases.py -v InputTests.test_source_scope_and_membership \
  ReceiptTests.test_{live_div_gaps,final_order,final_probes,final_reconciliation,final_cuts} \
  ReceiptTests.test_{probe_batches,probe_resume,resume_logs,probe_advance,gap_borders} \
  ReceiptTests.test_{probe_progression,sample_two_restart,probe_checkpoint,probe_inverse} \
  ReceiptTests.test_{resume_tapes,probe_schedule_cli,probe_cuts,div_receipts,div_bits} \
  ReceiptTests.test_{live_dispatch,probe_lean,published_probe_counts}
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
```

## Tranche 94 sample 2 divisions

The initial nibbles work was **PARTIAL, UNVERIFIED**. The PR and branch
both pointed to `284ec3e7bbed3eb317de437421e7be980fd870dd`.
The requested reset left the worktree clean. The first three
checkpoints were `8508554adf`, `8825b78acb` and `728e15bea8`.

### Probe 9

Job 6 is the subtraction in sample 2. Its [native check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
passed all 56 slices in 480.61 seconds with peak RSS 51,880 KiB.
The two sources supplied 120,867,331,368 pairs of 8,192-bit pages,
560 further pairs of vectors and 7,461 further bit pairs. The slices
start at calculated states and share control. The interval starts
at 50655859661782383306594682979649 and ends just before
50655859661782384296739861697126.

The [incremental audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
checked the two published stream digests for tranche 93 and applied
job 6. Starting from tranche 92 instead and applying jobs 4 through
6 gave a byte-identical stream. Both results counted 41,179,002,121,433,421
distinct positions before the two-term stop and 46,304,423,464,745,373
through first halt. The 973 sample gaps included 140 later probes.

| Intermediate result | SHA-256 |
| --- | --- |
| Probe 9 log | `71a9354e45cf4e4d5d38d43528c72a8901276a61b55657f2e686d6e0ee2f7fda` |
| First 6,780 remaining gaps | `10de112d9321c553a958e4b283b27cfec856f5a53961422590752a9f8c8a439c` |
| All 72,975 remaining gaps | `a98ef83ad0e174ceac4004bf96d59cff5fe1c29a164328ec1ad18e403fe4e759` |

### Counting a batch without enumerating its slices

Jobs are numbered from zero, with the first probe of each sample
omitted. Put $W=2329680994297496$, $a=407724930142686$ and
$d=W/4-1$. For $k=2u+v$, $v\in\{0,1\}$, set
$B(u)=a+427u-9u^2$. The three later probes in sample $k$ have lengths

$$B(u)+(211-9u)v+jd,\qquad j=1,2,3.$$

In an odd sample the first two probes fall in scans 0 and 3.
The extra row dispatch changes the parity correction by one from
the second probe onward. For $n=6u+3v+t$,
$0\le t<3$, the sum over $u$ complete pairs, $v$ further complete
samples and $t$ more jobs is

$$
P(n)=u(6a+12d+633)+(2553-36u)\binom{u}{2}
+v(3B(u)+6d)+t(B(u)+(211-9u)v)+d\binom{t+1}{2}.
$$

The last sample is even. At $n=147$ we have $u=24,v=1,t=0$,
so the formula needs no odd partner. The [Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
matched every difference $P(n+1)-P(n)$ to the absolute cuts.
It also compares $P(n)-P(m)$ to the page, vector and bit counts
from jobs $[m,n)$. The [Lean source](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeProgression.lean)
proposes a finite check of the 147 differences and an induction on
the prefix length. This calculation alone gives no observation credit.

### Checking the earlier windows and the live words

The proposed [gap criterion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapBorders.lean)
for $[a,b)$ requires $a<b\le T$, no old observation inside, an
observation at $a-1$ if $a>0$, and one at $b$ if $b<T$. It uses
the separation of consecutive maximal gaps. The [Boolean test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapWindowTest.lean)
works directly on unsorted windows. Its equivalence to membership
in the gap list assumes a successful old interval count.

The [Python replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py)
sorts nonempty windows by start. Among those starting before $b$,
the largest end, defaulting to zero, must be $a$. If $b<T$ a
positive window must start at $b$. The test passed all 9,261
combinations of two windows and a candidate interval on a five-position
domain against direct enumeration. Both stops also passed the test
for all 147 later probes before the later jobs, then for the
unrequested suffix after each batch. The last submitted probe failed
the test for a fresh gap.

The [cutoff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeCutoff.lean)
is the latest requested right endpoint, or zero for no jobs. The
[proposed transition](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeTransition.lean)
uses one ordered selection for every prefix of a batch. For each
prefix it adds the price difference, filters exactly the selected
gaps, preserves failure of an earlier word test and identifies the
unique bit address and compiled instruction at each added position.
For [sample 2](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleWindows.lean),
one strict unit run at the aligned dispatch would suffice, given
the previous count and successful window test for jobs 6 through 8.

There is a second proposed proof [from entry states](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePreparedRestart.lean).
[Mounting](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMountedWords.lean)
preserves the ordered words of a routine that ends at a live label.
A [placed division flow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionSite.lean)
on distinct stacks gives the two label maps. At the [dispatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitEntry.lean),
the register file must contain the width-$W$ divisor one, the
reversed dividend one, a zero accumulator and four empty stacks.
The other stacks are unrestricted. The routine's word trace and
determinism would give all four probe words at their absolute clocks,
without assuming guide acceptance. The entry label, register values
and alignment at the prescribed clock remain hypotheses. The native
slice logs cannot establish them.

The [Lean driver](lean/HasseCoverChecks.lean) proposes a check of
the global union after each of the three sample 2 jobs. It starts
from the actual scheduled windows with the external prefix, includes
all first probes and jobs 0 through 5, and adds the four
final probes only for first halt. It compares the remaining ordered
intervals, tests for resubmission, and checks that unrequested probes
in the sample are still available. The [output reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires the following predicted lines, with their final line feeds.

| Prediction | SHA-256 |
| --- | --- |
| Three `PairedProbeAdvance` lines for two terms | `50813b8c1ce268c8c9d928332d8558d5c0d498480e203beddcdb71e7fa964dc5` |
| Six lines for both stops | `755765c22f84c425d0165e0354011c538653359a5df3d8e0ab52150b23262756` |

The proposed [residual test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeResidual.lean)
uses the filtered list after any prefix to deduce that every remaining
job still passes the window test. Every completed job fails it. This
would let the next restart reuse the original gap calculation.

All eleven new Lean modules and the changed driver were **UNVERIFIED**
at the nibbles checkpoint.
The source checkpoints after probe 9 were `d0a734ab12`, `e781651857`,
`bf964cb560` and `1e3187ca4c`.

### Probe 10

Job 7 checked the first rewind in sample 2. All 56 native slices
passed in 804.51 seconds with peak RSS 51,860 KiB. This interval
starts at 56083273196973352896665234849665 and ends just before
56083273196973354469230662141515. Its 1,572,565,427,291,850 positions
bring the two-job gain to 2,562,710,606,009,327. The tranche 92
and tranche 93 restarts again gave identical bytes. They counted
42,751,567,548,725,271 distinct positions through two terms and
47,876,988,892,037,223 through first halt.

| Intermediate result | SHA-256 |
| --- | --- |
| Probe 10 log | `325c643998f7bff05d51e5b80cbe7a8a7776c2b068676c3b3c38f04fbdeb3eec` |
| First 6,779 remaining gaps | `bc046d4a69deb82070fb4da968cf61da612c3058b38685b6b481a5173d48ce02` |
| All 72,974 remaining gaps | `c73946a5fa2c0aba56938d32fa34f94909469d98e57e2dd26dda2d791a426441` |

### Bakkie resume

The first fetch found the draft branch at
`4d5db3608e7766a610d2814429152881fcb1f4d7`, matching the clean
resume worktree. Checkpoints `8d6194cfc` and `07c341f7f` add the
job 8 restart and a [checkpoint reconstruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py).
The reconstruction starts at the ordered stream after the first 49
probes. It checks the old frequency and run tables and removes the
eight later sample interiors and four final interiors already counted.
The old observations are inherited. Only the new records are supplied
to the native log validator. The two-term stop precedes all four
final interiors.

#### Calculated tape states

The four new modules in `54fd11204` compiled from source in a fresh
private object directory with Lean 4.35.0 (`eb6cafb7290e`),
`-M49152 -j2 --trust=0 -DwarningAsError=true`. All nine cached
dependency revisions matched the manifest, including Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The source scan and
scoped declaration audit passed. The four-module audit reported
136 declarations, 59 theorem entries and one recursive companion.
All ten public proofs were printed individually. The axiom union
was `propext` and `Quot.sound`. The exact comparison counts used
no axioms. This audit restricted the combined driver's owner list
to the four modules and checked 59 theorem entries in that scope.

* [Transfer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeTransfer.lean)
  defines the two directions of a zero-control column on six bit lists.
  Both active sources lose a zero and both destinations gain one.
  The proof keeps the full saved suffix and the factor and quotient.
* [Fields](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeFields.lean)
  derives all six pairs of heights and leading-zero counts. The
  factor and saved tapes have a single one under the zero prefix.
* [Receipt](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeReceipt.lean)
  connects any two floor-rounded cuts by exactly their clock
  difference in columns. A slice has positive length and returns
  the file from which the next slice starts.
* [Sample 2](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleTwoReceipts.lean)
  computes the cuts from the width and dispatch polynomial. The 56
  lengths telescope to the gap size. An independent Lean run printed
  168 predicted native rows. The two blocks for probes 9 and 10
  reproduced their published SHA-256 values above.

These are local transfer theorems. They assume the calculated file
at the first cut. They do not prove that the paired machine reached
that file or that a native process executed the test.

#### Probe 11

Job 8 is the comparison in sample 2. The native process returned
zero in 1,255.102 seconds on bakkie. All 56 records matched the
Lean predictions byte for byte. The 263,059,774,880 page pairs,
168 additional vector pairs and 6,255 bit pairs cover exactly
2,154,985,675,866,223 positions in
$[61510686732164322486735786719681,61510686732164324641721462585904)$.

The ordered survey ran for 1,120.757 seconds and recovered both
[tranche 90 digests](#tranche-90-first-probes-and-ordered-gap-replay).
Removing just the previously counted intervals reproduced the
published digests at jobs 4, 6 and 8, for both stops. Starting at
job 8, the incremental audit left 971 sample gaps. Sample 2 now
has only 12 padding gaps and five between windows.

| Stream | SHA-256 |
| --- | --- |
| Probe 11 log | `6957d1b4ba7f1a7108849f2833785b92a0283ba8de601587b38f825cb03c1040` |
| Two terms, 44,906,553,224,591,494 positions, 6,778 gaps | `7d6f447f02128cc5396a955d2d0e775dbb463003b2716f46aad920e879236c72` |
| First halt, 50,031,974,567,903,446 positions, 72,973 gaps | `2dcc27ded9bcfbbbfc5b6889f1764cf8b03875131dcdbd2a5dbbb840b18fc23c` |

#### Probe 13

Probe 12 is the first probe in sample 3 and was counted in the
earlier batch of 49. Job 9 is the second rewind, probe 13.
The 56 slices cover
$[72365513802546261666876890459713,72365513802546262657022069177392)$.
The native run returned zero in 664.235 seconds. Its 120,867,331,368
page pairs, 560 further vector pairs and 7,663 further bit pairs
account for 990,145,178,717,679 new positions. The incremental audit
starting from job 9 left 970 sample gaps.

| Stream | SHA-256 |
| --- | --- |
| Probe 13 log | `174498c46bdbbbde6b98f94de1cc9586a3723b4883e69a98460e31b61af2c0a0` |
| Two terms, 45,896,698,403,309,173 positions, 6,777 gaps | `bc01be05d020a6826abd0991491e433ba9956670b1a13c2c95d07e42a854f6b0` |
| First halt, 51,022,119,746,621,125 positions, 72,972 gaps | `f1b862067b1e8f3d39fe2c97cc7b86159e5f0f489e10acc17e0897e24538fee4` |

#### Probe 14 and the next restart

Job 10 is the subtraction in sample 3. The native run returned
zero after 781.263 seconds. The 56 slices read 191,963,553,096
pairs of pages, 1,232 further pairs of vectors and 14,228 further
pairs of bits. This gives 1,572,565,427,292,052 positions in
$[77792927337737231256947442329729,77792927337737232829512869621781)$.

| Stream | SHA-256 |
| --- | --- |
| Probe 14 log | `b5d7ecae6d8c7c6480a7b4ce4c3a69d74dc70366387a26f6bb4508831526deff` |
| Two terms, 47,469,263,830,601,225 positions, 6,776 gaps | `4137e28fcd797cd91fa222264d341eeae8866ff718ee5f38113000bbd2f34447` |
| First halt, 52,594,685,173,913,177 positions, 72,971 gaps | `7075eaa1c31943726208509dd0337e8d545ed513cd9d23a2e6776a35320317d7` |

Jobs 8 through 10 added 4,717,696,281,875,954 positions on bakkie.
Including jobs 6 and 7, the tranche gain is 7,280,406,887,885,281.
We counted each pair of reads as one position. All these jobs
used calculated starting states and shared control.

The reconstruction recovered the 10,098 original interiors and
51,181 ordered runs. At each stop the interval union with all 168
new slices agreed with the incremental deletion of three whole
gaps. Starting the last job at checkpoint 10 also gave the same
bytes. At two terms, 540 interiors contain 851 runs. At first
halt, 10,034 interiors contain 46,821 runs. Of the 969 sample
gaps, 588 are padding, 245 lie between windows and 136 are later
probe interiors. The final division still has 12 padding gaps
and five between windows.

Next use `--later --first 11 --end 12` with the native driver and
`--first 11 --end 12` with the incremental checker. Probe 15 is
the first rewind in sample 3. It would add 2,154,985,675,866,425
positions in $[83220340872928200847017994199745,83220340872928203002003670066170)$.
To recover the starting stream without the original logs, run
`check_probe_checkpoint.py` on the ordered stream after the 49
first probes with `--first 11 --end 11 --save-base` and a fresh path.
This recovery passed on bakkie. Both digests matched and the full
stream was byte-identical to the result from the three native logs.

#### Fresh Lean build of the local division proofs

**VERIFIED within this scope at `6e298179c`.** The two roots
[HasseProbeFile](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeFile.lean)
and [HasseProbePrefix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbePrefix.lean)
and their report imports comprise 128 modules. All compiled on
bakkie into an initially empty private directory with the Lean
version, dependency pins and flags given above. The single queue
resumed after corrections, rebuilding affected modules. We matched
the successful logs to all 128 source hashes. No claimed source
contains `sorry`, `admit` or `native_decide`.

The [scoped driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_lean.py)
returned zero. It found 4,213 stored entries, 4,207 distinct
declarations and 2,586 theorem entries. All 31 requested
`#print axioms` reports matched. Across the declarations, including
private and generated ones, the union was `propext`,
`Classical.choice` and `Quot.sound`. The new `resume_totals`
calculation used no axioms. The driver counted 4,148 declarations
eligible for independent kernel replay and 59 recursive companions.
This audit did not perform that separate replay.

* `Probes.file_receipt` identifies the local instruction word 793
  throughout each slice for all 196 probes. It gives the exact
  number of column transfers and derives the return fields from
  the resulting six bit lists. `Probes.resume_totals` checks the
  per-slice physical counts in sample 3 and the combined bakkie gain.
* The [border characterization](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapBorders.lean)
  and [unsorted window test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapWindowTest.lean)
  from nibbles compiled in this closure. [The maximum endpoint test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapFrontier.lean)
  gives the equivalent criterion used in the sorted sweep. Given
  a successful prior count, valid windows and a whole gap,
  `Transfer.Scan.restart` adds exactly the slice prefix length.
  The untested suffix remains a maximal gap until the final cut.
* The driver emitted 9,800 predictions, all matching the separate
  Python calculation. After replacing the record label, the 168
  predictions for probes 11, 13 and 14 matched the fresh native logs
  byte for byte. Predictions for 9 and 10 matched the published hashes.
  Predictions alone receive no observation credit.

Dependency repairs included putting the extra step **inside**
each summand of the private unary seek count, resolving the
multiplier's rewind instruction explicitly, and correcting the
Boolean comparison proof. Public counting statements are unchanged.
The [global driver](lean/HasseCoverChecks.lean), the remaining
tranche 94 proofs about live entry and global replay, and the full
machine bound are **UNVERIFIED**. The local proof cannot establish
the dispatch clock or the live file there. Individual observation
from the header to halt remains open.

The private bakkie directory
`~/projects/math/scratch/math-formalize94-187.JKONwnKH/` contains
the per-module logs under `logs/`, the successful queue finish
`phase16.log`, the audit and the native evidence. The public
reproduction commands below need none of those files.

| File | SHA-256 |
| --- | --- |
| Generated `ProbeAudit.lean` | `ed033809dbaa29983941acfd42154d7a2a45cd439bd44a78b4f7c3bc56e55b54` |
| `probe-audit.log` | `0361423a8148ae252ba4cc144c5d6408da25738436b45b105e7c85733c7d6a6c` |
| `transfer-audit-final.log` | `ecdc35d891f194f23f35cb93bcf8994b485f24b8e47fa8ba8424872e227de76c` |

#### Focused tests

All 22 tests listed below passed twice on bakkie, in 76.203 seconds
and again in 36.077 seconds on the final sources. The tests include
corruptions of the source tapes and malformed or replayed records.
The SHA-256 of `final-source-tests.log` is
`748ec98daf77180998ce5dbce329218c062d9183a1d1a7998a179488970b67f5`. Shell syntax passed. The cost script checked 94 size
bindings and fields, 229 definitions and 50 polynomial differences.
The static checker found 871 report modules, three drivers and
4,245 distinct axiom requests, including 1,675 public sample proofs.
These static checks give no Lean verification outside the build
scope.

#### Manuscript

The [source](preprints/hasse-vertex-cover-fpt/paper.tex) and
[four-page PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) now
report the cumulative count, the remaining gaps and the assumption
on the starting tapes. The [preprint notes](preprints/hasse-vertex-cover-fpt/README.md)
retain the detailed one-edge predictions. Two runs in separate clean
directories produced identical PDFs with Tectonic 0.17.0 using
`SOURCE_DATE_EPOCH=1797292800 tectonic --only-cached --untrusted paper.tex`.
The host's Fontconfig emitted warnings about generic family names.
TeX reported no errors or layout warnings. All 14 fonts were
embedded. The extracted counts and the final page were checked.

| File | SHA-256 |
| --- | --- |
| TeX | `83c96184b9e88baadb19c7fd56bb4b1258bb2a4ab49ab22286e74fc5ea16feb1` |
| PDF | `d476661fcba2df0f91a20d80a5967cc29f020b35e841b98e64dd53134d6f0375` |

#### Reproducing the bakkie checks

Run from the [counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
in a clean checkout. Set `work` to the absolute path of a fresh
private directory. Use Python with assertions enabled. The bakkie run used Python 3.14.10
and GCC 16.2.1. The two independent reconstructions can read the same
initial stream. The saved files are created exclusively.

```bash
set -euo pipefail
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -Wall -Wextra -Werror -mavx2 check_div_gap.c -o "$work/check_div_gap"
python3 -B check_gap_order.py --end 49 --save "$work/ordered90"
for i in 8 9 10; do
  nice -n 8 python3 -B check_div_gaps.py "$work/check_div_gap" --later \
    --first "$i" --end "$((i+1))" --jobs 12 > "$work/job$i.log"
done
python3 -B check_probe_checkpoint.py "$work/ordered90" --first 8 --end 9 \
  --logs "$work/job8.log" --save-base "$work/probe10.txt" --save "$work/rebuilt.txt"
python3 -B check_probe_resume.py "$work/probe10.txt" "$work/job8.log" \
  --first 8 --end 9 --save "$work/probe11.txt"
cmp "$work/rebuilt.txt" "$work/probe11.txt"
python3 -B check_probe_checkpoint.py "$work/ordered90" --first 8 --end 10 \
  --logs "$work/job8.log" "$work/job9.log" --save "$work/combined.txt"
python3 -B check_probe_resume.py "$work/probe10.txt" "$work/job8.log" "$work/job9.log" \
  --first 8 --end 10 --save "$work/probe13.txt"
cmp "$work/combined.txt" "$work/probe13.txt"
python3 -B check_probe_checkpoint.py "$work/ordered90" --first 8 --end 11 \
  --logs "$work/job8.log" "$work/job9.log" "$work/job10.log" --save "$work/full.txt"
python3 -B check_probe_resume.py "$work/probe10.txt" "$work/job8.log" "$work/job9.log" \
  "$work/job10.log" --first 8 --end 11 --save "$work/probe14.txt"
python3 -B check_probe_resume.py "$work/probe13.txt" "$work/job10.log" \
  --first 10 --end 11 --save "$work/next.txt"
cmp "$work/full.txt" "$work/probe14.txt"
cmp "$work/next.txt" "$work/probe14.txt"
python3 -B check_final_order.py "$work/probe14.txt" --end 4
python3 -B check_probe_checkpoint.py "$work/ordered90" --first 11 --end 11 \
  --save-base "$work/recover11.txt"
cmp "$work/recover11.txt" "$work/probe14.txt"
export HASSE_DIV_EXE="$work/check_div_gap"
python3 -B check_verify_phases.py -v InputTests.test_source_scope_and_membership \
  ReceiptTests.test_{live_div_gaps,final_order,final_probes,final_reconciliation,final_cuts} \
  ReceiptTests.test_{probe_batches,probe_resume,resume_logs,probe_advance,gap_borders} \
  ReceiptTests.test_{probe_progression,sample_two_restart,probe_checkpoint,probe_inverse} \
  ReceiptTests.test_{resume_tapes,probe_schedule_cli,probe_cuts,div_receipts,div_bits} \
  ReceiptTests.test_{probe_lean,published_probe_counts}
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
```

For the [scoped Lean audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_lean.py),
set `LEAN_PATH` initially to the nine pinned package library directories
only and use the Lean binary at the repository pin. The order respects
the imports. Independent modules can be compiled in any order. Keep
the fresh objects, compiler logs and the generated driver together.

```bash
mkdir "$work/objects" "$work/logs"
export LEAN_PATH="$work/objects:$LEAN_PATH" LEAN_NUM_THREADS=2
python3 -B check_probe_lean.py --order > "$work/paths.txt"
python3 -B check_probe_lean.py --driver > "$work/ProbeAudit.lean"
while IFS= read -r path; do
  name=$(basename "$path" .lean)
  lean -M49152 -j2 --trust=0 -DwarningAsError=true --root="$(dirname "$path")" \
    -o "$work/objects/$name.olean" "$path" > "$work/logs/$name.log" 2>&1
done < "$work/paths.txt"
lean -M49152 -j2 --trust=0 -DwarningAsError=true --root="$work" \
  "$work/ProbeAudit.lean" > "$work/probe-audit.log" 2>&1
python3 -B check_probe_lean.py --check "$work/probe-audit.log"
for pair in 11,8 13,9 14,10; do
  grep "^ProbeReturn ${pair%,*} " "$work/probe-audit.log" | \
    sed 's/^ProbeReturn /Division /' | cmp - "$work/job${pair#*,}.log"
done
```

## Tranche 93 resumed sample divisions

**PARTIAL, UNVERIFIED.** The branch and pull request fetched on
nibbles agreed at `2ef69adf5ae1ac390da32795cee675a0ee11bd47`. The
requested reset left the existing worktree clean. The first three
checkpoints are `6274b79547`, `ff7af545cb` and `e48e3c6605`.

### First native result

Starting at index 4 of the later schedule, the 56 slices of
sample probe 6 passed. The two sources supplied 191,963,553,096
page pairs, 1,232 further vector pairs and 13,819 further bit
pairs. This added 1,572,565,427,291,643 positions in the subtraction
of sample 1. The [incremental check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
used the two previous complement digests and counts. It gave
38,033,871,266,849,928 distinct positions before the two-term
stop and 43,159,292,610,161,880 through first halt. These checks
share control within each slice and start at calculated states.

| Intermediate result | SHA-256 |
| --- | --- |
| Probe 6 log | `6adfd107e24002ad38e4a5cb6173447428933e76e5056ee47721ae9bdb8e944a` |
| First 6,782 remaining gaps | `b9d299f162f14010226fd9f98a46fdc5485d8446997e667348a9f41944e8b8e3` |
| All 72,977 remaining gaps | `dfdc9a4825e4a0a4b39397ddc5f6001d7ec28a01cf486ca29cd6b6c56e35a499` |

### Ordered selection and bit addresses

The next five checkpoints are `838b879f90`, `43d5bef656`, `b9888552a3`,
`ba9863ac08` and `54f7be3499`. **All nine new Lean modules are
UNVERIFIED.** The machine and the headline statements are unchanged.

The [restart schedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeResume.lean)
uses zero-based job indices. Job $j$ takes probe
$4\lfloor j/3\rfloor+(j\bmod 3)+1$, skipping the first probe of
each sample. Splitting at a completed prefix preserves the order
of the slices and separates their volumes. For a clock $i$ in a
probe $[a,b)$ cut into $s$ pieces, the proposed [inverse](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeInverse.lean)
recovers the slice as

$$\left\lfloor\frac{(i-a+1)s-1}{b-a}\right\rfloor.$$

The correction accounts for rounding each cut down. A second
division recovers the page number, then the vector and bit.
The guard rejects clocks between probes and after the last one.

* The [ordered reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderedSelection.lean)
  skips other packets, checks the full frequency of the requested
  word and consumes a matching interval once. The [converse](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSelectionOrder.lean)
  would identify success with a subsequence of exact endpoints and
  individual agreement on every requested interval. This uses a
  table that decodes to the live words at spaced, reachable cuts.
* [Probe order](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeOrder.lean)
  would make membership of all whole gaps sufficient for the order
  condition. Given [strict unit runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeDispatch.lean)
  at the affected dispatch clocks, each sample supplies the words
  for all its selections. Empty selections need no run.
* The [ledger](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeLedger.lean)
  transfers a successful selection on the sample table to any
  prefix of that selection in the global complement. Earlier
  errors must still fail. The [action proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeActions.lean)
  identifies one probe and bit pair at each new position and
  the ordered digits $[1,1,3,3]$ of word 793.
* For [sample 1](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleRestart.lean)
  the hypotheses are an accepted unit run at the aligned dispatch,
  a successful previous interval count and membership of probes
  6 and 7 as whole gaps. The proposed result derives the endpoint
  bounds from the count, obtains reachability through the last cut
  from the run and gives the new count, two fewer gaps, the exact
  filtered list and equivalence of the old and extended prediction
  tests. It establishes none of the three hypotheses for this
  input. A grouped check supplies no native observation credit.

The [driver](lean/HasseCoverChecks.lean) starts with the 980
sample gaps after the first probes. It removes the four previously
credited later probes, tests probes 6 and 7 together, and compares
the one-at-a-time and bulk selections through the end of the
schedule. Repeating a request, reversing two probes, retrieving
an earlier probe and asking for word 923 must all fail. The
[output check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires 143 `PairedProbeResume` lines per stop, including future
selections. These are grouped predictions.

### Checks independent of the new native counts

The [Python comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py)
matched direct and chained seeks at all 9,996 cuts in 196 sample
probes. Each direct seek starts at the division dispatch. Each
chain carries the label and all six tapes from one cut to the next.
The tape comparison includes the one beneath the leading zeros
on both the factor and saved divisor. The inverse matched nine
positions per slice in 9,800 slices, including both sides of
page and vector boundaries. It rejected clocks immediately outside
each interior.

**77 distinct focused tests passed.** The 76-test run comprised
the [tranche 92 selection](#reproduction-and-handoff-for-tranche-92)
plus `ReceiptTests.test_probe_resume`, `ReceiptTests.test_resume_logs`
and `ReceiptTests.test_resume_tapes`. A five-test run repeated
those three and the source membership check, and added
`ReceiptTests.test_probe_inverse`. The negative tests include a
changed buried bit with the same summary, a wrong word at the
last slice, missing or reordered logs and a false remaining count.
Synthetic records exercise rejection only. The full Python suite
was not run.

| Predicted driver lines | SHA-256 including line feeds |
| --- | --- |
| 9,996 `PairedProbeCut` | `ba41abc8b45720e181c74bf85517732f01158a964b2c0d70b22ba6c06dd01284` |
| 143 `PairedProbeResume` | `7669ff6e788ebac0d55c98b4821ac8233473d4193e85ec443818f6a5ce29fcd4` |
| 286 `PairedProbeResume` | `bcd8d4120809fc368dc975c19ce42013b6b0d288d11d0eb95d02cf69c6fb720b` |

### Two completed interiors in sample 1

The second [native run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
passed all 56 slices of probe 7. Together the 112 slices checked
455,023,327,976 pairs of 8,192-bit pages, 1,400 additional pairs
of 256-bit vectors and 19,867 additional bit pairs. Both intervals
precede the two-term stop. The endpoints below are zero-based
and the right endpoint is excluded.

| Probe | Scan | Start | End | Positions |
| ---: | --- | ---: | ---: | ---: |
| 6 | Subtraction | 34373619056209474536383027369601 | 34373619056209476108948454661244 | 1,572,565,427,291,643 |
| 7 | First rewind | 39801032591400444126453579239617 | 39801032591400446281439255105633 | 2,154,985,675,866,016 |

The [full replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py)
reconstructed both unions from the original prefix, windows, short
gaps and native logs. At each stop it checked 1,568 first-probe
and 336 later sample slices. Only first halt includes the 224
final slices and four suffix records. The CLI measures additions
since tranche 90. Subtracting tranche 92's cumulative 5,707,841,460,591,566
and 10,833,262,672,440,743 respectively gives **3,727,551,103,157,659**
new positions at either stop. The 59 division interiors now account
for 34,539,335,352,755,556 checked positions through first halt.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 40,188,856,942,715,944 | 45,314,278,286,027,896 |
| Missing positions | 3,256,448,121,114,689,218,439,037,414,883,488 | 54,806,021,878,359,603,221,385,203,299,809,989 |
| Maximal gaps | 6,781 | 72,976 |
| Row padding | 1,800 | 30,294 |
| Probe interiors | 545 | 10,039 |
| Between windows | 851 | 15,097 |
| Outside arithmetic passes | 3,585 | 17,546 |
| One run | 2,372 | 40,910 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,840 |
| Runs summed over all gaps | 13,908,195,398,518,720,413 | 625,957,326,859,769,239,106 |
| Runs in probe interiors | 856 | 46,826 |

The order, frequency and run digests matched at both stops. All
51,181 runs in 10,098 original interiors matched the grouped
[scan replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py).
The rebuilt result was byte-identical to the incremental result.
Removing just the probe 6 line from the previous complement gave
the intermediate file. Removing just probe 7 from that file gave
the new stream. Its first 3,332,761 bytes are the two-term stream,
out of 71,732,174 bytes through first halt.

Of the 974 [sample gaps](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sample_order.py),
588 are padding, 245 lie between windows and 141 are probe
interiors spanning 221,731,725,248,587,827 positions. Samples
0 and 1 and the [final division](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_order.py)
each have just 12 padding gaps and five between windows. The
final division still has 131,991 tile runs and all 8,414 masks.
There are 9,898 product interiors left. The first gap still starts
at 10,774,942,793,723,948. Individual observation through halt
remains open.

The jobs overlapped. The full replay read the last log through a
pipe after the native job exited successfully. Its time includes
the wait. All listed jobs exited with code zero.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Probe 6 | 572.28 | 51,916 |
| Probe 7 | 1,167.03 | 51,568 |
| Incremental audit of both | 1.64 | 178,004 |
| Full ordered replay | 1,153.12 | 313,860 |
| 76 focused tests | 718.17 | 204,364 |
| Five focused tests | 8.69 | 42,740 |
| All cuts and driver predictions | 20.80 | 31,104 |

| File or stream | SHA-256 including final line feed for text |
| --- | --- |
| Native executable | `3db0e7109f16d42b615bd0234f5c76a7ffb15efbdd3b085a38f0c9446c5fd680` |
| Probe 7 log | `beb89818a8cb7ad504b03ce8a9d93f54e0a7300fe59fc63f3dd637cd3cce348e` |
| Incremental audit log | `ed6e09e031a0c1fb1fb1f53f6e07cdb7784fbf2e402776441fecb7d00988853f` |
| Full replay log | `ebc565e5c655d545046ead7331703854defbc4fbaeb308afc413435153c64dd9` |
| First 6,781 ordered gaps | `34eae30142acd6051a60a294f01a772f0b0288dafd10a64cbd4a20732003822e` |
| All 72,976 ordered gaps | `ced3273ad682b94ee88f0c92b08120484a456540011135f640c60776ac40c364` |

### Reproduction and handoff for tranche 93

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), set `work` to a fresh private
directory. Use `prev` for the [tranche 92 outputs](#reproduction-and-handoff-for-tranche-92).
Its `later4.log` covers job 3. The two files below use the **starting**
index in the new directory. Keep the [older inputs](#reproduction-and-handoff-for-tranche-91),
including the original `ordered90`, the eight first-probe logs and the
168 records called `later91`. The commands used Python 3.12.3 and
GCC 13.3.0 on nibbles with assertions enabled.

```bash
set -eu
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
for i in 4 5; do
  nice -n 10 python3 -B check_div_gaps.py "$work/div" --later \
    --first "$i" --end "$((i+1))" --jobs 14 --parts 56 > "$work/later$i.log"
done
nice -n 10 python3 -B check_probe_resume.py "$prev/all.txt" \
  "$work/later4.log" "$work/later5.log" --end 6 --save "$work/double.txt" > "$work/double.log"
nice -n 10 python3 -B check_probe_replay.py "$ordered90" \
  --first-logs "$log83" "$log84" "$log85" "$log86" "$log87" "$log88" "$log89" "$log90" \
  --later-logs "$later91" "$prev/later4.log" "$work/later4.log" "$work/later5.log" --end 6 \
  --final-logs "$prev/final.log" "$prev/scan2.log" "$prev/scan3.log" --final-end 4 \
  --save "$work/replay.txt" > "$work/replay.log"
cmp "$work/double.txt" "$work/replay.txt"
sha256sum "$work/div" "$work/later4.log" "$work/later5.log" "$work/double.log" "$work/replay.log" "$work/replay.txt"
head -n 6781 "$work/replay.txt" | sha256sum
python3 -B check_final_order.py "$work/replay.txt" --end 4
python3 -B - <<'PYTHON'
from collections import Counter
from hashlib import sha256
from check_probe_resume import dispatch
from check_probe_slices import predictions, restarts
print(Counter(dispatch(p)[-1] for p in range(196)))
for group in (predictions(), restarts(False), restarts(True)):
    rows = list(group)
    print(len(rows), sha256(("\n".join(rows)+"\n").encode()).hexdigest())
PYTHON
export HASSE_DIV_EXE="$work/div"
nice -n 12 python3 -B check_verify_phases.py -v InputTests.test_source_scope_and_membership \
  ReceiptTests.test_probe_inverse ReceiptTests.test_resume_logs \
  ReceiptTests.test_resume_tapes ReceiptTests.test_probe_resume
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 2ef69adf5ae1
```

For the next job use `--later --first 6 --end 7`. This is probe
9 in sample 2, the subtraction at
$[50655859661782383306594682979649,50655859661782384296739861697126)$.
Append the log in schedule order to both audits, with `--end 7`.
The incremental audit starts from the same tranche 92 stream and
the full audit still starts from `ordered90`. Use fresh save paths.

Shell syntax and the static cost audit passed for 94 size bindings
and fields, 229 definitions and 50 polynomial differences. The
static source check covered **853 modules and three drivers**. It
found no forbidden proof tokens outside comments and strings and
counted 4,199 distinct axiom requests, including 1,637 public sample
proofs. The nine new modules account for 20 requests. Two existing
lemmas became public and were added to the audit.

**No fresh Lean build, kernel replay, axiom audit or Lean execution
ran on nibbles.** Half the physical RAM of 32,386,536 KiB is below
the required 24 GiB cap. The coordinator's bakkie receipt at
`9b4c7b7c517d` precedes tranches 89 through 93. Full verification
of the headline theorem, the one-edge clocks and the new replay
remains pending. On bakkie the coordinator should use a fresh
output directory from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Use `-M49152 -j2 --trust=0 -DwarningAsError=true`. Retain both
971-input snapshots, logs, resource measurements, manifest and
headline driver. The headline, halt and execution closures contain
265, 437 and 711 modules. Require only `propext`, `Classical.choice`
and `Quot.sound` in the axiom reports.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) now reports
59 division scans and the new totals. Its SHA-256 is
`3fcb6d145b2f573db94b69fe11bcdae63d233ab02e9556f4ebc6a36d4d12c968`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is still the rebuild
at `7da6eae82cfe`, with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator's PDF rebuild on bakkie remains pending.

## Tranche 92 split division probes

**PARTIAL, UNVERIFIED.** The fetched pull request and branch agreed at
`584d7ac0b9c0bad35f72f20ebe89c3fe37749bdd`. The requested reset left
the existing nibbles worktree clean. The first six checkpoints are
`c56bbc0f17`, `e383cc6b10`, `0d02b43113`, `4b5f3b2b32`, `0ead6473b4`
and `56f006e1c9`.

### Intermediate receipts

The next [sample check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
used `--later --first 3 --end 4 --jobs 14 --parts 56`. The 56
records for probe 5 in sample 1 removed one interval of length
990,145,178,717,270. The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py)
recovered all 51,181 original interior runs. With the eight first
logs and both later logs, `--end 4` gave 36,461,305,971,021,060
distinct positions and 72,982 gaps through first halt.

The [final division](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_probes.py)
comes after the two-term stop. A first run with `--end 2 --jobs 14`
checked probes 10094 and 10095. Supplying that log with
`--final-logs` and `--final-end 2` removed exactly two more intervals
and gave 37,859,176,079,796,903 distinct positions and 72,980 gaps.
The two-term result stayed at 36,461,305,839,558,285 positions and
6,783 gaps. These tests begin at calculated states and share control
and updates within a bit slice. The 4,319-step rewind suffix ran
one instruction at a time.

| Intermediate file | SHA-256 |
| --- | --- |
| Sample 1 probe 5 log | `096ebb77b5bd9f10f2357b5c2d991ed6d10a1a712f3a31efc152dcc946153d0d` |
| 72,982 ordered gaps | `1cf050bf99b7bdee993d95836dd54bb202806e9e47abbf4e0f7189ce4642a2ad` |
| First two final probes log | `b7cb3ad2426dfc6f798a40d01ade62a6780be13d3b3a1ace767343a28bf39e2f` |
| 72,980 ordered gaps | `8ce42e656b14a2ccf5736d32fa4f9f673dce99ebf094aca34a9ba750b193b6a8` |
| Final probe 10096 log | `3c023950254b34eeb4ae3ab00721922f2e02a63e47feda7b18e6c6aebf09a113` |
| 72,979 ordered gaps | `0678949ade45ff49e5434986678aa676649adfbda19ce97a375db3b629fe4535` |

The next run with `--first 2 --end 3` covered the comparison in
the final division. Rechecking the 21 final gaps against the
72,982-line stream and removing the first three final interiors
gave 39,431,741,507,046,384 positions and 72,979 gaps. The audit
checked the original stream digest before filtering.

### Ordered checks in the final division

The [paired index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_index.py)
places the last dispatch at 54784312224218839120425885034145560.
Both operands are $D=\prod_{i=0}^{48}(i!)^2$, of bit length 8,414.
The four probes lie in rows before the first nonzero factor bit.
The comparison and subtraction pass the low digits before their
probes. Both rewinds reach them inside their gaps.

The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_probes.py)
splits the zero part of each gap into 56 slices. On a rewind it
leaves one zero for the literal suffix so the native loop can
stop strictly inside both source runs. The suffix reads that zero
and bits 8413 through 4096 of $D$, in descending order. For bit
$b$ the expected word is $793+130b$. The first zero joins the
preceding run. Each rewind has 2,149 maximal runs, including the
prefix. Each forward scan has one.

The [receipt check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_receipts.py)
regenerates each request, checks the source and destination tapes,
and compares the complete label and six tapes after chained and
direct seeks. It checks the split against a seek from the row
entry. Literal replay compares every suffix word with the index
and digit formula, then checks the exit state. A missing tail
record fails even for a forward scan with zero literal steps.
The ordered runs must match exactly before an interval can leave
the complement. Log validation alone cannot prove a process ran.

The [order check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_order.py)
also reads the gaps outside the probes. It constructs a row for
zero incoming and outgoing remainder directly from the bits of $D$.
The comparison ends with word 28 and each other scan ends with 5.
It checks 136,291 runs in 18 repeated or clipped tiles, 12 padding
pieces and 8,414 mask entries covering 32,765 rows. Each mask must
give the correct consecutive proper prefixes of $D$. Repetition
must stop before a nonzero factor bit. These grouped comparisons
share the Python token decoder and give no individual credit.

### Conditional Lean source for tranche 92

Checkpoints `bcab74c073`, `f163cb98ea`, `9491c64ab2` and
`f685401811` follow the intermediate record at `1a78647c64`.
Seven new modules extend the proposed replay. The machine
definitions and headline statement are unchanged.

* [Split runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSplitInterior.lean)
  join a repeated word to a literal tail, including a split inside
  a run. A successful live comparison would imply all adjacent
  constant checks and the literal check. [Final scans](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinalProbes.lean)
  specify the four intervals, cuts, suffix and operand.
* [Packet matching](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketInterior.lean)
  requires the exact endpoints and ordered runs from single-row
  packets. [Accounting](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinalLedger.lean)
  identifies the union of the slices and suffix with the selected
  whole gaps. Empty suffixes add nothing. The retained packets
  would give exactly the ordered blocks of a fresh replay.
* [Compiled actions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinalActions.lean)
  relate the digit to the ordered actions `[1,1,3,3]` or
  `[2,1,4,3]` at each selected clock. [Completion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinalCompletion.lean)
  replaces selected packets by digit lookup and preserves the old
  prediction elsewhere. An incorrect earlier submission still fails.
* [The five intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiveInteriors.lean)
  use one collection on the **entire** previous complement. Given
  the old count, gap count, valid bounds and a reachable stop, the
  proposed implication requires the frequency test for sample
  probe 5 and all four ordered tests after removing it. Its
  conclusions include the new count, remaining length, ordered
  replay and equivalence of completion to the old individual test.
  The [driver](lean/HasseCoverChecks.lean) exercises separate
  selections on the 980 sample and 21 final gaps. It does not
  establish all hypotheses of the combined result.

The driver checks the final dispatch, operands, direct and chained
seeks, literal suffixes and all five prefixes of the four probes.
It compares packet summaries with both surveys and rejects a
constant rewind, a shortened gap and an absent interval. The
[output check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
expects 228 cut, four tail and five batch lines for the final
division in full mode only. The sample schedule now includes
[four later probes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLaterProbes.lean)
among six selections per stop. These are grouped tests in source.
No Lean output was obtained on this revision.

### Five more individual checks on whole gaps

The five intervals below are half open. Absolute clocks start at
the header. The [native code](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
tested two source bits at each of 6,115,566,390,557,809 positions.
The two literal tails added 8,638 positions. Each tail contained
2,168 instances of 923 and 2,151 of 793. The 280 new native slices
used 746,529,100,296 pairs of 8,192-bit pages, 3,584 more pairs
of 256-bit vectors and 15,473 remaining bit pairs. Control and
height updates are shared within a slice. These starts are
calculated independently of a continuous run.

| Probe | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 5 | Sample 1 final rewind | 28946205521018504946312475499585 | 28946205521018505936457654216855 | 990,145,178,717,270 |
| 10094 | Subtraction | 54786121362062710699168110292091009 | 54786121362062710699575835222191744 | 407,724,930,100,735 |
| 10095 | First rewind | 54791548775597901668758180843961025 | 54791548775597901669748326022636133 | 990,145,178,675,108 |
| 10096 | Comparison | 54796976189133092638348251395831041 | 54796976189133092639920816823080522 | 1,572,565,427,249,481 |
| 10097 | Final rewind | 54802403602668283607938321947701057 | 54802403602668283610093307623524910 | 2,154,985,675,823,853 |

The [audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py)
recomputed the union at both stops from the original prefix,
windows, short gaps and validated probe records. It read 1,568
first-probe and 224 later sample records at each stop. The
224 final-division records and four suffix lines apply only to
first halt. The CLI counts additions from tranche 90. Subtracting
the previous 4,717,696,281,874,296 gives **6,115,566,390,566,447**
new positions here. The 57 division interiors together account
for 30,811,784,249,597,897 positions.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 36,461,305,839,558,285 | 41,586,727,182,870,237 |
| Missing positions | 3,256,448,121,114,689,222,166,588,518,041,147 | 54,806,021,878,359,603,225,112,754,402,967,648 |
| Maximal gaps | 6,783 | 72,978 |
| Row padding | 1,800 | 30,294 |
| Probe interiors | 547 | 10,041 |
| Between windows | 851 | 15,097 |
| Outside arithmetic passes | 3,585 | 17,546 |
| One run | 2,374 | 40,912 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,840 |
| Runs summed over all gaps | 13,908,195,398,518,720,415 | 625,957,326,859,769,239,108 |
| Runs in probe interiors | 858 | 46,828 |

The original two order digests and four frequency and run digests
matched. The [interior replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py)
agreed with all 51,181 runs in 10,098 original interiors. Deleting
just the five complete lines above from the previous 72,983-line
result reproduced every surviving byte. The two-term stream forms
the first 3,332,977 bytes of the 71,732,390-byte first-halt stream.
The first gap remains $[10774942793723948,24752891320555455)$.
The shortest remaining gap through halt has 601,865,012,830,601
positions.

* The [sample comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sample_order.py)
  matched 976 gaps. These consist of 588 padding gaps, 245 between
  windows and 143 later interiors spanning 225,459,276,351,745,486
  positions.
* The final division has 12 padding gaps and five gaps between
  windows. The order check matched the remaining 131,991 tile runs
  and all original masks. The 17 intervals span
  21,709,654,140,763,884,883,265,966,964,936 positions.
* The product passes still have 9,898 interiors. No gap outside
  the division probes was removed.

### Reproduction and handoff for tranche 92

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), use a
fresh private `work` directory and keep assertions enabled. The
[tranche 91 commands](#reproduction-and-handoff-for-tranche-91)
identify `ordered90`, the eight earlier logs and the 168-line
`later.log` used here as `later91`. Retain the 72,986-line
`ordered90` as the input even after a successful audit. The
following commands use Python 3.12.3 and GCC 13.3.0 on nibbles.

```bash
set -eu
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --later --first 3 --end 4 --jobs 14 --parts 56 > "$work/later4.log"
nice -n 10 python3 -B check_final_probes.py "$work/div" --end 2 --jobs 14 > "$work/final.log"
for i in 2 3; do
  nice -n 10 python3 -B check_final_probes.py "$work/div" --first "$i" --end "$((i+1))" --jobs 14 > "$work/scan$i.log"
done
nice -n 10 python3 -B check_probe_replay.py "$ordered90" \
  --first-logs "$log83" "$log84" "$log85" "$log86" "$log87" "$log88" "$log89" "$log90" \
  --later-logs "$later91" "$work/later4.log" --end 4 \
  --final-logs "$work/final.log" "$work/scan2.log" "$work/scan3.log" --final-end 4 \
  --save "$work/all.txt" > "$work/all.log"
python3 -B check_final_order.py "$work/all.txt" --end 4
sha256sum "$work/div" "$work/scan3.log" "$work/all.log" "$work/all.txt"
head -n 6783 "$work/all.txt" | sha256sum
python3 -B - <<'PYTHON'
from hashlib import sha256
from check_final_probes import predictions, tails, batches
from check_probe_slices import batches as samples
for group in (samples(False), samples(True), predictions(True), tails(True), batches(True)):
    rows = list(group)
    print(len(rows), sha256(("\n".join(rows)+"\n").encode()).hexdigest())
PYTHON
export HASSE_DIV_EXE="$work/div"
nice -n 12 python3 -B check_verify_phases.py -v \
  ReceiptTests.test_final_reconciliation ReceiptTests.test_final_order \
  ReceiptTests.test_final_cuts ReceiptTests.test_final_probes
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 584d7ac0b9c0
```

**73 distinct focused tests passed.** The 72-test run used the
[previous selection](#reproduction-and-handoff-for-tranche-91)
with `ReceiptTests.test_final_cuts`, `ReceiptTests.test_final_probes`
and `ReceiptTests.test_final_order` appended. The separate four-test
run above included the new reconciliation test, which regenerates
all 21 gaps and removes a forward scan and a rewind with simulated
records. Other negative tests swap two words while preserving the
histogram, change a mask or divisor, or repeat a row across the first
nonzero factor bit. The full Python suite was not run.

The jobs overlapped. The audit read the last log through a pipe
after the native process finished successfully. Its elapsed time
includes the wait. Later checks on the generated requests and
full tape states ran during validation of the saved logs.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Sample probe 5 | 323.24 | 52,288 |
| Final probes 10094 and 10095 | 536.44 | 21,212 |
| Final probe 10096 | 544.04 | 21,252 |
| Final probe 10097 | 829.21 | 21,484 |
| Full ordered audit | 821.07 | 314,596 |
| 72 focused tests | 576.03 | 201,320 |
| Four final-division tests | 74.26 | 50,880 |

SHA-256 includes the final line feed for text. The last five
digests describe Python predictions for the driver.

| File or stream | SHA-256 |
| --- | --- |
| Native executable | `3db0e7109f16d42b615bd0234f5c76a7ffb15efbdd3b085a38f0c9446c5fd680` |
| `scan3.log` | `2ad9273dfadf26f60396ef78f093e3ef2bce9b7ce7a96b3eb41025cb9973171d` |
| `all.log` | `6a2ab92843f96d80e2e12f38ba228f9bfad2b0d819fac58e5ba7769c54443cf6` |
| First 6,783 ordered gaps | `5060774b9f14639c5759a9e8f540e858caeb7de83c899ae37bda967b71b9091a` |
| All 72,978 ordered gaps | `24947d82d6e34af35bbc89d7982136af609e295c615f72100a74af7b31157a56` |
| Six `PairedProbeBatch` lines | `661fc5a31ff04aa8f2ef3ad84ff2eb46daf8d7ced8afc3640e77495be18246ea` |
| Twelve `PairedProbeBatch` lines | `f918990ee3b9dc1f0a9bb97d67fb9cdf0fa8aa5b94111577d4697e8f50cb8735` |
| 228 `PairedFinalCut` lines | `f189a99f339f3aa0d35f7bbf7ec2c33be6c0bdd937507d924f82a30cb94a0cd1` |
| Four `PairedFinalTail` lines | `7629b56790efe2895812d3acb659f52f670c51ebe67ff0f25d4f2cc18773db9c` |
| Five `PairedFinalBatch` lines | `47579467874f80c451cd78592e0119f8148e3673d3f1408ca2d4a93c5b348ec0` |

Resume with `--later --first 4` and an exclusive end. The next
probe is 6 in sample 1, a subtraction at
$[34373619056209474536383027369601,34373619056209476108948454661244)$.
Append later logs in schedule order and keep all three final logs
with `--final-end 4`. Use a fresh save path.

Shell syntax and the static cost check passed for 94 size bindings
and fields, 229 definitions and 50 polynomial differences.
The static source check passed for 844 modules and three drivers,
with 4,177 distinct axiom requests including 1,615 public sample
proofs. It found no prohibited proof tokens outside comments and
strings. These are source counts only.

**No fresh Lean build, kernel replay, axiom audit or Lean execution
ran here.** Half of the 32,386,536 KiB physical RAM on nibbles
is below the required `-M24576`. The bakkie receipt at
`9b4c7b7c517d` predates tranches 89 through 92. The headline
theorem, one-edge clocks and grouped replay remain unverified.
On bakkie the coordinator should use a fresh output directory from
the repository root with `-M49152 -j2 --trust=0 -DwarningAsError=true`.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep both 961-input snapshots, logs, resource measurements,
manifest and headline driver. The headline, halt and execution
closures contain 265, 437 and 708 modules. Require only
`propext`, `Classical.choice` and `Quot.sound` in the axiom reports.

The updated [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) has SHA-256
`bd49e84d785ba630320104a7b753fbf9023ce278cfbfb7da8bbf74e5109c8e09`. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
remains at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
A rebuild and page check are pending on bakkie.

## Tranche 91 later division probes

**PARTIAL, UNVERIFIED.** The fetched branch and PR #187 agreed at
`04f504953d857049e74dda61b8d2c60cc1fbd9ef` on nibbles. The requested
reset left the existing worktree clean. The source checkpoints are
`276334013c`, `f8e2660e6b`, `816198aff4`, `991e4099fb`, `70fa9c69b2`,
`7af6f644f2`, `d951c134b3`, `3d68f72290`, `150b5c2884`, `b1968df7bd`
and `e77029c89c`. The machine definitions and headline statement
are unchanged.

### Four probe interiors in sample zero

The [native checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c) tested both source
bits at **4,717,696,281,874,296** new positions on empty input.
These three maximal gaps complete the four probe interiors of
sample 0. Its first probe, a final rewind, was already covered.
The 12 padding gaps and five gaps between windows in this sample
remain. Clocks start at the header and right endpoints are excluded.

| Probe | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 1 | Subtraction | 7236551380254626586030268019521 | 7236551380254627576175446736580 | 990,145,178,717,059 |
| 2 | First rewind | 12663964915445596176100819889537 | 12663964915445597748666247180969 | 1,572,565,427,291,432 |
| 3 | Comparison | 18091378450636565766171371759553 | 18091378450636567921157047625358 | 2,154,985,675,865,805 |

The 168 new slices used 575,890,659,344 page pairs of 8,192 bits,
1,960 more vector pairs of 256 bits and 26,488 remaining bit pairs.
The checker rereads two separate zero pages on every use. An
`objdump` check of the executable found 64 memory-source `vpor`
instructions in the full-page loop, interleaving all 32 offsets
of each page. The local executable had SHA-256
`3db0e7109f16d42b615bd0234f5c76a7ffb15efbdd3b085a38f0c9446c5fd680`.

The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py) calculates the entry state
and compares each returned state with a seek. Control and stack
height updates are shared within a slice. These tests give neither
a continuous execution to halt nor an independent scalar dispatch
at every clock.

The prefix audit matched the recorded hashes of all eight earlier
native logs. The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py)
checked 1,568 earlier and 168
new records in order at both stops. The 52 probes account for
24,696,217,859,031,450 distinct positions. Starting with the
continuous prefix and the previous windows and short gaps, the
audit recomputed the union after each new probe. The complement
lost precisely the requested whole intervals.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 35,471,160,660,841,015 | 35,471,160,792,303,790 |
| Missing positions | 3,256,448,121,114,689,223,156,733,696,758,417 | 54,806,021,878,359,603,231,228,320,793,534,095 |
| Maximal gaps | 6,784 | 72,983 |
| Row padding | 1,800 | 30,294 |
| Probe interiors | 548 | 10,046 |
| Between windows | 851 | 15,097 |
| Outside arithmetic passes | 3,585 | 17,546 |
| One run | 2,375 | 40,915 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |
| Runs summed over all gaps | 13,908,195,398,518,720,416 | 625,957,326,859,769,243,409 |
| Runs in probe interiors | 859 | 51,129 |

The first gap remains $[10774942793723948,24752891320555455)$.
Of the 977 remaining sample gaps, 588 are padding, 245 are between
windows and **144 are later probe interiors**. Those interiors span
226,449,421,530,462,756 positions. The next is probe 5 in sample 1
at $[28946205521018504946312475499585,28946205521018505936457654216855)$.
The 21 gaps in the final division are separate.

### Recovering the ordered surveys

The [decoder](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_order_tables.py) worked from the
[saved stream](#tranche-90-first-probes-and-ordered-gap-replay) of 72,986
ordered gaps. It counted words and runs in periodic pieces, affine
tiles and strips of dispatch masks, merging like words at joins
inside each gap. For a stationary negative prefix the two sign
runs change length by one per row. Summing the endpoint counts as
an arithmetic progression avoids materializing a full-width integer.

* Reinserting the 49 first probes as single runs of word 793 gave
  the original 6,836 and 73,035 intervals. Both order hashes and
  all four published frequency and run hashes matched. A separate
  row-by-row comparison matched the two saved survey tables,
  including every nonzero bin and both endpoint words.
* The [six-tape replay and arithmetic](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py)
  agreed with every ordered pair of word and length in **51,181 runs
  across 10,098 interiors**, including the 600-interior prefix.
  The [random access reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_order_words.py) also
  returned both ends of each run and missed at each exclusive
  endpoint. A run of length one requests the same word twice.
* Each later interval had to match a whole sample interior with
  one run of word 793. Removing three such lines preserved all
  remaining bytes. The two-term result is a 3,333,084-byte prefix
  of the 71,767,329-byte first-halt result. The [unit comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sample_order.py)
  matched every ordered row in the 977 retained sample gaps, spanning
  1,063,773,052,897,430,585,729,453,907,763,615 positions.

The grouped checks use parts of the same Python machine model.
They add no individual observations. Matching log contents alone
cannot establish that the native process ran.

### Conditional Lean source for tranche 91

Nine small modules extend the proposed checks. The following
implications are written in Lean and await a build.

* [Cuts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeCuts.lean) relate adjacent intervals to
  a successful live scan. Direct and chained seeks to the same cut
  would have the same semantic configuration. [Bit lookup](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeBits.lean)
  assigns a unique slice, page reuse, vector and bit to each clock
  inside the interval. With a successful band read and one run of
  word 793, it relates that address to a compiled edge with actions
  `[1,1,3,3]`.
* [Gap accounting](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapBatch.lean) counts distinct whole
  gaps when bounded slices cover their union, even with overlap or
  repetition. [Probe batches](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeBatch.lean) specialize
  this to distinct probe numbers below 196. [Later probes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLaterProbes.lean)
  enumerate the 147 nonfirst probes by $4\lfloor j/3\rfloor+(j\bmod 3)+1$.
* [Selection](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketSelection.lean) asks for the full
  count of 793 at **each** requested pair of endpoints. An absent
  interval fails. For a strict collection on the actual gaps, this
  test would imply membership and the individual constant-word
  test. [Reuse](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeCompletion.lean) assumes a reachable
  stop, a valid earlier count and bounded intervals. For any confirmed
  selection of distinct probes, filtering the packets would give
  exactly the ordered blocks of a fresh replay. Completing the
  enlarged schedule would still require all prior predictions to
  pass. This replaces separate gap membership and word assumptions
  with an executable test whose acceptance remains open.
* [Strict replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInteriorPackets.lean) compares bounded
  packets with a successful live traversal of the bands. Equality of
  expanded words would imply equality of the [compact runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCanonicalRuns.lean)
  if each packet has one row, lengths are positive and adjacent words
  differ. The driver also checks those conditions and compares raw
  tapes. The semantic equality alone does not establish all of them.

The [driver](lean/HasseCoverChecks.lean) checks both sides of each
cut and compares all stacks after direct and chained seeks. The
[Python predictions](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_slices.py) independently
recovered heights and leading zeros for all six tapes at the ends
of 9,800 planned slices at both stops. There are 9,996 distinct
cuts using 32 slices per first probe and 56 per later probe.
Only 1,736 slices have native records.

The driver also starts a strict collection from the header over the
980 sample gaps left by the first probes. It checks selections of
0, 1, 2, 3 and 147 later interiors, plus rejection of a wrong word,
a shortened interval and an absent first probe. The last selection
is a grouped test only. The [output check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
expects 9,996 cut lines in either mode and five batch lines per stop.
The full check includes both stops. No Lean process emitted these
lines here.

### Reproduction and handoff for tranche 91

Use a fresh private `work` directory from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/).
Set `log83` through `log90` to the eight earlier native logs and
`ordered90` to the 72,986-line stream. The [previous commands](#reproduction-and-handoff-for-tranche-90)
give their generation ranges and the ordered replay command. Keep
assertions enabled. Python 3.12.3 and GCC 13.3.0 ran on nibbles.

```bash
set -eu
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --later --end 3 --jobs 14 --parts 56 > "$work/later.log"
python3 -B check_probe_replay.py "$ordered90" \
  --first-logs "$log83" "$log84" "$log85" "$log86" "$log87" "$log88" "$log89" "$log90" \
  --later-logs "$work/later.log" --end 3 --save "$work/ordered.txt" > "$work/cli.log"
sha256sum "$work/later.log" "$work/cli.log" "$work/ordered.txt"
head -n 6784 "$work/ordered.txt" | sha256sum
python3 -B - <<'PYTHON'
from hashlib import sha256
from check_probe_slices import predictions, batches
for rows in (predictions(), batches(False), batches(True)):
    lines = list(rows)
    print(len(lines), sha256(("\n".join(lines)+"\n").encode()).hexdigest())
PYTHON
export HASSE_DIV_EXE="$TMPDIR/div"
nice -n 12 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_missing_or_duplicate_check \
  ReceiptTests.test_interior_digits ReceiptTests.test_interior_receipts \
  ReceiptTests.test_div_bits ReceiptTests.test_probe_schedule_cli \
  ReceiptTests.test_live_div_gaps ReceiptTests.test_div_receipts ReceiptTests.test_probe_cuts \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments ReceiptTests.test_middle_slices \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts ReceiptTests.test_column_fringes \
  ReceiptTests.test_outside_gaps ReceiptTests.test_frequency_receipts \
  ReceiptTests.test_outside_order ReceiptTests.test_column_runs \
  ReceiptTests.test_gap_run_receipts ReceiptTests.test_word_runs ReceiptTests.test_run_receipts \
  ReceiptTests.test_tile_slices ReceiptTests.test_unit_slice_receipts \
  ReceiptTests.test_fringe_order ReceiptTests.test_order_words ReceiptTests.test_gap_order \
  ReceiptTests.test_gap_sample_receipts ReceiptTests.test_sample_order ReceiptTests.test_order_tables ReceiptTests.test_probe_batches
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 04f504953d85
```

To resume, start the next range at `--later --first 3`.
The end is exclusive in the list of later probes. Pass `later.log`
and all subsequent logs in order to `--later-logs`, keeping the
original `ordered90` input. Both the first and later schedules
must pass their exact length and content checks. Use a fresh
`--save` path for each audit.

The jobs overlapped. The prefix audit cached the intervals and
ordered rows and tested the three successive prefixes. Its time
includes waiting for the native job. The final audit read the
complete native log through a pipe after the bit checker exited
successfully. The two audits saved byte-identical gap streams.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Native bit tests | 2,267.52 | 52,360 |
| Prefix audits including the final stream | 1,764.60 | 295,436 |
| Separate comparison with saved surveys | 132.93 | 54,072 |
| Final audit with run boundary checks | 469.60 | 296,396 |
| Focused tests | 481.02 | 200,304 |

The following SHA-256 digests include the final line feed.
The last three describe Python predictions for the Lean driver.

| Stream | SHA-256 |
| --- | --- |
| `later.log` | `89ce066e09625b6c83d1200fcc50944e6d9299ed8d36b672cfa930d58a3f5a86` |
| `cli.log` | `23ddaf8afedf3f58e11dfe00d0ddd8e25e7d57835c779c3db2a4d835c38a8c48` |
| First 6,784 ordered gaps | `bf6a68838f507d32450d92c5f87717f459fe1d521b157c7d09ed2fe5e97eaf7d` |
| All 72,983 ordered gaps | `c20703e38f4fd590a13981e7506d0c7d4ca562cdedb694c10a5a830dd07d35ac` |
| 9,996 `PairedProbeCut` lines | `ba41abc8b45720e181c74bf85517732f01158a964b2c0d70b22ba6c06dd01284` |
| Five `PairedProbeBatch` lines | `899f6e090f508da9091777f5c86dadfc16e5b63db9162f5f12d08ffd899cb68f` |
| Ten `PairedProbeBatch` lines | `319380aec5280e3f6a3949a358e4d5181e24532dd6a0c46c31c1bc6e02034976` |

**69 focused tests passed** in 475.738 seconds. They include all
four scans with injected faults on both tapes, malformed control
fields, missing, reordered and duplicate records, CLI slice defaults
and a shifted run boundary with unchanged word counts, run count
and endpoint words. The full Python suite was not run. Shell syntax
and static cost checks passed for 94 size bindings and fields, 229
definitions and 50 polynomial differences.

The static source check passed for 837 report modules and three
drivers, with 4,157 distinct axiom requests including 1,595 public
sample proofs. It found no prohibited proof tokens outside comments
and strings. With 32,386,536 KiB of physical RAM on nibbles, the
half-RAM limit is below the required `-M24576`. **No Lean build,
kernel replay, axiom audit or Lean executable check ran here.**
The coordinator's `verify-20261228a` receipt at `9b4c7b7c517d`
predates tranches 89 through 91. The headline theorem, one-edge
timings and new grouped replay still need fresh verification.

For the coordinator on bakkie, use a fresh output path from the
repository root and the serial check with
`-M49152 -j2 --trust=0 -DwarningAsError=true`.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep both 951-input snapshots, logs, resource measurements, manifest
and headline driver. The headline, halt and main execution closures
contain 265, 437 and 704 modules. Require only `propext`,
`Classical.choice` and `Quot.sound` in the axiom reports.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`34670e6b0c79ee351a9b07943e2215e38441ab6fa2c3e1d6c3e42857ee2f63a2`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged
from `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The PDF rebuild awaits the coordinator on bakkie.

## Tranche 90 first probes and ordered gap replay

**PARTIAL, UNVERIFIED.** On nibbles the fetched branch and PR #187
agreed at `30eca49877bbf7c78919d15e875a284b36bc45dd`. The requested
reset left the existing worktree clean. Source checkpoints are
`64760d9bac`, `8b4bc8a762`, `c86a0cb0a2`, `dd38ba1ca6`, `421e7d7841`,
`0f505c9e3f`, `837421be7b` and `34691af1f0`.

### All 49 first probes

The [native checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
tested both source bits at **7,746,773,672,802,939** additional
positions on empty input. It rereads both pages at each use, with
shared control and height updates. The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
calculates each entry state and compares each returned state against
a separate seek. The 608 new slices used 945,651,083,008 page pairs,
3,040 further vector pairs and 23,163 remaining bit pairs.
All intervals are half-open, with clocks measured from the header.

| Sample | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 30 | Final rewind | 653098762067980007804425940551425 | 653098762067980008212150870698491 | 407,724,930,147,066 |
| 31 | Comparison | 674808416208743886164708148031489 | 674808416208743886572433078178632 | 407,724,930,147,143 |
| 32 | Final rewind | 696518070349507764524990355511553 | 696518070349507764932715285658767 | 407,724,930,147,214 |
| 33 | Comparison | 718227724490271642885272562991617 | 718227724490271643292997493138899 | 407,724,930,147,282 |
| 34 | Final rewind | 739937378631035521245554770471681 | 739937378631035521653279700619025 | 407,724,930,147,344 |
| 35 | Comparison | 761647032771799399605836977951745 | 761647032771799400013561908099148 | 407,724,930,147,403 |
| 36 | Final rewind | 783356686912563277966119185431809 | 783356686912563278373844115579265 | 407,724,930,147,456 |
| 37 | Comparison | 805066341053327156326401392911873 | 805066341053327156734126323059379 | 407,724,930,147,506 |
| 38 | Final rewind | 826775995194091034686683600391937 | 826775995194091035094408530539487 | 407,724,930,147,550 |
| 39 | Comparison | 848485649334854913046965807872001 | 848485649334854913454690738019592 | 407,724,930,147,591 |
| 40 | Final rewind | 870195303475618791407248015352065 | 870195303475618791814972945499691 | 407,724,930,147,626 |
| 41 | Comparison | 891904957616382669767530222832129 | 891904957616382670175255152979787 | 407,724,930,147,658 |
| 42 | Final rewind | 913614611757146548127812430312193 | 913614611757146548535537360459877 | 407,724,930,147,684 |
| 43 | Comparison | 935324265897910426488094637792257 | 935324265897910426895819567939964 | 407,724,930,147,707 |
| 44 | Final rewind | 957033920038674304848376845272321 | 957033920038674305256101775420045 | 407,724,930,147,724 |
| 45 | Comparison | 978743574179438183208659052752385 | 978743574179438183616383982900123 | 407,724,930,147,738 |
| 46 | Final rewind | 1000453228320202061568941260232449 | 1000453228320202061976666190380195 | 407,724,930,147,746 |
| 47 | Comparison | 1022162882460965939929223467712513 | 1022162882460965940336948397860264 | 407,724,930,147,751 |
| 48 | Final rewind | 1043872536601729818289505675192577 | 1043872536601729818697230605340327 | 407,724,930,147,750 |

The seven preceding log hashes matched. The [receipt audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
validated all **1,568 slices** in order at both stops. The 49 first
probes account for 19,978,521,577,157,154 distinct positions. The
union calculation removed exactly these 49 maximal intervals from
the original lists of 6,836 and 73,035 gaps. Reinserting the 49
intervals into the saved ordered stream reproduced every original
gap in order at both stops.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 30,753,464,378,966,719 | 30,753,464,510,429,494 |
| Missing positions | 3,256,448,121,114,689,227,874,429,978,632,713 | 54,806,021,878,359,603,235,946,017,075,408,391 |
| Maximal gaps | 6,787 | 72,986 |
| Row padding | 1,800 | 30,294 |
| Probe interiors | 551 | 10,049 |
| Between windows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |
| Shortest gap in positions | 601,865,012,987,859 | 407,724,930,100,735 |
| One run | 2,378 | 40,918 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |

The earliest gap remains $[10774942793723948,24752891320555455)$.
The sample divisions still have three later probe interiors each.
Those **147 gaps** span 231,167,117,812,337,052 positions. The first
is in sample 0 at $[7236551380254626586030268019521,7236551380254627576175446736580)$.
The other 833 sample gaps are in padding or between probe windows.

### Ordered replay of every remaining interval

The [ordered replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_order.py)
wrote a 71,767,650-byte ASCII stream on empty input. Each line gives
two absolute clocks, a location and the ordered pieces of the gap.
A new line begins a new count of runs even if the previous gap ended
with the same word. The two-term stream was a prefix of the first-halt
stream. Both calculations used `--end 49` to select the intervals.
That option cannot establish that the native bit tests ran.

| Location | Two-term gaps | First-halt gaps | Runs summed over first-halt gaps |
| --- | ---: | ---: | ---: |
| Sample division padding | 588 | 588 | 588 |
| Sample probe interiors | 147 | 147 | 147 |
| Between sample windows | 245 | 245 | 1,484,006,793,367,502,600 |
| Product padding | 1,212 | 29,694 | 29,694 |
| Product probe interiors | 404 | 9,898 | 46,685 |
| Between product windows | 606 | 14,847 | 580,328,195,042,840,328,939 |
| Final division padding | 0 | 12 | 12 |
| Final probe interiors | 0 | 4 | 4,300 |
| Between final windows | 0 | 5 | 29,747,696,616,236,690,029 |
| Outside arithmetic passes | 3,585 | 17,546 | 14,397,428,407,324,640,418 |
| Total | 6,787 | 72,986 | 625,957,326,859,769,243,412 |

The preceding middle-row calculation cut off part of each of two
gaps per arithmetic pass. [Row strips](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_fringe_order.py)
now supply the missing ends in all 4,999 passes. The rows are
numbered from zero. At width $w$ the left strip covers rows
$[1,16384)$ and the right strip covers $[w-16384,w-2)$. They span
770,800,513,563,834,489,784,325 positions across 9,998 repeated
families and 818,114 separately encoded rows.

* A mask piece stores the operation, width, operand $y$ and first row,
  followed by blocks of dispatch bits and accumulator updates. In
  multiplication a set bit adds $y$ to twice the previous accumulator.
  For a negative factor, a block may store the low part only. At row $i$
  add $2^i y$ to recover the old accumulator and $2^{i+1}y$ to recover
  the new one. The [lookup](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_order_words.py)
  uses signed right shifts at the split so the low part contributes
  its borrow. No integer of the full tape width is needed.
* Each division has equal positive operands, including the final
  8,414-bit case. Every proper prefix of the dividend is smaller than
  the divisor. In the strips the comparison therefore copies the old
  accumulator and writes a zero quotient bit. The next forward scan
  shifts in the dispatch bit. Rewinds read the saved digits in reverse.
  This argument excludes the last row.
* The decoder checks mask updates against the arithmetic prefixes.
  [Clipped tiles](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_slices.py)
  cover the middle rows. The repeated families are checked on six
  tapes and the clipped boundary rows against digit cuts. The three
  boundary rows outside the strips have constant padding gaps.
  [Periodic pieces](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_outside_order.py)
  describe the gaps outside passes and are compared with the index
  throughout each overlap.

All gap clocks, frequencies, run counts and endpoint words matched
the [frequency](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_frequencies.py)
and [run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_runs.py)
surveys. The decoder also matched the index at 38,202 positions
in the short stream and 449,913 through halt, including both sides
of the joins at the strips. It returned no word at the exclusive
end of every gap. The comparisons share parts of the Python model.

The [unit comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sample_order.py)
read the saved stream and compared all 980 remaining sample gaps
against separate cuts of the five unit packets. For a unit mask
only column zero of the divisor is nonzero. The comparison split
that column off in both directions, joined adjacent identical rows
and required exact equality of the resulting sequences with their
repetition counts. This checked the whole order across
1,063,773,052,897,430,590,447,150,189,637,911 positions in those
gaps. Their run counts sum to 1,484,006,793,367,503,335.
**Grouped evidence adds no individual observations.**

### What the Lean source would establish

**PARTIAL, UNVERIFIED.** These statements are about the existing paired
program. No machine definition or FPT target changed.

* The [packet reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapPackets.lean)
  starts at the header. Given an ordered, separated schedule within a
  reachable prefix, it seeks across the intervening regions. For each
  gap it generates packets bounded by the remaining length, submits
  them to the strict reader and continues from the **consumer's** state.
  Rejection returns no result. The proposed `collect_spec` derives
  acceptance and the stopping clock. Expanding the receipts would
  give exactly the ordered blocks of the compiled log. The two search
  depths may differ. A projection can discard each packet list before
  starting the next gap.
* [Retaining receipts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketRemainder.lean)
  after removing first probes would give the same ordered blocks as
  fresh individual reissue. For any in-range offset the lookup would
  give the compiled word. It would miss at and past the right endpoint.
  The [two projections](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketTables.lean)
  recompute each right endpoint from the tiles. One gives the first
  word, last word and run count, the other gives positive frequencies
  for the supplied keys. The comparison is with two separate surveys.
* The [predictor](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapPrediction.lean)
  keeps the old prediction on previously issued positions and uses
  a packet lookup in each gap. Given the valid count and reachability
  of the stop, the complete two-cursor test on this prediction would
  pass exactly when the prior test passes. It still has to issue the
  individual steps to perform that test.
* Given aligned, accepted unit packets at each of the first $n$ sample
  dispatches, the [dispatch comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchCredit.lean)
  deduces word 793 throughout each of their $4n$ probe interiors and
  the corresponding full bin if the interval is surveyed with that
  key. The [reuse theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionCompletion.lean)
  would use one initial collection for every $n\le49$. It requires
  in-range prior windows, actual maximal gaps for the first probes and
  the prediction 793 there. Under these assumptions the enlarged test
  with the retained predictor is equivalent to the old test with the
  original predictor. The [length argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeCount.lean)
  would remove precisely $n$ maximal intervals. It uses distinct left
  endpoints and the absence of duplicate gaps.

The [driver](lean/HasseCoverChecks.lean) selects the 980 sample gaps
after omitting the 49 first probes from the two existing survey tables.
It starts again at the header and stops at the end of the last sample
division. It compares both projections and requests [five lookups](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketSamples.lean)
at $0,\lfloor n/3\rfloor,\lfloor n/2\rfloor,\lfloor 2n/3\rfloor,n-1$
and a miss at $n$ for each gap of length $n$. The [reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires 980 ordered `PairedGapSample` lines in the two-term check
and 1,960 in the full check, which includes both stops. These lines
are Python predictions here. No Lean process emitted them. The
Python mask format and its agreement with the Lean packets have
no formal verification receipt.

### Reproduction and handoff for tranche 90

In the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
use a fresh private `work` directory. Set `log83` through `log89` to
the earlier native logs, in order. To regenerate those logs, run
the same checker on six four-sample ranges starting at 0, 4, 8, 12,
16 and 20, then the six-sample range starting at 24, with separate
output paths. Keep assertions enabled.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 30 --end 49 --jobs 12 > "$work/div.log"
python3 -B check_gap_partition.py "$log83" "$log84" "$log85" "$log86" "$log87" "$log88" "$log89" "$work/div.log" --end 49 > "$work/combined.log"
python3 -B check_gap_order.py --end 49 --save "$work/ordered.txt" > "$work/order.log"
python3 -B check_sample_order.py "$work/ordered.txt"
python3 -B check_gap_runs.py --end 49
python3 -B check_unit_slices.py --end 49
python3 -B - <<'PYTHON'
from hashlib import sha256
from check_unit_slices import packet_samples
for full in (False, True):
    rows = list(packet_samples(full))
    print(len(rows), sha256(("\n".join(rows)+"\n").encode()).hexdigest())
PYTHON
export HASSE_DIV_EXE="$TMPDIR/div"
nice -n 12 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_missing_or_duplicate_check \
  ReceiptTests.test_interior_digits ReceiptTests.test_interior_receipts \
  ReceiptTests.test_live_div_gaps ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments ReceiptTests.test_middle_slices \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts ReceiptTests.test_column_fringes \
  ReceiptTests.test_outside_gaps ReceiptTests.test_frequency_receipts \
  ReceiptTests.test_outside_order ReceiptTests.test_column_runs \
  ReceiptTests.test_gap_run_receipts ReceiptTests.test_word_runs ReceiptTests.test_run_receipts \
  ReceiptTests.test_tile_slices ReceiptTests.test_unit_slice_receipts \
  ReceiptTests.test_fringe_order ReceiptTests.test_order_words ReceiptTests.test_gap_order \
  ReceiptTests.test_gap_sample_receipts ReceiptTests.test_sample_order
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 30eca49877bb
```

Python 3.12.3 and GCC 13.3.0 ran locally. The audit wrapper cached
the earlier short gaps, validated successive batches and waited
for the native job before reconciling both schedules. The survey
wrapper cached the two tables for the sample comparison. The
ordered replay independently regenerated both tables. The jobs
overlapped and the audit time includes waiting.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Native bit tests | 3,189.24 | 51,736 |
| Combined audit | 2,982.95 | 185,460 |
| Surveys and unit slices | 816.03 | 625,580 |
| Ordered replay | 1,060.28 | 624,648 |
| Sample comparison with cached surveys | 59.82 | 177,344 |
| Focused tests | 393.15 | 200,908 |

Hashes include the line feed after each record. Both sets of
frequency, run and unit-slice hashes matched the previously
recorded streams.

| Log or prediction stream | SHA-256 |
| --- | --- |
| `div.log` | `83764af7e3044736ed4f06e22b38722d0b624f34e0dfc5dd59eea5d017ac67b9` |
| `combined.log` | `c3ec86aefff4aff81bcb1c3703f5b3c436212e1bafe746bc9c5711b2d8aa4e1b` |
| `order.log` | `0f3d9dca7b31467b219301959a8eaab8f9df7fadd1c609d1ba0e227ff282e53e` |
| First 6,787 ordered gaps | `61ad2e3a4b41b482bcedadbb6d71120fe7b90de0126baeb62ee2e3928fa72d48` |
| All 72,986 ordered gaps | `793aabd417fb90a51c68b45e77a989511126c48c1581e5616e8e3815a4d7bba1` |
| 980 `PairedGapSample` predictions | `3b5b20395c406fd2eda91ab60c70d3c529547fa2dd16da69209ead035f7c2ab3` |
| 1,960 `PairedGapSample` predictions | `cb0764eb2b0ed7aa5c2308cfba2e94125b2702367e19d0c23b65d15caa711797` |

**65 focused tests passed** in 391.513 seconds. These include 972
small mask cases with 953,382 literal positions, a test reversing
dispatches with zero operand and a swap of failed reads preserving
counts and endpoints. The sample reader also rejected four malformed
streams at each stop. The full Python suite was not run. Shell syntax
and static cost checks passed for 94 size bindings and fields, 229
definitions and 50 polynomial differences.

The static scan covered 828 report modules and three drivers with
4,132 distinct axiom requests, including 1,572 public sample proofs.
It found no forbidden tokens outside comments and strings. The
32,386,536 KiB of physical RAM on nibbles give a half-RAM limit
below the required `-M24576`. **No Lean build, kernel replay, axiom
audit or Lean executable check ran here.** The coordinator's
`verify-20261228a` result at `9b4c7b7c517d` does not cover tranches
89 or 90. The headline and one-edge timings still need a full receipt.

For the coordinator on bakkie, from the repository root in a fresh
output path, run the serial check with
`-M49152 -j2 --trust=0 -DwarningAsError=true`.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Retain both 939-input snapshots, logs, resource measurements, manifest
and headline driver. The headline, halt and main execution closures
have 265, 437 and 692 modules. Require only `propext`,
`Classical.choice` and `Quot.sound` in the axiom reports.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`500aacae8a1d7487eda64e4c313591d43c99fcd6d9c6e723b2f4f236be13b99f`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged
at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The PDF rebuild awaits the coordinator on bakkie.

## Tranche 89 ordered division slices

**PARTIAL, UNVERIFIED.** The fetched branch and PR #187 on nibbles
agreed at `9b4c7b7c517da2be969654e9aedd982953830709`. The existing
worktree was clean after the requested reset. Source checkpoints
are `57f00a5e2c`, `1cb8c4a3df`, `a7b9086e9d`, `ca1aaa73d0`,
`4344e4079a` and `e4624460b5`. The machine definitions and the FPT
statement are unchanged.

### Thirty first probes

The [native checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c) read both source bits at
**2,446,349,580,880,545** new positions on empty input. The
[generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py) calculated the entry tapes of
each slice and compared its returned state with a separate seek.
The two source pages are read on every reuse. The checker shares
control and height updates within a slice. Each interval below
was a maximal gap. Clocks start at the header and exclude the end.

| Sample | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 24 | Final rewind | 522840837223396737642732695671041 | 522840837223396738050457625817555 | 407,724,930,146,514 |
| 25 | Comparison | 544550491364160616003014903151105 | 544550491364160616410739833297723 | 407,724,930,146,618 |
| 26 | Final rewind | 566260145504924494363297110631169 | 566260145504924494771022040777885 | 407,724,930,146,716 |
| 27 | Comparison | 587969799645688372723579318111233 | 587969799645688373131304248258044 | 407,724,930,146,811 |
| 28 | Final rewind | 609679453786452251083861525591297 | 609679453786452251491586455738197 | 407,724,930,146,900 |
| 29 | Comparison | 631389107927216129444143733071361 | 631389107927216129851868663218347 | 407,724,930,146,986 |

All six earlier native log hashes matched. The 192 new slices
covered 298,626,657,792 page pairs, 960 further vector pairs and
2,721 remaining bit pairs. The [audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
checked all **960 slices** in order. The first 30 probes cover
12,231,747,904,354,215 positions. Reconstructing the union at each
stop removed exactly those 30 intervals from the earlier list of
6,836 or 73,035 gaps. The two-term execution is a prefix of the
one through halt.

| Empty input | Two terms | First halt |
| --- | ---: | ---: |
| Distinct positions checked | 23,006,690,706,163,780 | 23,006,690,837,626,555 |
| Missing positions | 3,256,448,121,114,689,235,621,203,651,435,652 | 54,806,021,878,359,603,243,692,790,748,211,330 |
| Maximal gaps | 6,806 | 73,005 |
| Row padding | 1,800 | 30,294 |
| Probe interiors | 570 | 10,068 |
| Between windows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |
| Shortest gap in positions | 407,724,930,147,066 | 407,724,930,100,735 |
| One run | 2,397 | 40,937 |
| Two runs | 6 | 226 |
| Three or more runs | 4,403 | 31,842 |

The earliest gap remains $[10774942793723948,24752891320555455)$.
Sample 30 starts the 19 remaining first probes. They span
7,746,773,672,802,939 positions. The [partition](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py)
and [run counts](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_runs.py) use the same clocks.

### Ordered words within the gaps

The [unit calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_slices.py) cuts the five
checked packets of each sample division at all 21 gaps in that pass.
It compares the clocks, frequencies, endpoint words and run counts with
the two surveys. It keeps all 1,029 intervals for comparison with Lean.
The two stops gave identical slices. Excluding the 30 completed probes
leaves the following **999 sample gaps** at either stop.

| Location | Gaps | Positions | Runs summed over gaps |
| --- | ---: | ---: | ---: |
| Padding | 588 | 1,369,852,424,646,722,632 | 588 |
| Probe interiors | 166 | 238,913,891,485,139,991 | 166 |
| Between windows | 245 | 1,063,773,052,897,428,989,427,607,730,578,227 | 1,484,006,793,367,502,600 |
| Total | 999 | 1,063,773,052,897,430,598,193,923,862,440,850 | 1,484,006,793,367,503,354 |

The order comes from the packet bodies. The counts alone cannot
recover that order. These slices use 1,440 tiles with 7,320 stored
bands. A tile records a row count and a list of words with their
initial lengths and changes per row. Its repeated rows are kept
together. A second local check split each packet list twice and
matched all 1,029 encodings. The 441 nonempty intersections with
the middle cycles agreed band for band, including the 30 first
probes in the original schedule.

The [middle calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_slices.py) applies to all
4,999 arithmetic passes. It intersects each gap with the middle rows.
It reads the clipped end rows from the operand digits and checks each
remaining family on six tapes from its new first row. Each family must
advance its affine file by one row throughout its range. The frequencies
and run counts must agree with prefix differences and the digit
calculation respectively.

| Intersections after excluding 30 probes | Two terms | First halt |
| --- | ---: | ---: |
| Whole probe interiors | 570 | 10,068 |
| Whole gaps between windows | 349 | 5,099 |
| Parts of gaps between windows | 502 | 9,998 |
| Total | 1,421 | 25,165 |
| Rechecked row families | 851 | 15,097 |
| Families with varying band lengths | 141 | 3,597 |
| Stored bands | 32,575 | 1,742,253 |

The middle calculation does not reach both ends of the 9,998 clipped
gaps. Its coverage overlaps the unit calculation. **Grouped replay
adds no individual observations.**

### Proposed Lean comparisons for tranche 89

[Row cuts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowSlice.lean) keep the actual lengths at the
boundary row. A band of length $u+id$ at row $i$ starts at $u+kd$
after skipping $k$ rows and keeps slope $d$. [Tile cuts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileSlice.lean)
bisect by area, so the proposed `crop_eq` also permits varying row
lengths and empty rows. Its conclusion is exact ordered list equality
with dropping the left prefix and taking the specified length.
The [Python slicer](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_tile_slices.py) instead divides by the
common row length of these positive arithmetic families.

* [Unit intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitSlices.lean) require alignment and
  acceptance at dispatch. The [compressed fold](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitCrop.lean)
  would give the two survey rows for every scheduled gap inside the
  pass, at independent search depths. The [driver](lean/HasseCoverChecks.lean)
  takes the cuts from the surveys, requires 21 gaps per sample and
  compares every requested count and the run summary. It prints the
  ordered nonempty tiles. The [reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) requires
  1,029 `PairedUnitSlice` lines in the short execution and 2,058 in
  the full execution. No Lean process produced these lines here.
* [Middle intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMiddleSlices.lean) require a successful
  cycle check from an aligned state. The proposed overlap identity
  identifies both expanded lists on their common interval. An
  arbitrary offset in the interval would also recover the compiled
  step at an independent inspection depth.
* The [combined prediction test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionCredit.lean) is
  proposed for every initial segment of at most 49 first probes.
  Assume a valid prior union, an in-range stop, actual gaps at the
  selected clocks and a prediction of word 793 throughout each new
  window. Then the enlarged check would pass with the stated gain
  exactly when the prior test passes and the survey reports a full
  bin for 793 in every selected gap. This equivalence does not
  establish that the native bit tests ran.

### Local checks and coordinator handoff for tranche 89

In the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), set `work` to private scratch and
`log83` through `log88` to the six earlier native logs. To regenerate
them use the same checker on four-sample ranges starting at 0, 4,
8, 12, 16 and 20 with separate output paths. The grouped scripts'
`--end` flag only selects exclusions. Check the receipts before
crediting any new individual observations.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 24 --end 30 --jobs 10 > "$work/div.log"
nice -n 5 python3 -B check_gap_partition.py "$log83" "$log84" "$log85" "$log86" "$log87" "$log88" "$work/div.log" --end 30 > "$work/combined.log"
nice -n 5 python3 -B check_unit_slices.py --end 30 > "$work/slices.log"
nice -n 5 python3 -B check_middle_slices.py --end 30 > "$work/middle.log"
export HASSE_DIV_EXE="$TMPDIR/div"
nice -n 5 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts ReceiptTests.test_column_fringes \
  ReceiptTests.test_outside_gaps ReceiptTests.test_frequency_receipts \
  ReceiptTests.test_outside_order ReceiptTests.test_column_runs \
  ReceiptTests.test_gap_run_receipts ReceiptTests.test_word_runs ReceiptTests.test_run_receipts \
  ReceiptTests.test_tile_slices ReceiptTests.test_unit_slice_receipts
nice -n 5 python3 -B check_verify_phases.py -v PhaseTests InputTests ResourceTests \
  ReceiptTests.test_combined_audit ReceiptTests.test_scoped_logs \
  ReceiptTests.test_missing_or_duplicate_check ReceiptTests.test_tile_slices \
  ReceiptTests.test_middle_slices
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 9b4c7b7c517d
```

Python 3.12.3 and GCC 13.3.0 ran with assertions enabled. The
local audit wrapper checked the earlier hashes, cached the short
gaps and validated the new increment separately. The grouped job
regenerated both frequency and run tables. The unit job read those
tables from private scratch. Both [frequency hashes](#local-checks-and-coordinator-handoff-for-tranche-87)
and both [run hashes](#local-checks-and-coordinator-handoff-for-tranche-88)
matched the earlier predictions. The jobs overlapped. The audit and unit times include
waiting for their inputs. All exited zero.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Native bit tests | 995.05 | 52,840 |
| Combined audit | 490.67 | 216,664 |
| Frequencies and run counts | 561.70 | 624,084 |
| Unit slices | 197.86 | 175,488 |
| Middle slices | 140.07 | 135,140 |

Prediction hashes include a line feed after each line.

| Log or prediction stream | SHA-256 |
| --- | --- |
| `div.log` | `7f30ba494c4932768137479ede5d84983f10144ab9623d8801f43e7965b2b758` |
| `combined.log` | `97cef48dd726683423c0a5f4cee8af8efa51aed1b9db9642617f097e54fee70c` |
| `slices.log` | `6abbaa20a26bd38cf7251c2b3bb8af9299d85d55ebecfa4b1b91696940c024ee` |
| `middle.log` | `b58c4a5cd9df08eff98cf51ba3f2fdce849504841040d74b05f51f12bc4588e3` |
| 1,029 `PairedUnitSlice` predictions | `a3bb9bec9cffa9e316cd8d75a38a7ee9d9e3fc4e0597bce2ff8edb3f954b3d7f` |
| 2,058 `PairedUnitSlice` predictions | `1811f565e463dc2a035c0008efaa1065df91746ce8b6cdd8ae9b7678723b3f22` |
| Two-term middle slices | `314433a9829d277c35c8e675f91d931a3283751f39492343717a931ce016ec30` |
| First-halt middle slices | `8679c58de520acaf6e89d6e4bf9a036050cc79d8cb8744905aefa738a8fdd190` |

**58 focused tests passed** in 328.505 seconds with the native
checker and simulated Lean tools. The slice test compared 20,307
cuts covering 1,028,785 literal positions. The receipt reader
rejected reordered words, changed slopes, missing or repeated rows
and the wrong stop. A further **36 tests passed** at `e4624460b5`,
including the new middle check. Swapping the two failed forward
reads preserved both endpoint words, the frequencies and the number
of runs. The ordered comparison rejected the swap. The two test
sets overlap. The full Python suite was not run.

Shell syntax and static cost checks passed for 94 size bindings
and fields, 229 definitions and 50 polynomial differences. The
source scan covered 820 report modules and three drivers, with
4,117 distinct axiom requests including 1,557 public sample proofs.
It found no forbidden tokens outside comments and strings.

Nibbles has 32,386,536 KiB of RAM. Its half-RAM ceiling excludes
the required `-M24576` invocation. No Lean build, kernel replay or
axiom audit ran here. The headline, one-edge timings, new proofs
and executable checks remain **UNVERIFIED**. On bakkie the
coordinator can use a fresh output path from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Run serially with `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 927-input snapshots, the manifest, logs, headline driver
and resource measurements. The headline, standalone halt and main
execution closures have 265, 437 and 686 modules. Require only
`propext`, `Classical.choice` and `Quot.sound` in the axiom reports.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`d010f28dd190b4f6d2797c03128aaa8e6f790a8934f6f51cabd132cddc246c32`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged
at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.


## Tranche 88 action runs in every gap

**PARTIAL, UNVERIFIED.** On nibbles the fetched PR head and branch
both resolved to `1c01d8e4dcc02585851b59473388b9adad8b7f7a`.
The existing worktree was clean after the requested hard reset.
Source checkpoints are `395b934f02`, `cedfd3d56c`, `0b0d02691a`,
`c57fe69400`, `eb44bd8991`, `92b82fcf7d` and `d37bc2c120`.
The machine definitions and FPT statement are unchanged.

### Twenty-four first probes

On empty input the [AVX2 checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c) tested
both source bits at **1,630,899,720,584,935** new positions. Each
interval below was a whole maximal gap. Clocks start at the header
and exclude the right endpoint. The [slice generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
calculates entry states, checks that the zero runs extend beyond
the slice and compares the returned heights and leading zeros with
an independent seek. The checker reads separate zero pages for
the two sources on every reuse. It shares control and height
updates within each slice.

| Sample | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 20 | Final rewind | 436002220660341224201603865750785 | 436002220660341224609328795896841 | 407,724,930,146,056 |
| 21 | Comparison | 457711874801105102561886073230849 | 457711874801105102969611003377027 | 407,724,930,146,178 |
| 22 | Final rewind | 479421528941868980922168280710913 | 479421528941868981329893210857207 | 407,724,930,146,294 |
| 23 | Comparison | 501131183082632859282450488190977 | 501131183082632859690175418337384 | 407,724,930,146,407 |

All five earlier log hashes matched. The [receipt audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
checked 768 ordered slices and reconstructed the union at both
stops. The 24 divisions contribute 9,785,398,323,473,670 distinct
positions. The first two terms are a prefix of the run through halt.

| Stop | Distinct positions | Missing positions | Maximal gaps |
| --- | ---: | ---: | ---: |
| Two terms | 20,560,341,125,283,235 | 3,256,448,121,114,689,238,067,553,232,316,197 | 6,812 |
| First halt | 20,560,341,256,746,010 | 54,806,021,878,359,603,246,139,140,329,091,875 | 73,011 |

The [partition](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) distinguishes four
locations. The 49 sample divisions contain 1,005 remaining gaps at
both stops. Of these, 25 are first probes, starting with sample 24,
spanning 10,193,123,253,683,484 positions. The earliest gap remains
$[10774942793723948,24752891320555455)$.

| Location | Two terms | First halt |
| --- | ---: | ---: |
| First, penultimate and last row padding | 1,800 | 30,294 |
| Probe interiors | 576 | 10,074 |
| Between windows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |
| Shortest gap anywhere, in positions | 407,724,930,146,514 | 407,724,930,100,735 |

### Grouped runs through first halt

The [run calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_runs.py) keeps the same
6,836 and 73,035 intervals as the [frequency calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_frequencies.py),
before any division bit tests. The summary removes the first 24
whole probe gaps, each a single run of word 793. At each stop the
new gap volumes sum to the missing volume above. The two-term
records match the beginning of the halt records.

| Remaining intervals | Two terms | First halt |
| --- | ---: | ---: |
| One run | 2,403 | 40,943 |
| Positions in one-run gaps | 5,044,066,094,627,256,331 | 85,624,727,691,967,825,076 |
| Two runs | 6 | 226 |
| Positions in two-run gaps | 9,435,392,563,700,468 | 267,648,469,093,017,795 |
| Three or more runs | 4,403 | 31,842 |
| Runs summed over gaps | 13,908,195,398,518,720,444 | 625,957,326,859,769,243,437 |

The first word starts a new run in each gap, regardless of the
preceding word. In a two-run gap the first word occurs only before
the change, so its count gives the change offset. The two endpoint
words and their counts then recover the entire sequence. In general
these data leave ambiguity for longer run lists. For instance,
`aabbaa` and `abbaaa` have the same endpoints, counts and three
runs. **No grouped result adds individual observations.**

* [Within a pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_column_runs.py), each complete row
  contributes five runs for a product or nine for a division before
  changes within scans. Adjacent operand and accumulator bits
  determine those changes. For a negative factor the high part of
  the product after $i$ leading ones moves with $i$. Once the high
  and low patterns separate, extending a sign run leaves its change
  count fixed until truncation or a new factor digit. The two ends
  of the slice can be partial rows. Digit cuts handle them directly.
  A final failed dispatch merges with the preceding failed rewind.
* On the [middle cycles](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_cycles.py) each band
  stays positive. Clipping the two end rows and repeating the
  sequence of band labels between them agreed with the bit calculation.
  Restoring the observed windows and joining equal words at the cuts
  recovered the [whole-pass count](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_word_runs.py) in
  each of the 4,999 passes.
* [Outside the passes](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_outside_order.py) a new traversal
  compared the entire order in 17,546 gaps against the index, using
  the same tape interpreter. It checked literal portions directly.
  Where both pieces have period dividing two, equality at the first
  two positions of an overlap, or its only position, suffices.
  Starting on the body of a pair reverses its phase. The frequencies
  of these pieces also agreed with the earlier tables.

### Proposed Lean comparisons for tranche 88

The [division comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionSurvey.lean)
relates a full bin of word 793 to agreement across all 32 slices
and to inspection at every scheduled bit pair. It assumes a valid
ordered schedule containing that gap and a request for word 793.
It concerns the compiled path, without certifying that the native
process ran. For a pass of one divided by one at width $W>1$,
the [local calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitRuns.lean) gives $13W$
runs, starting with word 6 and ending with 5. At the sample width
that is 30,285,852,925,867,448 runs. The comparison with paired
checkpoints requires alignment, acceptance of the unit packets at
dispatch and the specified clocks.

Let $R(t)$ count runs in the first $t$ actions. On $[a,b)$ with
$a<b$, [two checkpoints](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCheckpointRuns.lean) give
$1+R(b)-R(a+1)$ runs. Taking the last words at $a+1$ and $b$
recovers the two endpoints, even for a singleton or a gap ending
at halt. The [sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapRuns.lean) would agree with
a fold over each individually reissued block. It compares final
control and stacks with the frequency sweep. The [two-run proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTwoRuns.lean)
uses both tables at independent search depths. It needs only
the two relevant positive bins.

The [driver](lean/HasseCoverChecks.lean) starts the run sweep again
at the header. It checks each interval, both endpoint words and
the consistency of the run count with the frequencies. It also
compares the final tapes, control, time, histogram and global run
count. The [receipt reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) requires 6,836
ordered `PairedGapRuns` lines in the short execution. The full
execution must also supply the 73,035 lines through halt. No Lean
execution produced these records on nibbles.

### Local checks and coordinator handoff for tranche 88

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), set `work` to private scratch
and `log83` through `log87` to the earlier native logs. To regenerate
those logs, run the same checker on consecutive four-sample ranges
starting at 0, 4, 8, 12 and 16 with separate output paths.
The grouped script's `--end` only selects which intervals to exclude.
Credit the bit tests only after checking the native logs.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 20 --end 24 --jobs 8 > "$work/div.log"
nice -n 5 python3 -B check_gap_partition.py "$log83" "$log84" "$log85" "$log86" "$log87" "$work/div.log" --end 24 > "$work/combined.log"
nice -n 5 python3 -B check_gap_runs.py --end 24 > "$work/runs.log"
HASSE_DIV_EXE="$work/div" nice -n 5 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts ReceiptTests.test_column_fringes \
  ReceiptTests.test_outside_gaps ReceiptTests.test_frequency_receipts \
  ReceiptTests.test_outside_order ReceiptTests.test_column_runs \
  ReceiptTests.test_gap_run_receipts ReceiptTests.test_word_runs ReceiptTests.test_run_receipts
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 1c01d8e4dcc0
```

Python 3.12.3 and GCC 13.3.0 ran with assertions enabled. The
128 new slices tested 199,084,438,528 page pairs, 566 further
vector pairs and 18,663 further bit pairs. The local audit wrapper
checked the earlier hashes, cached both short-gap lists and validated
the increment separately before running the combined report. The
grouped wrapper first regenerated both frequency streams, then used
the cached tables to compute the run summaries. All three jobs exited
zero. The audit overlapped with the native run.

| Job | Elapsed seconds | Peak RSS in KiB |
| --- | ---: | ---: |
| Native bit tests | 924.80 | 52,232 |
| Combined audit | 228.28 | 217,656 |
| Grouped frequencies and runs | 568.59 | 623,580 |

The prediction hashes include a line feed after every line.
Both frequency hashes matched [tranche 87](#local-checks-and-coordinator-handoff-for-tranche-87).

| Log or prediction stream | SHA-256 |
| --- | --- |
| `div.log` | `553c2e370421486edfcf3613713df2acd6c4e8c91504c968efa7725a591d248e` |
| `combined.log` | `06a26014488f2c0c2ffaa9bee6ca4b1b4fc83f0d1e51c40f1d01eeffd516870d` |
| `runs.log` | `353550a77b4fac86068c076b3422ba032d206000627eb3f15774658b3f1600ca` |
| 6,836 `PairedGapRuns` predictions | `645a975ce0a2a06a9f0b5c5ce723f7d21cda2d4dea3d3cdf9452bf26f294340f` |
| 79,871 `PairedGapRuns` predictions | `22190e54bfb631bcb6e0af317a47cf4e58105bbbdc367662c659d9cd36b43c0b` |

**56 focused tests passed** in 346.865 seconds with the native
checker and simulated Lean tools. The column tests matched 21,768
slices covering 7,543,856 literal positions. The outside tests
matched 5,496 slices covering 118,670 positions. A separate test
rejected a swapped pair inside a long alternating region even with
unchanged endpoints, length and frequencies. The receipt tests
rejected wrong run counts, reversed endpoints and missing, reordered
or duplicated rows. The full Python suite was not run.

At `d37bc2c120`, 34 phase, input, resource, audit and marker tests
passed. Shell syntax and the cost checks passed for 94 size bindings
and fields, 229 definitions and 50 polynomial differences. Static
checks covered 814 report modules and three drivers with 4,099
distinct axiom requests including 1,539 public sample proofs. The
source scan found no forbidden tokens outside comments and strings.

Nibbles has 32,386,536 KiB of physical memory. The half-RAM ceiling
excludes the required 24 GiB invocation. No Lean build, kernel replay
or axiom audit ran here. On bakkie the coordinator can use a fresh
output path from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Run serially with `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 918-input snapshots, the object manifest, headline
driver, logs and resource measurements. The headline, standalone
halt and main execution dependency closures have 265, 437 and 682
modules. Require only `propext`, `Classical.choice` and `Quot.sound`
in the axiom reports. The headline, one-edge clocks, new proofs and
executions still await verification. Individual replay through halt
remains incomplete.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`a164ea567b4741217c3a5ef5250215f51ddbc00677490ab38d87d64fd04db187`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.

## Tranche 87 word counts in every gap

**PARTIAL, UNVERIFIED.** Fetched the PR branch on nibbles, reset the
existing worktree to `0c6b13aca31c7301386049ada908a7e9645885eb` and
checked that it was clean before editing. Source checkpoints are
`21365f103a`, `2c0567ebc4`, `53a83a1035`, `dae395a9c1` and `54fcbc26e7`.
Neither machine nor the FPT statement changed.

### Twenty first probes

On empty input the [AVX2 checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
tested both source bits at **1,630,899,720,582,923** new positions
in four whole gaps. It uses calculated entry states and reads two
separate zero pages on every reuse. It shares control and height
updates within each slice. The clocks below start at the header
and exclude the right endpoint.

| Sample | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 16 | Final rewind | 349163604097285710760475035830529 | 349163604097285711168199965976055 | 407,724,930,145,526 |
| 17 | Comparison | 370873258238049589120757243310593 | 370873258238049589528482173456259 | 407,724,930,145,666 |
| 18 | Final rewind | 392582912378813467481039450790657 | 392582912378813467888764380936457 | 407,724,930,145,800 |
| 19 | Comparison | 414292566519577345841321658270721 | 414292566519577346249046588416652 | 407,724,930,145,931 |

The four earlier log hashes matched the [tranche 85](#local-checks-and-coordinator-handoff-for-tranche-85)
and [tranche 86](#local-checks-and-coordinator-handoff-for-tranche-86)
records. The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py)
validated 640 ordered slices. The 20 intervals contribute
8,154,498,602,888,735 positions to the union. The [receipt check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
reconstructed the complement independently at each stop. The two-term
stop is a prefix of the run through first halt.

| Stop | Distinct positions | Missing positions | Maximal gaps |
| --- | ---: | ---: | ---: |
| Two terms | 18,929,441,404,698,300 | 3,256,448,121,114,689,239,698,452,952,901,132 | 6,816 |
| First halt | 18,929,441,536,161,075 | 54,806,021,878,359,603,247,770,040,049,676,810 | 73,015 |

| Location of remaining gaps | Two terms | First halt |
| --- | ---: | ---: |
| First, penultimate and last row padding | 1,800 | 30,294 |
| Probe interiors | 580 | 10,078 |
| Between windows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |

The first gap is still $[10774942793723948,24752891320555455)$.
The sample divisions contain 1,009 gaps at both stops. The 29
remaining first-probe gaps begin with sample 20 and together span
11,824,022,974,268,419 positions.

### Grouped frequencies through first halt

The [frequency calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_frequencies.py)
starts with the common schedule **before** any division bit tests.
It recomputes the complement of the prefix through position
10,774,942,793,723,947, the literal windows, the selected events and
the reissued short gaps. This gives 6,836 and 73,035 intervals. The
fixed schedule keeps every first probe visible. All 49 predictions
for these intervals consist only of word 793. Removing the first
twenty whole gaps after the bit tests gives the following counts.
The sum of all word frequencies matches the missing volume in the
individual audit at both stops.

| Remaining gaps | Two terms | First halt |
| --- | ---: | ---: |
| One word throughout | 2,407 | 40,947 |
| Positions in those constant gaps | 5,045,696,994,347,841,266 | 85,626,358,591,688,410,011 |
| Two or more distinct words | 4,409 | 32,068 |
| Most distinct words in one gap | 11 | 12 |

The constant gaps use six different words across the run. A count
equal to the interval length determines the word at every position.
For mixed gaps a frequency table alone does not determine the order.
Neither type adds an individual observation.

* Inside a pass, the earlier [middle cycles](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_cycles.py)
  omit $d=16384$ rows at each end. The [two strips](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_column_fringes.py)
  cover complete rows $[1,d)$ and $[W-d,W-2)$. For a negative factor
  the old accumulator after $i$ leading ones is $(2^i-1)y$ modulo
  $2^W$. Where the low and high patterns are disjoint and the high
  pattern still fits, each mask count varies affinely in $i$.
  The calculation sums the two endpoints times the row count and
  checks divisibility by two. It processes the overlapping patterns
  and the final significant bits separately.
* Joining the strips to the cycle fragments completes the grouped
  counts for all 9,998 gaps that cross cycle boundaries. The [digit
  cuts](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py) give a single run in each
  boundary padding gap. Restoring the windows, the complete boundary
  rows and the final failed dispatch recovers the [mask totals](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_columns.py)
  for each of 4,999 passes.
* [Outside those passes](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_outside_gaps.py), a fresh
  traversal counts the overlap of each run with the pending gaps.
  A second calculation slices the stored index, splitting literal
  prefixes from constant or alternating runs. The two calculations
  share the tape interpreter. The first adjusts for a cut on the
  body of a test-body pair, and the second subtracts counts of odd
  offsets at the cuts. All 17,546 comparisons passed. Every column
  dispatch clock, width and operand pair agreed with the index.

### Proposed Lean comparison for tranche 87

The [checkpoint lemma](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCheckpointFrequency.lean)
would identify the difference of two live counters with the frequency
on a literal slice. Both checkpoints must be aligned to the same
input. The [sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapFrequency.lean) travels from
the header through both endpoints of every gap with one cursor.
Its specification compares the table to individual reissue at an
independent depth and identifies the final configuration.

The [constant criterion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapConstant.lean) requires
the count to fill the entire gap, even when the requested alphabet
omits some words. It would be equivalent to individual agreement
at arbitrary search depths. For all 196 sample probe interiors,
[unit packet acceptance](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleFrequency.lean)
would imply the full count of 793 in the survey and in a discovered
middle cycle with the prescribed start and duration. Live alignment,
packet acceptance and discovery are still required. The numerical
lemma about the twenty intervals concerns the schedule only.

The [execution driver](lean/HasseCoverChecks.lean) takes the alphabet
from the first traversal, uses the external prefix only in the schedule
and starts again at the header. It checks both clocks, each interval
volume, the final control label, tapes, run count and histogram.
The [receipt reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) requires ordered
`PairedFrequency` lines with every positive bin. The short run would
emit 6,836 lines. The full run would emit those lines and a further
73,035 at halt. No Lean execution produced these records locally.

### Local checks and coordinator handoff for tranche 87

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), use a private directory
`work` and the four earlier logs in order as `log83` through `log86`.
To regenerate them, use the same native command with disjoint paths
and sample ranges $[0,4)$, $[4,8)$, $[8,12)$ and $[12,16)$.
The frequency script's `--end` selects a prediction, so credit the
individual positions only after validating the native logs.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 16 --end 20 --jobs 8 > "$work/div.log"
nice -n 5 python3 -B check_gap_partition.py "$log83" "$log84" "$log85" "$log86" "$work/div.log" --end 20 > "$work/combined.log"
nice -n 5 python3 -B check_gap_frequencies.py --end 20 > "$work/freq.log"
HASSE_DIV_EXE="$work/div" nice -n 5 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts ReceiptTests.test_column_fringes \
  ReceiptTests.test_outside_gaps ReceiptTests.test_frequency_receipts
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 0c6b13aca31c
```

Python 3.12.3 and GCC 13.3.0 ran with assertions enabled. The
native run took 812.34 seconds with peak RSS 52,528 KiB. The new
128 slices tested 199,084,438,528 page pairs, 512 further vector
pairs and 30,475 further bit pairs. The local audit wrapper cached
the two short-gap lists, checked earlier hashes, validated the
increment separately and called the same `report` as the command
above. Grouped replay took 358.57 seconds with peak RSS 255,364 KiB.
All three runs exited zero. Prediction hashes cover LF-terminated lines.

| Log or prediction stream | SHA-256 |
| --- | --- |
| `div.log` | `c05b155c5a45d176f14d61aa99e1a1f9f07afda254befe389dfbf2db2edb8d44` |
| `combined.log` | `e096dff928f1d8d0c580f2312def7a8fccf6b941b180b1d9941f035dcda26058` |
| `freq.log` | `77885c09f458b804b8410b6660cd77e71ed1f1b167239b7b5206df6abda6a9bd` |
| 6,836 `PairedFrequency` predictions | `99eb241103be4796aede9123e2dc616dc82fc6922d720bf53f6d4ef63e8c0656` |
| 79,871 `PairedFrequency` predictions | `9ea4d282bb3a74fc112d04040a01c35dd42ae8d1b31d7cf0e3558f19b627f2a8` |

**51 focused tests passed** in 308.923 seconds. They used the native
checker and simulated Lean tools. The two strips matched dense execution
and the bit index in 972 cases covering 953,382 positions. Outside
the passes 20,632 short slices matched 216,122 literal positions.
Reversing a test-body pair or swapping unequal counts while preserving
the gap length failed as intended. The 33 phase, input, resource and
audit tests passed again at `54fcbc26e7`. The whole Python suite was
not run.

Shell syntax and the cost checks passed for 94 size bindings and
fields, 229 definitions and 50 polynomial differences. Static checks
at `54fcbc26e7` covered 809 report modules and three drivers with
4,087 distinct axiom requests, including 1,527 public sample proofs.
The source scan found no forbidden tokens outside comments and strings.
Nibbles has 32,386,536 KiB of physical memory. Its half-RAM ceiling
excludes the required 24 GiB Lean invocation. No Lean build, kernel
replay or axiom audit ran here.

On bakkie the coordinator can use a fresh output path from the
repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Run serially with `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 910-input snapshots, the object manifest, headline driver,
logs and resource measurements. The headline, standalone halt and main
execution dependency closures have 265, 437 and 679 modules.
Require only `propext`, `Classical.choice` and `Quot.sound` in the
axiom reports. The headline, one-edge clocks, grouped proofs and
executions still await verification. Individual replay through halt
remains incomplete.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`55c5272191f9e620e833386ebca145d034b4a21df6d8a87eac685263d1612bf0`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.

## Tranche 86 middle rows and sixteen division gaps

**PARTIAL, UNVERIFIED.** Fetched PR #187 and its branch at
`9eacd7f0f04f802050dc7f0e29121900eccfddbd`, reset the existing nibbles
worktree to that head and confirmed clean status before writing.
The two machines and the FPT target are unchanged. The source
checkpoints are `ea09da6e79`, `0de64ac6ed`, `7d8497d557`,
`b396488c5a` and `184d73e2e0`.

### Four more first-probe intervals

The [AVX2 checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
tested both source bits at each new position. It starts from calculated
states, reuses zero pages and shares control and height updates within
each slice. Addresses count from the header and exclude the right
endpoint. The run closed four whole gaps on the empty input.

| Sample | Scan | Start | End | New positions |
| ---: | --- | ---: | ---: | ---: |
| 12 | Final rewind | 262324987534230197319346205910273 | 262324987534230197727071136055197 | 407,724,930,144,924 |
| 13 | Comparison | 284034641674994075679628413390337 | 284034641674994076087353343535419 | 407,724,930,145,082 |
| 14 | Final rewind | 305744295815757954039910620870401 | 305744295815757954447635551015635 | 407,724,930,145,234 |
| 15 | Comparison | 327453949956521832400192828350465 | 327453949956521832807917758495848 | 407,724,930,145,383 |

All three prior log hashes matched the [tranche 85 record](#local-checks-and-coordinator-handoff-for-tranche-85).
The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py)
rechecks 512 ordered slices across sixteen intervals. The 128 new
slices add **1,630,899,720,580,623** positions to the earlier union.
All sixteen intervals together account for 6,523,598,882,305,812
positions. The first missing interval is still
$[10774942793723948,24752891320555455)$. The two-term stop lies
inside the run through first halt, so these counts overlap.

| Stop | Distinct positions | Missing positions | Gaps |
| --- | ---: | ---: | ---: |
| Two terms | 17,298,541,684,115,377 | 3,256,448,121,114,689,241,329,352,673,484,055 | 6,820 |
| First halt | 17,298,541,815,578,152 | 54,806,021,878,359,603,249,400,939,770,259,733 | 73,019 |

| Remaining maximal gaps | Two terms | First halt |
| --- | ---: | ---: |
| First, penultimate and last row padding | 1,800 | 30,294 |
| Probe interiors | 584 | 10,082 |
| Between windows in the middle rows | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |

At both stops 1,013 gaps remain inside the 49 sample divisions,
including 33 untested first-probe intervals.

### A single cycle across the middle of every pass

The [six-tape check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_cycles.py)
starts from the indexed operand values. For width $W=2329680994297496$
it leaves $d=16384$ rows at each end, beyond the significant bits
of either operand. The cycle includes rows
$d$ through $W-d-1$. Each cycle has $W-2d=2329680994264728$
rows. The stride is $2W+3$ for multiplication and $4W+5$ for division.
The failed factor dispatch is outside the cycle.

For a negative factor, after $i$ leading ones the accumulator is
$(2^i-1)y$ modulo $2^W$. Representing the low and high parts
separately lets a run grow by one bit per row while another shrinks.
The two successive dispatch states suggest a slope for each run.
The checker calculates both final states separately, advances a
symbolic row, and [rereads its bands](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_guided.py)
on the affine file. Each source run must be exhausted identically
or retain positive length throughout. The whole output must equal
the line shifted by one row, including the slopes. The sum of band
slopes must be zero. The first and last expanded row patterns, still
in runs, must also agree with the arithmetic bit index.

| Grouped result | Two terms | First halt |
| --- | ---: | ---: |
| Multiplications and divisions | 202 and 49 | 4,949 and 50 |
| Cycles with changing band lengths | 47 | 1,199 |
| Bands in the row descriptions | 4,740 | 265,506 |
| Largest description in bands | 165 | 12,769 |
| Whole gaps between successive probe windows | 349 | 5,099 |
| Gaps clipped at a cycle boundary | 502 | 9,998 |
| Positions in those gaps outside the cycles | 45,799,198,666,894,501,747,015 | 770,800,513,563,834,489,784,325 |

The [intersection check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_gaps.py)
uses the maximal gaps **before** any of the sixteen division bit tests.
For a band of length $a+is$ in row $i$, the first $q$ rows contribute
$qa+q(q-1)s/2$ occurrences of its word. The checker adds the part of
the next row before the cut, subtracts the two prefix histograms
and checks the first and last word of every fragment. It compares
the whole ordered run list on each of the 10,098 probe interiors with
the [earlier scan replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py).
Restoring both windows per probe must recover the full cycle histogram.
The two-term cycle records agree with the first 251 records through halt.

| Positions in the middle cycles | Two terms | First halt |
| --- | ---: | ---: |
| All positions | 3256448121068780344508173031936328 | 54806021877587575002806527954545240 |
| After removing the windows | 3256448121068780344508173024562328 | 54806021877587575002806527830440820 |
| Also excluding the sixteen bit-tested gaps | 3256448121068780337984574142256516 | 54806021877587574996282928948135008 |

Each probe removes $4097+8193$ window positions. The sixteen
bit-tested gaps all lie inside these cycles and are subtracted once.
The last line is a subset of the **missing** positions. Grouped
checks add zero individual observations. They do not traverse the
uncovered ends of these passes or the gaps between passes.

### Proposed Lean comparison

* [Cycle discovery](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMiddleCycle.lean)
  uses one live return and a fixed row count. Success would imply
  strict acceptance without a shorter retry. From an aligned start
  it would give the compiled edge and word at every offset.
* [Gap clipping](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMiddleGaps.lean)
  restricts the complement to the cycle. The comparison theorem
  concerns what individual checks would return. It does not run them.
  [Frequencies](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileFrequency.lean)
  use bisection in the full tile before summing matching bands.
  This permits unequal row lengths and cuts inside a band.
* [Sample probes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMiddleProbes.lean)
  would reduce the 196 containment tests and the numerical volumes.
  With successful discovery, the right clock and duration, and a
  count of word 793 equal to the interval length, every word in that
  interval would agree with the individual checker.
* The [execution driver](lean/HasseCoverChecks.lean) would seek twice
  from the live dispatch, check the packet from the first cut and
  compare its exit with the second cut. It checks the label, all
  tapes, clock, run count and both directions of the histogram
  comparison. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  requires one ordered `PairedMiddle` record per pass with both cuts,
  row count and every word, length and signed slope. For sample
  divisions it also checks the four frequencies, both mounted
  routine phases and the empty left register at both endpoints.

### Local checks and coordinator handoff for tranche 86

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
use Python 3.12.3 with assertions enabled, GCC 13.3.0 with AVX2
and a private output directory in `work`. Set `log83`, `log84`
and `log85` to the previous logs in that order. For regeneration
use the same command with disjoint output paths and half-open sample
ranges 0–4, 4–8 and 8–12.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 12 --end 16 --jobs 8 > "$work/div.log"
nice -n 5 python3 -B check_gap_partition.py "$log83" "$log84" "$log85" "$work/div.log" --end 16 > "$work/combined.log"
nice -n 4 python3 -B check_middle_cycles.py > "$work/middle.log"
nice -n 5 python3 -B check_middle_gaps.py > "$work/clip.log"
HASSE_DIV_EXE="$work/div" nice -n 5 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts \
  ReceiptTests.test_middle_cycles ReceiptTests.test_middle_fragments \
  ReceiptTests.test_middle_receipts ReceiptTests.test_middle_samples \
  ReceiptTests.test_literal_gap_replay ReceiptTests.test_gap_replay_residuals \
  ReceiptTests.test_gap_replay_receipts
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 9eacd7f0f04f
```

The native run took 980.99 s with peak RSS 52,840 KiB. It checked
199,084,438,528 page pairs, 512 additional vector pairs and 28,175
additional bit pairs. The two grouped scripts took 69.19 s and
248.73 s with peak RSS 115,564 and 178,992 KiB respectively.
All three runs exited zero. The last two hashes below are for the
predictions alone, one LF-terminated record per pass. No Lean execution
produced them.

| File or prediction stream | SHA-256 |
| --- | --- |
| `div.log` | `09cd49a68e1662aa4525370eeacd1f98ef6312f816006fb59caebe66cf879230` |
| `combined.log` | `3dd5dd9aab7ca918618f9dfc8e7f1fe332e4a262d504b5946245443a34bbc909` |
| `middle.log` | `8a2596e283a35d0f938059aa18016d1d8e48ad3dca5abb8633793cd8cd66fa55` |
| `clip.log` | `9fa14b20cdef2062a7459dc4857a70104e44a72181af7dde80e72bdce704be1d` |
| 251 `PairedMiddle` predictions | `27871852ab1fb0e812025681dad471a2f323c12115e95eec6d04229659522d23` |
| 4,999 `PairedMiddle` predictions | `a29655912da2fffea081af5c764280cd8132bd226b0f0fa86bbd222aaaef4045` |

**48 focused tests passed** in 241.980 seconds at `184d73e2e0`.
The focused tests use the native bit checker and simulated Lean
tools. For 312 small cases they compared 125,832 positions against
both the dense reader and the index. Changes to individual words,
base lengths and slopes were rejected. Other tests compared every
prefix on four short cycles and checked the 196 full-width sample
intervals. The complete Python suite was not run.

Shell syntax and the cost checks passed for 94 size bindings and
fields, 229 definitions and 50 polynomial differences. The static
check covered 805 modules and three drivers, including 4,073 distinct
axiom requests and 1,513 public sample proofs. It found no forbidden
tokens outside comments and strings. Nibbles has less than 32 GiB
of physical RAM. Its half-RAM limit rules out the required 24 GiB
Lean invocation. No Lean build, kernel replay or axiom audit ran here.

For the coordinator on bakkie, run serially from the repository root
with a fresh output path.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep both 903-input snapshots, the object manifest, headline driver,
logs and resource measurements. Use `-M49152 -j2 --trust=0 -DwarningAsError=true`
and require only `propext`, `Classical.choice` and `Quot.sound` in the
axiom reports. The headline, standalone halt and main execution
dependency closures have 265, 437 and 677 modules. Verification of the
headline, one-edge clocks, packet and cycle reductions, and both
executions remains open. Individual observation through halt is incomplete.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`1485faad685ce65efd72eeae2847d51b8b853bead980ae4ada87d981e288c70f`. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
is unchanged at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.

## Tranche 85 complete sample divisions and replay evidence

**PARTIAL, UNVERIFIED.** The fetched branch and PR #187 both pointed
to `62b57ed984dd02479391d5e3eb8cd41fdca92c33`. The worktree on
nibbles was reset to that commit and checked clean before editing.
The two machines and the original FPT target are unchanged.

### Twelve first-probe intervals

The [AVX2 checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c)
tested both source bits at each position in four more maximal gaps.
It shared control and height updates within each slice, used calculated
row states and reused zero pages. The tests do not establish continuous
scalar dispatch from the header. The following addresses are half-open
and count from zero.

| Sample | Scan | Start | End | Positions |
| ---: | --- | ---: | ---: | ---: |
| 8 | Final rewind | 175486370971174683878217375990017 | 175486370971174684285942306134267 | 407,724,930,144,250 |
| 9 | Comparison | 197196025111938562238499583470081 | 197196025111938562646224513614507 | 407,724,930,144,426 |
| 10 | Final rewind | 218905679252702440598781790950145 | 218905679252702441006506721094741 | 407,724,930,144,596 |
| 11 | Comparison | 240615333393466318959063998430209 | 240615333393466319366788928574972 | 407,724,930,144,763 |

The 128 new slices added **1,630,899,720,578,035** distinct
positions. After matching both earlier log hashes, the [receipt
audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
checked all 384 ordered records, rebuilt the union at each stop and
checked the entire list of remaining gaps. The twelve intervals span
4,892,699,161,725,189 positions. Another 37 first-probe intervals
remain. The first gap is still $[10774942793723948,24752891320555455)$.
The second stop includes the first.

| Stop | Distinct positions | Missing positions | Gaps |
| --- | ---: | ---: | ---: |
| Two terms | 15,667,641,963,534,754 | 3,256,448,121,114,689,242,960,252,394,064,678 | 6,824 |
| First halt | 15,667,642,094,997,529 | 54,806,021,878,359,603,251,031,839,490,840,356 | 73,023 |

The [partition](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py)
derives cuts from row and scan addresses. It requires equality with
the sorted maximal gaps, including a disjointness test against the
column passes for each interval classified outside them.

| Location of remaining gaps | Two terms | First halt |
| --- | ---: | ---: |
| Padding in the first, penultimate or last row | 1,800 | 30,294 |
| After a probe and before the failed-read window | 588 | 10,086 |
| Between windows from the end of the first row to the penultimate row | 851 | 15,097 |
| Outside column passes | 3,585 | 17,546 |

### Five packets per division

In both calculations the first 49 passes divide one by one at width
$W=2329680994297496$. The [Python schedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_packets.py)
uses four packets for the successful rows, of multiplicities
$1,W-3,1,1$, and one for the failed dispatch. Each successful row
has thirteen constant bands. Four carry word 793 for $W-1$ steps
each. The other nine are singletons. In the last row the dispatch
word changes from 6 to 7 and the comparison verdict from 28 to 29.
The final failed dispatch contributes one step with word 5.

The six-tape reader accepted the schedules and returned the expected
quotient, remainder and clock. The indexed column calculation agreed
at both ends of every band in the first and last rows of each packet.
The ordered lists of 49 `PairedUnit` records agreed at the two stops.
The packets span $49(W(4W+5)+1)$ steps, or
1,063,773,052,897,430,610,425,671,769,409,705. Within those divisions
the earlier row and probe windows already covered 2,614,640 positions
in addition to the twelve bit-tested intervals. Restricting the packets to
the $49\cdot21-12=1017$ remaining sample gaps gives
1,063,773,052,897,430,605,532,972,605,069,876 positions. The audit
subtracts prefix frequencies at each pair of cuts and checks the
first and last word of each gap against the index. These grouped
checks add **zero** individual positions.

The following Lean claims are proposed in `897cd11ed2` and `0bcc81d760`.

* [Unit division](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitDivision.lean)
  and [packet expansion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitPackets.lean)
  cover all rows through the failed dispatch. For width at least four
  the [register trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitPacketRun.lean)
  gives quotient one and remainder zero on the seven-register
  routine without assuming packet acceptance.
* [Five closed reductions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitAcceptance.lean)
  would establish strict acceptance on those isolated registers
  at the actual width. They have not run. On the paired machine,
  `live`, `individual` and `probes` still require an aligned start
  and strict acceptance at dispatch. The last result also fixes
  the starting clock. It covers all four probe interiors per
  sample without an additional check after each probe.
* The [execution driver](lean/HasseCoverChecks.lean) would inspect
  the live operands, submit the packets, then compare the program
  counter, all stacks, clock, run count and word frequencies with
  a separate seek through the failed dispatch. Its `PairedUnit`
  records must match the Python predictions in order. There is
  no Lean execution receipt yet.

### Common bound and kernel replay

The [common time statement](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCommonTime.lean)
in `25c6b2d44d` fixes either named machine before quantifying over
inputs and cover bounds. It requires binary work alphabets and the
output of `Exec.countBits` on the original encoding within
$2A(k)(L+1)^4$ steps for $L=n^2+n+1$. Here $A$ is the proposed
primitive-recursive adaptive factor. Its excess over the paired
factor is $((2k)^{2k}+1)2^{31}\cdot11$. The corollary uses
`Exec.countBits_exact` to recover the original target. The generated
headline driver now has twelve typed checks covering 265 modules.

The [build driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
changes in `2b81edd4dd` and `486b2d2c5c` require consistent owners
for excluded recursive companions and agreement of the headline
exclusions with the corresponding portion of the full audit.
Each successful fresh report compilation appends a SHA-256 entry to
`logs/objects.sha256`. This preserves partial evidence if a later
module fails. Missing, empty or symlinked objects and unexpected
server or private object variants are rejected. The driver checks
the manifest and relevant report objects, including dependencies,
before and after the audits, every replay batch and each execution.
It rechecks all successful objects at the end. These checks only
detect changes at the stated boundaries. They do not certify replay.

### Local checks and coordinator handoff for tranche 85

Use Python 3.12.3 with assertions enabled and GCC 13.3.0 on AVX2.
Run in the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
with private scratch in `work`. Set `prior` and `next` to the
tranche 83 and 84 logs respectively.
They can be regenerated by the same checker with `--first 0 --end 4`
and `--first 4 --end 8` and separate output paths.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 8 --end 12 --jobs 8 > "$work/div.log"
python3 -B check_gap_partition.py "$prior" "$next" "$work/div.log" --end 12 > "$work/combined.log"
python3 -B check_unit_packets.py > "$work/units.log"
HASSE_DIV_EXE="$work/div" nice -n 5 python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits \
  ReceiptTests.test_unit_packets ReceiptTests.test_unit_cuts ReceiptTests.test_unit_receipts
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 62b57ed984dd
```

The native run exited 0 in 913.72 seconds with peak RSS 52,760 KiB.
The increment covered 199,084,438,528 page pairs, 512 further vector
pairs and 25,587 further bit pairs. The combined log contains the
output of the same `report` function after a separate check of the
prior partition and the new slices. The grouped packet comparison
exited 0 in 47.27 seconds with peak RSS 108,576 KiB.

| File | SHA-256 |
| --- | --- |
| Tranche 83 `div.log` | `b25c3aa5f8943289cee2f37ee8964a629b9a7a2454c93ae2ec03562aa95d2e70` |
| Tranche 84 `next.log` | `21e499ff0d9899f91f988157287fa297871061e927b4a44c1fba56bdfd70ff8d` |
| Tranche 85 `div.log` | `f8f8ef47ab2f518cd9a11897177c66b437bdcb032d016065057a238f2b809f81` |
| `combined.log` | `eefcbd794d5cd100e49d1e1e9a8921e7477194c68d0c36ec818bd90d7320255d` |
| `units.log` | `7071868c27d375b3ea639954d4b31ff2cf1349bfe1b31fb5f4496b609cbd65f2` |

**41 focused tests passed** in 85.936 seconds at `0bcc81d760`.
The tests used the native bit checker and simulated the Lean tools.
Across 32 small widths, packet expansions agreed with the dense
reader for 128,892 steps. The reader rejected 1,856 changes to a
word or row multiplicity. Other tests exercised gap cuts, damaged
receipts, inconsistent replay exclusions and changed objects.
The full Python suite was not rerun. Shell syntax and cost checks
passed for 94 size bindings and fields, 229 definitions and 50
polynomial differences.

The subsequent source review in `1c6519aca1` qualified the register store,
division width, probe start and bit conversion to avoid collisions
with names in enclosing namespaces. All 36 selected phase, input,
resource, audit and packet tests passed again in 10.784 seconds.
Static checks covered **801 modules and three drivers** with 4,060 distinct axiom requests,
including 1,503 public sample proofs. A scan outside comments and
strings found no `sorry`, `admit`, `native_decide`, `sorryAx`,
`partial`, `axiom` or `unsafe` tokens.
The half-RAM limit on nibbles is below the required 24 GiB.
No Lean build ran here. There is no new proof or axiom receipt.

On bakkie use an empty output path and run serially from the root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Retain both snapshots of 897 inputs, the generated headline driver,
object manifest, logs and resource measurements. Use
`-M49152 -j2 --trust=0 -DwarningAsError=true` and require only
`propext`, `Classical.choice` and `Quot.sound`. The standalone halt
and main execution closures have 437 and 673 modules respectively.
The headline, one-edge clocks, register reductions, axiom audit,
kernel replay and both Lean executions remain unverified.
Individual observation through halt remains open.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`d2a905d39de1203ef3c07be65e94d58774d5932d3ac71afe2f71681a1910c9b1`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged at
`7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.

## Tranche 84 scan interiors and replay exclusions

**PARTIAL, UNVERIFIED.** Both the fetched branch and PR #187 pointed
to `2093eeea224154be5844de7d5291ab12b28dd78c`. The nibbles worktree
was reset to that commit and checked clean before editing. The machines
and the original FPT target are unchanged.

### Additional bit tests

The [division checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
continued at sample 4. It used 32 slices per gap and the unchanged
[AVX2 loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c).
The four new intervals are half-open, numbered from the header at zero.

| Sample | Scan | Start | End | Positions |
| ---: | --- | ---: | ---: | ---: |
| 4 | Final rewind | 88647754408119170437088546069761 | 88647754408119170844813476213265 | 407,724,930,143,504 |
| 5 | Comparison | 110357408548883048797370753549825 | 110357408548883049205095683693523 | 407,724,930,143,698 |
| 6 | Final rewind | 132067062689646927157652961029889 | 132067062689646927565377891173775 | 407,724,930,143,886 |
| 7 | Comparison | 153776716830410805517935168509953 | 153776716830410805925660098654024 | 407,724,930,144,071 |

The 128 new records cover **1,630,899,720,575,159** positions.
The checker reads both source bits for each position, sharing
control and height updates within each slice. It starts from
calculated row states and reuses pages of zero bits. The result
does not establish uninterrupted scalar dispatch. The four previous
gaps and the four new ones together span 3,261,799,441,147,154
positions.

The [receipt audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py)
used the original 128 records after matching the tranche 83 checksum.
It checked 256 returned states in order, rebuilt the earlier union,
required eight maximal gaps and checked the full remaining list.
The first gap is still $[10774942793723948,24752891320555455)$.
The second stop below includes the first.

| Stop | Distinct positions | Missing positions | Gaps |
| --- | ---: | ---: | ---: |
| Two terms | 14,036,742,242,956,719 | 3,256,448,121,114,689,244,591,152,114,642,713 | 6,828 |
| First halt | 14,036,742,374,419,494 | 54,806,021,878,359,603,252,662,739,211,418,391 | 73,027 |

### Ordered checks inside the scans

A separate [grouped Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py)
compared every interval from just after a periodic probe to the
start of the window 4,096 steps before the next failed read. The
first calculation partitions the arithmetic formula at each possible
change of digit. For signed $v$, the finite mask $v$ XOR $(v\gg1)$
locates the changes even when $v$ is negative. At prefix length $i$
a negative factor adds $2^i y$ to the low product. The calculation
splits at $i$, propagating the signed carry into the high part.
Rewinds traverse the resulting pieces in reverse order.

The second calculation reconstructs all six tapes, reads the column
code and repeats an instruction only on return to its label. It
compares the final file and label with a seek from the factor dispatch.
The two ordered lists of maximal runs agreed, including every change
of word and its position. A separate union sweep required each span
to be a maximal gap before the tranche 83 division work. The two-term
list also matched the beginning of the full list.

| Stop | Intervals | Positions in intervals | Constant intervals | Runs | Most runs in one interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 600 | 729,596,885,063,165,445 | 529 | 911 | 9 |
| First halt | 10,098 | 11,978,326,578,675,854,860 | 8,272 | 51,181 | 2,149 |

The full set includes the eight intervals with separate bit tests.
**Grouped checks add zero positions** to the individual totals.
The other 10,090 intervals in this table remain gaps in those totals.

### Proposed Lean statements

* At `752c61d2e5`, [unit_div_word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitDivision.lean)
  covers comparison, rewind, subtraction and final rewind for every
  leading zero row of one divided by one. The [196 addresses](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionProbes.lean)
  are computed by quotient and remainder from the dispatch clocks.
  The proposed local word is 793 throughout 251,145,639,389,494,206
  positions. Every fourth probe recovers the previous schedule.
* At `8b5ec502a1`, [readGap](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScanInterior.lean)
  follows the live recorder, checks repeated bands and accepts only at
  the requested clock. [Encoding and expansion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInteriorRuns.lean)
  connect a returned run list to the compiled edge and individual
  checker at any position. For the sample scans, `sample_compiled`
  recovers operation digits 1, 1, 3, 3 from the returned word.
  The [Lean driver](lean/HasseCoverChecks.lean) would compare the label,
  file and run tally at the window, then emit `PairedInterior` records.
  The Python driver requires all 600 or 10,098 ordered records.
* At `c3f5cf2234`, [remaining](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapRemainder.lean)
  gives equality of the entire residual list after filling a prefix
  of the first-probe schedule, assuming validated bounds and membership
  in the earlier gaps. The argument recovers both endpoints of each
  maximal interval from point membership.
* At `5769fbf0a0`, [accepted](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroPair.lean)
  reduces the first-probe acceptance premise to a clock, a selector
  that skips 793, a returning branch on four distinct keys and two
  sufficiently long zero runs. It imposes no condition on either
  destination or the unused suffixes. Reaching those files on the
  actual input remains to be checked. These conditional arguments do
  not certify the external checker.

### Headline and kernel scope

Lean 4.35.0's kernel replay omits unsafe and partial declarations.
Even terminating recursion can generate a separate executable
companion. At `1473582e67` the [declaration audit](lean/HasseCoverAudit.lean)
rejects unsafe declarations and requires every partial one to be a
named `_unsafe_rec` companion of a safe definition in the same module.
It lists these companions, includes them in the axiom audit and
separately counts the declarations eligible for replay. The
[verification driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
checks the counts, names and uniqueness at the headline checkpoint
and in the full audit. Eligibility alone gives no kernel receipt.

At `652cca0195` the checkpoint has ten typed checks across the same
264 modules. In addition to the six targets of tranche 83, it checks
the primitive recursiveness of each multiplier and the actual
[paired](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTime.lean)
and [adaptive](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean)
machines on the raw encoding, with respective bounds
$4 f(k) L^4$ for $L=n^2+n+1$. The eligible headline modules still
go to kernel replay before the other 533 modules.

### Local checks and coordinator handoff for tranche 84

Use Python 3.12.3 with assertions enabled and GCC 13.3.0 on AVX2.
Run in the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
with private scratch in `work`. Set `prior` to the tranche 83
`div.log`. To reproduce that file independently, run the first
division command with `--first 0 --end 4` and redirect to `"$prior"`.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --first 4 --end 8 --jobs 8 > "$work/next.log"
python3 -B check_div_receipts.py "$prior" "$work/next.log" --end 8 > "$work/combined.log"
python3 -B check_scan_interiors.py > "$work/interior.log"
HASSE_DIV_EXE="$work/div" python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_combined_audit \
  ReceiptTests.test_scoped_logs ReceiptTests.test_interior_digits \
  ReceiptTests.test_interior_receipts ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_receipts ReceiptTests.test_div_bits
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check 2093eeea2241
```

The native run exited 0 in 1,066.61 seconds with peak RSS 51,744 KiB.
The incremental validation gave 199,084,438,528 page pairs, 512
further vector pairs and 22,711 further bit pairs. The combined
audit ran via the same Python `audit` function with cached earlier
windows and both logs as input. Its two output lines form
`combined.log`. The separate grouped comparison
exited 0 in 276.51 seconds with peak RSS 210,432 KiB.

| File | SHA-256 |
| --- | --- |
| Tranche 83 `div.log` | `b25c3aa5f8943289cee2f37ee8964a629b9a7a2454c93ae2ec03562aa95d2e70` |
| Tranche 84 `next.log` | `21e499ff0d9899f91f988157287fa297871061e927b4a44c1fba56bdfd70ff8d` |
| `combined.log` | `0302c6627564e6d0545e16ad85653208a5d91da4c59f23204fb5be93f9359c43` |
| `check_scan_interiors.py` | `096d315759f38b8973725f89026e8dc05c1ff0f057edd07b8e3d76b8beee629c` |
| `interior.log` | `b1c905d26f8af045cd2fef37ab076a1089af8fd14111ca4282ab5f1169754c74` |

**36 distinct focused tests passed.** The three native and receipt
tests took 95.904 seconds. The 35 phase, input, resource and
receipt tests took 15.435 seconds, with two tests in common.
Small examples compared 103,092 column positions, counting overlapping
test windows. The tests also rejected changes to the order of runs
that preserved their lengths and frequencies, and incorrect replay
exclusion lists. The phase tests simulate the Lean tools. The full
Python suite was not rerun. Shell syntax and cost checks passed
for 94 size bindings and fields, 229 definitions and 50 polynomial
differences.

The static scan covered **797 modules and three drivers** with
4,047 distinct axiom requests, including 1,492 public sample proofs.
It found no `sorry`, `admit`, `native_decide` or explicit `partial`
declarations outside comments and strings. No Lean build ran on
nibbles. Its half-RAM limit is below the required 24 GiB. There
is no new proof, kernel replay or axiom receipt.

On bakkie use an empty output path and run serially from the root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Retain both snapshots of 891 inputs, all logs and resource
measurements, and the generated headline driver. Use
`-M49152 -j2 --trust=0 -DwarningAsError=true` and require only `propext`,
`Classical.choice` and `Quot.sound`. The standalone halt and
main executable closures have 437 and 671 modules respectively.
The headline, one-edge clocks, axiom audit, kernel replay and
both Lean executions remain unverified. Individual observation
through first halt remains open.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`06fb74de88a1ba7ac0514a3a97fa87d6801443d8612e7d1b97bef9e2b9aa4e97`. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
is unchanged at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild on bakkie is pending.

## Tranche 83 sample division gaps and headline replay

**PARTIAL, UNVERIFIED.** The branch and PR #187 both pointed to
`c4c68b7171bf38f43b0808967f4150375ca6a032`. On nibbles the worktree
was reset to the fetched head and confirmed clean before editing.
The changes leave both machines, their budgets and the headline
statements intact. There is no new Lean receipt.

### Four observed intervals

In each of the first 49 divisions the two inputs are one at width
$W=8\cdot66283^3$. Use the first periodic probe in each division and
the window around the next failed read on that scan. The probe and
the window already count. On the empty input the [new replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py)
filled the intervening interval in the first four divisions. The
endpoints below are zero-based absolute times, with the end excluded.

| Index | Scan | Start | End | Positions |
| ---: | --- | ---: | ---: | ---: |
| 0 | Final rewind | 1809137845063656995959716149505 | 1809137845063657403684646292191 | 407,724,930,142,686 |
| 1 | Comparison | 23518791985827535356241923629569 | 23518791985827535763966853772467 | 407,724,930,142,898 |
| 2 | Final rewind | 45228446126591413716524131109633 | 45228446126591414124249061252737 | 407,724,930,143,104 |
| 3 | Comparison | 66938100267355292076806338589697 | 66938100267355292484531268733004 | 407,724,930,143,307 |

At `b0e0e21c12` the harness reads the paired index, reconstructs
all six tapes before the factor dispatch and advances to each slice
by the grouped column interpreter. Each gap has 32 adjacent slices.
The [C checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gap.c) requires the indicated pair
of sources and destinations and enough leading zeros on both
inputs. In comparison the incoming bit, previous bit and flag
are all zero. Rewinding restores the two saved digits. Both labels
return to themselves and have word 793 on zero inputs.

The AVX2 loop reads two independent 8,192-bit pages on each reuse.
It accumulates the OR of all read bits, then requires zero. Each full
page pair has 64 memory-operand `vpor` instructions in the disassembly.
A short final vector tests only live bits. In total 199,084,438,528
page pairs, 512 further vector pairs and 19,547 further bit pairs
give **1,630,899,720,571,995** positions. Control and height updates
are shared within a slice. This is a bit-parallel check from
calculated states. It does not dispatch a separate TM2 instruction
per position or execute the entire prefix without interruption.

For each slice Python checked the returned count, control, word,
six heights and six leading zero counts against an independent seek.
It also checked that the rest of every tape was unchanged. The
[receipt audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py) recomputed the 49
addresses at both stops, read all 128 ordered records and rebuilt
the old coverage from the continuous prefix, indexed windows,
events and short gaps. Each new interval had to equal one maximal
old gap. The new complement had to be the old list with just these
four entries removed. The other 45 candidates get no new credit.
The earliest gap is still $[10774942793723948,24752891320555455)$.

| Stop | Distinct positions | Missing positions | Gaps |
| --- | ---: | ---: | ---: |
| Two terms | 12,405,842,522,381,560 | 3,256,448,121,114,689,246,222,051,835,217,872 | 6,832 |
| First halt | 12,405,842,653,844,335 | 54,806,021,878,359,603,254,293,638,931,993,550 | 73,031 |

The second row includes the first. Both include the earlier
bit-parallel cube and doubling checks.

### Proposed division proofs

At `7c9926fb3b`, [unit_div_word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitDivision.lean)
starts with the local `divWords` trace for one divided by one.
For width $w+1$, every row $i<w$ starts with a zero dividend bit
and a zero remainder. The only nonzero divisor digit is at column
zero in the comparison and column $w$ in the final rewind.
For either scan, columns $1$ through $w-1$ have two zero reads
and two zero writes. The proof indexes the requested row without
expanding the preceding rows.

The [schedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionSchedule.lean) places the
$k$th probe at $\lfloor W^2/3\rfloor+\lfloor W/5\rfloor+4kW^2$
for $0\le k<49$. The right endpoint is the failed read minus
4,096. The sum over all 49 gaps would be 19,978,521,577,157,154.
The [driver](lean/HasseCoverChecks.lean) would infer the row, scan
and dispatch time from live heights and observed words. It requires
the scheduled endpoints and a successful [constant-span test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionGap.lean)
at the file returned by issuing the probe. The 49 `PairedDivGap`
lines are required at both stops. They add no individual coverage.

The proposed `live` theorem is **conditional on acceptance**. It
relates each local word to the compiled edge obtained by inspection
at any depth. `checked` transfers this to the individual checker on
32 slices. At `17a2310560`, [gain and credited](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionUnion.lean)
add a prefix of the division schedule to an earlier validated union
given membership in its gaps. The latter also needs the earlier
word check and acceptance on each new span. At `6bf6ff9cf1`,
[pair_compiled](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionLanes.lean) identifies one
slice, page, vector and bit per instruction, excluding padding.
These statements neither verify the external executable nor
establish that the live Lean test succeeds.

### Earlier kernel and axiom evidence in the build order

Lean 4.35.0's `Lean/Replay.lean` skips partial and unsafe declarations.
At `cf9c51533d` the [polynomial tactic](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseController.lean)
uses structural recursion on expressions. Traversing the function
spine visits complete arguments in order without including the head
or incomplete applications. This removes the sole explicit partial
definition in the source scope. The source scan now rejects that
modifier too. This change concerns a tactic helper.

At `276e2f74a4`, the [verification driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
generates `HasseCoverHeadline.lean` after compiling the headline
dependencies. It checks six typed proofs and their named axioms.
The [combined audit](lean/HasseCoverAudit.lean) now also runs there
with just the eligible owners. This includes private and generated
declarations. For all four roots the closure has 264 modules. Its
17 kernel batches run immediately, before the other 528 modules.
The last 33 batches append to the same log, excluding modules already
attempted. A failed early replay blocks overall success. A failed
root leaves only the eligible subset for the early phase. Later
failures or changed inputs still prevent a full receipt.

### Local checks and coordinator handoff for tranche 83

Run from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) with a private scratch
directory in `work`. Leave assertions enabled. Fault tests deliberately
trigger assertions in subprocesses. Nibbles used GCC 13.3.0 and
Python 3.12.3.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/div" check_div_gap.c
nice -n 10 python3 -B check_div_gaps.py "$work/div" --end 4 --jobs 8 > "$work/div.log"
python3 -B check_div_receipts.py "$work/div.log" --end 4 > "$work/union.log"
sha256sum "$work/div.log" "$work/union.log"
HASSE_DIV_EXE="$work/div" python3 -B check_verify_phases.py -v \
  PhaseTests InputTests ResourceTests ReceiptTests.test_live_div_gaps \
  ReceiptTests.test_div_bits ReceiptTests.test_div_receipts \
  ReceiptTests.test_combined_audit ReceiptTests.test_scoped_logs
bash -n check.sh
python3 -B check-time-bounds.py
python3 -B check-machine.py
git diff --check c4c68b7171bf
```

The eight-worker run exited 0 in 810.89 seconds with a reported
peak of 52,700 KiB. The receipt audit exited 0, and a separate
command-line run reproduced its output byte for byte. The logs
remain in private scratch on nibbles.

| File | SHA-256 |
| --- | --- |
| `check_div_gap.c` | `86df24bb0ee0b11b26bf1cbebc713804e04d917825e6576e515f616660634216` |
| `check_div_gaps.py` | `7e2fe4aa9b340a8517f58d7b00fb7fa63e47b948e840f64168d38460cbffa5df` |
| `div.log` | `b25c3aa5f8943289cee2f37ee8964a629b9a7a2454c93ae2ec03562aa95d2e70` |
| `union.log` | `f86ccd54970d8f6fb2ee42a61437486d7bcbb4ef86c06ef7c432923654ac134c` |

**34 distinct focused tests passed** across the native and phase
runs. The former passed three tests in 88.956 seconds. The final
phase and receipt run passed 33 in 9.007 seconds, with two tests in
common. These include 33,402 scalar reference columns, 44 detected
single-bit faults across both input tapes and both scan directions,
14 rejected changes to the input fields, and tests of missing,
repeated, reordered or altered receipts. The phase tests simulate
the Lean tools. The full Python suite was not rerun. Shell syntax
and cost checks passed, covering 94 size bindings and fields,
229 definitions and 50 polynomial differences.

The static scan passed for 792 modules and three drivers with
4,028 distinct axiom requests including 1,475 public sample proofs.
It found no `sorry`, `admit`, `native_decide` or explicit `partial`
declarations outside comments and strings. **No Lean build ran on
nibbles.** The prescribed 24 GiB exceeds half its physical RAM.
The last bakkie receipt at `b711e49c4796` predates these changes.

On bakkie run a fresh serial build from the root with a new output
directory. Retain both snapshots of 885 inputs, resource measurements,
the generated headline driver and all logs.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Use `-M49152 -j2 --trust=0 -DwarningAsError=true` and require only
`propext`, `Classical.choice` and `Quot.sound`. The halt driver
imports a closure of 437 modules and the main executable 668.
The headline, one-edge timings, both Lean executions, declaration
audits and kernel replay remain unverified. Exhaustive individual
observation through halt remains open.

The [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) SHA-256 is
`43e409672b6c534e44479f4d305f6b88ac3e323a5638b1ccb58b5083dbd7a575`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the
coordinator's build at `7da6eae82cfe`, SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The tranche 83 rebuild is pending on bakkie.

## Tranche 82 unchanged guides and doubling coverage

**PARTIAL, UNVERIFIED.** On nibbles the branch and PR ref both
resolved to `9b9213957e47503c7306a0e5288feafe28894dea`. The worktree
was reset to that commit and confirmed clean before writing. The
headline statements, machines and budgets are unchanged. There is
no new Lean receipt. The earlier bakkie receipt at `b711e49c4796`
predates these changes. The PDF rebuild is pending with the coordinator.

### Strict acceptance of the original submission

The new [statement](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideAcceptance.lean)
`WidthPackets.unchanged` starts from the header of any input with empty
greedy core, with arbitrary search depths. At `widthBoundary I.n`
it uses the actual ordered file on the lead cursor. Folding the strict
reader over the original `submission 66283 I.n` would succeed at
`builder.stop` after exactly `finishCost 66283 I.n` further steps.
`unchanged_plan` specializes this to the original empty-input check,
at absolute time 10,774,805,354,764,982. No hypothesis asserts that
the check succeeded. The proof uses the old retry theorem for the
clock only after establishing strict acceptance.

* The [seek invariant](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrozenReach.lean)
  in `be90270fe4` starts at the actual input header. Keys are unique,
  spans are positive and constant, and consecutive blocks on each
  work tape have unequal bits. The input tape can have adjacent
  equal bits. A unary work tape therefore has one positive block
  or is empty. [Trial cycles](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrozenCycle.lean)
  preserve this property after specialization. A proof only about
  the interpreted store would allow a split run and would not
  justify the same band lengths.
* `c40065a845` and `7970638d37` give the [first return](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineRows.lean)
  and the [tests on unary bands](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStripBands.lean).
  For a product of height $m+3$ and positive row width $w$, the
  first flat row installs all five keys, including any absent scratch
  key. At the start of the middle packet the counter, saved tape and
  destination have heights $(m+2,1,w)$. The counter transfer, copy,
  failed pop, restoration and failed pop give the five words
  $39,199,5,39,5$ with lengths $1,w,1,w,1$.
* In `e035072145` the [ordered prediction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideLine.lean)
  has slopes $-1,1,w$ on these three tapes. The counter residual
  $m+1-i$ is positive for $0\le i\le m$. Both the seed and the
  [shift by one](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideShift.lean)
  require equality of the entire ordered file, including all parked
  tapes. Specialization at $m+1$ gives $(1,m+2,(m+2)w)$.
  The [last flat packet](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideProduct.lean)
  in `38f486b4b9` consumes the last mark and restores the counter.
  A one-row cycle at $m=0$ retains its cycle tag.
* `d4a7bff69e` obtains the [actual code equations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideSites.lean)
  through both embeddings and connects the [live entry](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideEntry.lean)
  to the zero-offset width trace. Setup handles zero labels with
  two failed reads. Three products, the extra copy, the three
  doublings and five drains then [compose](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideRun.lean)
  with the original packet boundaries. `unchanged_index` would
  recover each compiled edge and its predicted word from this
  submission. Lookup misses exactly at and after the given duration.

### Ordered observation through first halt

`29341806ca` compares the [bounded producers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOfferStride.lean)
before and after guide erasure. [strictSlice_travel](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictSlice.lean)
identifies the entire returned state with the result of seeking,
including key order, empty entries and all counters. In `a4143774a7`
[withWidth](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideStream.lean)
uses a strict header prefix, the unchanged twelve packets and a
strict suffix starting with the width reader's returned file. The
remaining budget is calculated from the antichain clock. The
proposed output is the encoding of $n!$ at first halt. The index
would return both configurations at every earlier position.

`beb3c1fbe4` adds an [ordered fold](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketObserver.lean)
over indexed instructions. For a valid schedule, [fill](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseObserveGaps.lean)
uses this fold on the normalized union and issues every intervening
gap on the paired code from an absolute seek. It passes one accumulator
between the two methods. It would agree with a fold of the complete
prefix even for an observer depending on all earlier configurations.
Duplicates add no credit. A reversed or out-of-bounds interval
rejects the schedule. [configurations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideObservation.lean)
specializes this to the complete antichain stream.
The execution time of an exhaustive fold remains an obstacle.

The [driver](lean/HasseCoverChecks.lean) would check the strict
header file, including its ordering, and the combined prefix index
at the six earlier cuts on zero through five labels. It also compares
an overlapping 32-step schedule with all-index and all-direct runs.
A missing index entry in a gap should be immaterial. A missing entry
in the union should reject the run. These Lean tests have not run.

### Independent checks of the guides

At `b3ed67a384` the [ordered Python checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_guide_files.py)
tested 784 layouts, 9,408 packet endpoints and 2,352 first returns.
The scales were 3, 4, 5 and 66,283 with label counts zero through
five and $10^{80}+17$. The smallest case covered all 512 patterns
of absent empty keys. The checker uses parsed local code and a
separate height route. It recomputes first returns, zips the tape
blocks in order and checks the seed, shift and specialization. Eight
corruptions were rejected, including short fuel, a reordered file,
a missing empty key, a slope on a parked tape, a broken band return,
a changed word, an extra row and a split unary run. These tests
neither exercise the Lean label embeddings nor add coverage.

### Doubling schedule and scope of the C replay

Put $x=66283^3$. Level $d\in\{0,1,2\}$ has five loops, each of
length $L=2^d x+1$ including its failed read. Number its loops
$k=0,\ldots,4$ and put $q=10\cdot2^d$. For $0\le i\le q$ the absolute
boundary at index $50(2^d-1)+kq+i$ is

$$582446611078478+5(x(2^d-1)+d)+kL+\lfloor Li/q\rfloor.$$

In `e035072145`, [Doubling.checked](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDoubleCoverage.lean)
specifies Lean's individual checker on any prefix of the 350 slices.
[Doubling.prefix_count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDoubleUnion.lean)
adds that prefix to the four earlier windows. Up to the width exit
the complement is exactly $[\mathrm{cut}(n),\mathrm{cut}(350))$.
At $n=350$ the normalized list of gaps is empty.
`PacketObserver.width_eq` would return the same ordered fold at
every split. In `a17121a3e8`, [loop_word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDoubleWords.lean)
recovers $199,39,199,39,7$ on the five live loops and $5$ on each
failed read. [slice_word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDoubleLanes.lean)
assigns each successful pop in a slice a unique page, vector and
bit. The final failed read has no bit. These statements do not
verify the C code or certify that any external process ran.

The [harness](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_double_steps.py) in
`c48e453444` supplies the [AVX2 checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_double_steps.c)
with the parsed instruction, current label and ten calculated unary
heights. It compares the returned label, heights and duration with
the independent route. A successful pop tests one bit of an immutable
all-true page. The same page is read again on reuse. Volatile vector
operations reduce 256 bits at a time, with eight accumulators and
64 vector reads per 16,384-bit page. A short tail uses full vectors
then individual bits. Only live bits count. Each failed read is
handled separately. The control test and height updates are shared
by a slice. This is a bit-parallel check on uniform tapes, with no
independent PC dispatch or full TM2 execution for each pop.

Scaled checks exercised all fifteen loops at scales 2, 4, 17,
26, 65 and 128, including isolated empty reads. A dense comparison
on scales 2, 4 and 7 matched the one-step reference. In a separate
fault run the checker rejected 165 single-bit changes at eleven
addresses in each of fifteen loops. The regression suite also
checked altered operands, wrong control targets and damaged schedules.
The disassembly on nibbles retained the 64 memory-operand `vpand`
operations per page and the final `vptest`.

### Separate scalar replay after the width exit

In `e0a94c72b7`, [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_prefix.py)
resumes from the mask and heights produced by the empty-input
front computation. It reissues the 5,494 instructions in the
earlier mask window and checks them against the dispatch index.
The final two instructions form the first zero digit. They leave
2,329,680,994,297,495 true marks on `pw`, one true mark on `base`
and one false bit on `z`. The [scalar loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_prefix.c)
starts at 10,774,805,354,770,476. It dispatches once per instruction,
changing a volatile height on every stack action. Each transfer out
of `pw` must give word 39 and each push to `z` word 8. The harness
checks the returned PC and all three heights. The mask window itself
gets no new credit. The paired index supplies the two expected
words after the entry replay and the check of the full alternating
block's boundaries.

The scalar run dispatched **137,438,953,472** instructions
($2^{36}$ transfer and push pairs) and stopped at
10,774,942,793,723,948 with PC 0. The returned heights in order
were 2,329,612,274,820,759 on `pw`, 68,719,476,737 on `base`
and 68,719,476,737 on `z`. Both the two-term and the full-halt
index place the alternating block at
`[10774805354770474,15434167343365466)`. Disassembly retained
the per-instruction control lookup, comparison and height changes.
The regression tests checked both stopping parities against a
one-step reference at five scales. They rejected thirteen changes
to the clock, entry state, instructions or predicted words.

### Coverage receipts

The [lane audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_double_lanes.py)
independently read the final packet and all 350 ordered records.
The three parts contain 50, 100 and 200 slices. They cover
`[582446611078478,10774800961130038)`. The next five drains
are from tranche 78. The page and tail counts are 622,091,940,050
full pages, 16,450 further full vectors and 61,145 scalar bits.
The 15 empty reads complete the total of 10,192,354,350,051,560.

| Word | Positions in the three doublings |
| --- | ---: |
| 199 | 4,076,941,740,020,618 |
| 39 | 4,076,941,740,020,618 |
| 7 | 2,038,470,870,010,309 |
| 5 | 15 |

The union check rebuilt the earlier intervals and short gaps for
both stopping times. It required the ordered slices to fill the
first residual interval exactly and all later gaps to stay unchanged.
The next gap started at the scalar entry. The final check required
the scalar stop to fall strictly inside that gap before adding the
137,438,953,472 instructions. Hence the scalar run shortens the
gap without changing its count. The second row includes the first.

| Stop | Earlier checks plus scalar run | Including bit-parallel doublings | Still missing with both | Gaps with both |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 582,588,451,758,005 | 10,774,942,801,809,565 | 3,256,448,121,114,689,247,852,951,555,789,867 | 6,836 |
| First halt | 582,588,583,220,780 | 10,774,942,933,272,340 | 54,806,021,878,359,603,255,924,538,652,565,545 | 73,035 |

The earlier checks include the tranche 81 parallel cube rows.
Excluding the new bit-parallel doublings leaves 73,036 gaps through
first halt, the first at 582,446,611,078,478. Including them gives
a continuous prefix of 10,774,942,793,723,948 positions. This is
a union of observations from several runs, some starting from
calculated states. No grouped clock computation, diagnostic probe
or repeated check earns additional credit.

All three AVX2 runs and the scalar run exited 0. GNU time
includes the first prefix union check in the first row.
The same C source and binary were used throughout the doublings.
The first harness preceded the addition of the `--logs` reader.
The ordered slice records from all three runs passed that reader.

| Log | Seconds | Peak KiB | SHA-256 |
| --- | ---: | ---: | --- |
| `first.log` | 758.40 | 183,676 | `12d32f34f649c8dddabbc998e3c6d0caaef73bee535f547db572f1d297181d5d` |
| `second.log` | 1,108.93 | 21,480 | `663eacb32bebe70612d581c6a0577e0976752fa5be78368ac4ee445603445580` |
| `third.log` | 1,562.84 | 21,864 | `5d74323099bf67005938de1e8041cd4b544c701fc111ddd0086f3f4566ae6de5` |
| `zero.log` | 709.55 | 56,684 | `fd7d81b925b9277fc7ca45353bc76533fe103f7d521598e93a4e07fafb6e4f8e` |
| `union.log` | 100.40 | 184,536 | `6fa9b5059552381ac61b1421bbff68ebb28c9187dd8f2fcbfd384a9b10cd8dc1` |

At both stops the first remaining gap is
`[10774942793723948,24752891320555455)`. The combined audit's
standard output has SHA-256
`77e934f036b7972a2ae3a29f2876def1040c6243f177a119fd155e4de0c47278`.
The doubling C source has SHA-256
`09415ac8cfbb5ae12e7a552519c019c8acf0cee273cd2032a82074b266a1cc2d`.
For the first 50 slices the Python harness had SHA-256
`1c0a2636225f63c75d29d958c926386ba29835a20cf86446b3103bec78b77d99`.
After adding the reader its SHA-256 was
`ffc15d1e97671b72e9bbd97f70585a802ccf4b580b884acdd000bb466a12cc6a`.

### Local checks and coordinator handoff for tranche 82

Run from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) with
`work` pointing to a private scratch directory on an AVX2 host.
Use GCC on x86-64 with C and Python assertions enabled. Some tests
deliberately trip assertions in subprocesses.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -std=c11 -Wall -Wextra -Werror -o "$work/zero" check_zero_prefix.c
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/cube" check_cube_rows.c
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/double" check_double_steps.c
python3 -B check_zero_prefix.py "$work/zero" > "$work/zero.log"
python3 -B check_double_steps.py "$work/double" --jobs 5 --end 50 > "$work/first.log"
python3 -B check_double_steps.py "$work/double" --jobs 5 --first 50 --end 150 > "$work/second.log"
python3 -B check_double_steps.py "$work/double" --jobs 5 --first 150 --end 350 > "$work/third.log"
logs=("$work/first.log" "$work/second.log" "$work/third.log")
python3 -B check_double_steps.py --logs "${logs[@]}" > "$work/union.log"
python3 -B check_double_lanes.py "${logs[@]}" --union "$work/union.log" --scalar "$work/zero.log"
sha256sum "${logs[@]}" "$work/union.log" "$work/zero.log"
python3 -B check_guide_files.py
export HASSE_CUBE_EXE="$work/cube" HASSE_DOUBLE_EXE="$work/double" HASSE_ZERO_EXE="$work/zero"
python3 -B check_verify_phases.py -v
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
git diff --check 9b9213957e47
```

Nibbles used GCC 13.3.0, Python 3.12.3 and Node v24.24.0.
**All 147 distinct Python tests passed across two runs.**
The integration run passed 143 tests in 1,807.667 seconds. It
started before the ordered-file, lane, scalar and combined-receipt
tests were added. The final focused run passed 34 tests in 43.422
seconds, including the four additions, source membership and all
phase tests. The union of the two sets of passing names matched
the final suite. The phase tests use simulated builds. The shell
syntax and arithmetic checks passed. The latter checked 94 size
bindings and fields, 229 source definitions and 50 polynomial
differences with 11,316 nonzero coefficients.

The static check covers 787 report modules and three drivers.
There are 4,016 distinct axiom requests, including 1,464 public
sample proofs. The headline closure has 264 modules, the halt
driver 437 and the other executable 665. The last 66 modules
address the one-edge clocks. The source scan found no `sorry`,
`admit` or `native_decide` in the checked scope.

**No local Lean build ran.** The 24 GiB setting in the brief
exceeds half the physical memory on nibbles. No smaller cap was
used. Static checks do not elaborate proofs, execute Lean or
measure axiom dependencies. On bakkie run one fresh build in a
new directory from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Use `-M49152 -j2 --trust=0 -DwarningAsError=true`. Keep the logs,
both snapshots of the 877 inputs, wall time and peak memory.
Require the [audit](lean/HasseCoverAudit.lean) to report only
`propext`, `Classical.choice` and `Quot.sound`. The headline,
one-edge clocks, both Lean executables and all 50 kernel batches
remain unverified. Full mode includes the grouped halt. Exhaustive
individual observation through that halt is still open.

The updated [TeX](preprints/hasse-vertex-cover-fpt/paper.tex) has SHA-256
`729a7916712c02755f3495f718a378577347fabc0257f9ef61a87038f57e1589`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is still the
coordinator's rebuild at `7da6eae82cfe`, with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
A rebuild from the tranche 82 source remains pending.

## Tranche 81 strict slices and cube coverage

**PARTIAL, UNVERIFIED.** Nibbles fetched the PR branch and reset the
clean worktree to `030cc70945a64c0efad9f7d08b0a8ceb2ada590b` before
writing. The headline statements, programs and time budgets are unchanged.
The previous bakkie receipt at `b711e49c4796` predates this work.
There is no new Lean execution or kernel receipt. The PDF rebuild
remains with the coordinator.

### Strict packets at arbitrary cuts

These are proposed results in Lean source.

* `c516a5898e` adds a [producer with a budget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBoundedOffer.lean)
  measured in original instructions. It keeps a proposed jump if it
  fits, then considers fewer rows, a shorter band or a single instruction
  when needed. The selection happens before transmission. The proof
  of `BoundedOffer.accept` uses the existing strict reader.
  [OnLog.strictSlice](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictSlice.lean)
  gives its exact stop and expanded words at any live cut. The stop
  clips at first halt. No positive budget or nonempty file is required.
* `b09a92dd50` [regenerates packets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictRepack.lean)
  using the submitted duration and the entry file. `repack_iff`
  says that the regenerated and supplied words agree exactly when
  the previous reader with retries accepts. A comparison uses indexed
  word access and can still visit every position. No speed bound for
  testing equality of compressed lists is claimed.
  [strict_index](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictIndex.lean)
  gives the compiled steps from saved band inputs, including after
  regeneration of an unsupported guide. `strict_run` uses the duration
  of a standalone grouped execution and needs no submission.
* [strict_width](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictWidth.lean)
  applies to the words of the twelve width packets on every empty
  greedy core. `strict_cut` relates any subinterval to the individual
  checker. The new grouping may change the guides and the number
  of packets. **Strict acceptance of the twelve unchanged packets
  from every live width entry remains open.**

The paired program deliberately skips some labels when testing for
a return. In `cd286c583e`, [width_match](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthMatch.lean)
uses the absence of calls inside the width builder to show that its
local labels are all recognized. The site decoder recovers their
addresses through both embeddings. For any two in-range offsets,
`strict_returns` obtains both compiled steps from the regenerated
index. The return test would hold precisely at equal local labels.
The tape operations and equality of the predicted files still need
checking for the unchanged guides.

### Individual checks and coverage

In `22b4fd884a`, [check_interval](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStreamWindows.lean)
starts two cursors at an absolute position. A requested nonempty
interval cannot pass if either end lies beyond halt. `credited_iff`
requires both valid bounds and the compiled action at every position
in the union. Repeated and overlapping intervals add credit only once.
[complete_ranges](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStreamGaps.lean)
checks the normalized union and its complement. A wrong word in a gap
rejects the second pass even when the first pass succeeds. The
proof at `a06ae205f2` splits on the Boolean result before using its
specification.

[observe_ranges](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictObservation.lean)
obtains the stop from a grouped run and the predictions from a strict
index. It would check both schedules without storing a list of all
individual words. The index itself can be large. The return value
credits the initial union only. This algorithm has not run through
halt individually. In particular the theorem is no evidence that
the externally observed windows cover the remaining gaps.

In `c925612ec4`, [check_adjacent](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAdjacentChecks.lean)
relates a split into consecutive intervals to a single check.
[Cube.checked](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCubeCoverage.lean)
specializes the statement to Lean's individual checker at the 256
intervals below. `Cube.residual` computes the remaining gap up to
the width exit. These statements do not verify the C implementation.

### Independent checks of the width words

`20628dc7e2` adds a [polynomial check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_polynomials.py)
of the twelve packets on the parsed local code. Its three cases are
$n=0$, $n=1$ and $n=2+t$ for natural $t$. Each live height must have
nonnegative coefficients and positive constant term. An empty height
must be identically zero. The checker rejects an undecided sign
or support. For each of the three cycles it checks the first return
in five bands, all intermediate supports and the final return with
the same translation. Every intermediate height is affine in the row
index. This suffices for the local unary guards at all rows.

The final width was $8(66283(n+1))^3$ with the size preserved and
the remaining eight registers empty. In each case the total matched
the polynomial parsed from `Builder.finishCost`. At $n=2+t$ the
coefficients in increasing order were
290919190951693363, 290919098687878384, 96973002141685894 and
10774774598625919. This check does not model the entire packed file,
its ordering or the two Lean control embeddings.

The [Lean driver](lean/HasseCoverChecks.lean) in `a722419f75` would
start at the header for zero through five labels. It requires acceptance
of the unchanged guides and the regenerated strict index. For duration
$D$ it also generates strict prefixes ending after $1,2n+2,2n+3$,
$\lfloor D/2\rfloor,D-1,D$ instructions. The last word, its source
label and both sets of tapes must match the full index. The next
lookup must miss. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires six ordered `StrictWidth` lines. The driver also tests
overlaps, faults in each pass, invalid endpoints, an unsupported
setup guide and, in full mode, clipping a request for 107 instructions
to the final 94. The earlier 74 probes retain their tranche 80 addresses.
All these expected Lean outcomes remain predictions. The independent
[Python comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_packets.py)
checked 230,735 steps on scaled empty inputs and 765,094 on scaled
nonempty inputs. It predicted final words 5, 5, 9, 199, 7, 5 at the
six cuts for zero labels and 199, 5, 9, 199, 7, 5 for one through five.

### Closing the first individual coverage gap

At `73f2b2b102` the [Python harness](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_cube_rows.py)
divides the missing cube rows into 256 half-open slices. For cut $j$
from zero through 256 the row is

$$2121056+\lfloor 4391248750j/256\rfloor.$$

The [C interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_cube_rows.c)
gets the test, copy and restore instructions from the parsed program.
It checks their operands, labels, targets and the ten entry heights.
It starts each row from calculated unary heights. Each live row issues
one counter transfer, 66,283 copies, a failed read, 66,283 transfers
back and a second failed read. A successful copy appends a bit to
the width register. The two inner loops use common stack pointers
and a common increment to the width height. They move a bit per
row at every successful transfer. The instruction and branch fix
the action word. The interpreter checks all ten exit heights per
row. Python independently checks the ending label, heights and
instruction count of every slice against the route.

The 256 slices are distinct from the 256 rows a vector can process
at once. The AVX2 loops test each bit of the stack cells in both
directions. The compiler retained the vector loads, tests and stores.
Unused lanes of the last group in each slice receive no credit.
Tests compared small runs at scales 4, 17, 33, 64 and 128 against
the Node prefix and the packed route. Seven single-bit faults,
three changes to instructions and a bad initial height were rejected.
Tests also rejected empty, shifted, repeated and overlong schedules.

The 256 completed slices cover rows `[2121056,4393369806)`.
A separate check of the log found exactly 4,391,248,750 rows and
56,466 unused lanes. It checked every boundary against the formula
above and every logged duration against 132,569 times the row count.
Adding the width entry offset of 1,092,163 gives the absolute range
`[289975032610,582433430571360)`. Its left endpoint is the end of
the tranche 80 prefix. Its right endpoint is the beginning of the
earlier window at the final 66,283 rows. Thus the first gap closed
without double counting. Together with the restoration that follows
these rows, the first 582,446,611,078,478 steps have no coverage gap.
There was no single run of that length. The three doublings in
`[582446611078478,10774800961130038)` account for all 10,192,354,350,051,560
steps still missing before the width exit. Including the earlier
drains gives 582,451,004,713,422 distinct positions before that exit.

The harness recomputed the complement for both stopping times from
the earlier windows, short gaps, probes and arithmetic intervals.
It required every gap after the first to be unchanged. The second
row includes the first. Each adds 582,143,455,538,750 positions
compared with tranche 80. Grouped calculations, repeated checks
and individual diagnostic probes in the driver add no credit.

| Stop | Distinct positions | Positions still missing | Gaps |
| --- | ---: | ---: | ---: |
| Two terms | 582,451,012,804,533 | 3,256,448,121,114,689,258,045,443,344,794,899 | 6,837 |
| First halt | 582,451,144,267,308 | 54,806,021,878,359,603,266,117,030,441,570,577 | 73,036 |

### Local checks and coordinator handoff for tranche 81

Reproduce from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
on an AVX2 host with `work` set to an absolute path to a private
scratch directory. Keep C and Python assertions enabled. The
negative tests deliberately trigger assertions in subprocesses.

```bash
ulimit -c 0
export TMPDIR="$work"
gcc -O3 -mavx2 -std=c11 -Wall -Wextra -Werror -o "$work/cube" check_cube_rows.c
python3 -B check_cube_rows.py "$work/cube" --jobs 5 --slices 256 > "$work/cube.log"
sha256sum "$work/cube.log"
python3 -B check_width_polynomials.py
python3 -B check_width_packets.py
HASSE_CUBE_EXE="$work/cube" python3 -B check_verify_phases.py -v
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
git diff --check 030cc70945a6
```

Nibbles used GCC 13.3.0, Python 3.12.3 and Node v24.24.0. The
five-worker replay and both union checks exited 0 in 1,620.97
seconds. GNU time reported a maximum resident set of 185,160 KiB.
The 258-line log has SHA-256
`509c4c8b675db4e69522ba93029745d35a89b12e798c8fde50f783c5e57e9232`.

**All 141 distinct Python tests passed across two runs.** The
integration run passed 139 tests in 1,979.629 seconds. It started
before the tests for strict receipts and symbolic guards were added.
The 34 focused tests on `cd286c583e` passed in 22.322 seconds,
including both additions, source membership, phase handling, C faults,
packet changes and the Node checks of live cuts. The union of the
two lists of passing tests matched every test name in the final
source. The phase tests simulate build tools.

The static audit at `cd286c583e` covered 753 report modules, three
drivers and 3,891 distinct axiom requests including 1,363 public
sample proofs. The headline closure has 264 modules. The halt
driver imports 437 modules and the other executable driver 630,
counting transitive dependencies. The last 66 address the one-edge
clocks. The arithmetic checks covered 94 size bindings and fields,
229 source definitions and 50 polynomial differences with 11,316
nonzero coefficients.

**No local Lean build ran.** The allowed 24 GiB setting exceeds
half of nibbles' physical RAM. The verification scripts' static
checks do not elaborate proofs, run the executable or report actual
axiom dependencies. On bakkie run one fresh build in a new directory
from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both snapshots
of the 837 inputs, the logs, runtime and peak memory. Check for zero
`sorry`, `admit` or `native_decide` in the claimed modules. Require
only `propext`, `Classical.choice` and `Quot.sound` in the
[axiom audit](lean/HasseCoverAudit.lean). The headline, one-edge
clocks, both executables and all 48 kernel batches await verification.
Without full mode the standalone halt is skipped and the other driver
stops at two terms. Even a successful grouped run would leave
exhaustive individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `151e4d46e7` has SHA-256
`eee5f27116d3e779b1c9bfb26bfcde3214d9412125220470697bcce0af71abf5`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) still has the
coordinator's `7da6eae82cfe` SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its rebuild is pending with the coordinator.

## Tranche 80 indexed execution and width coverage

**PARTIAL, UNVERIFIED.** The PR branch was fetched and the worktree
reset to `dfa222bf2ad65d5683162eeb0924a7a0f38b5a3c` before writing.
The worktree was clean. Xanthe ran the existing Python and Node
interpreters and static checks only. No Lean command, installation,
build or PDF renderer ran here. The bakkie receipt at `b711e49c4796`
predates this increment. The counting program, headline statement
and time budgets are unchanged.

### Acceptance of a fixed width submission

The following are proposed Lean results. The earlier
[plan_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthPacketCheck.lean)
left a comparison at every offset of the width stage. The new
argument derives this comparison for the particular submitted words.

* `f41ce3cdf6` defines [Route.Spells](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRouteWords.lean).
  Its list has the route's duration and gives the action word at the
  actual source of each placed instruction. The proof handles stack
  renaming and changes of jump address. [Division by row length](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowWords.lean)
  selects a test or a body instruction. The [product calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductWords.lean)
  retains the failed read after the last row and the restoration loop.
* `664e15ebcb` transports the list through [both embeddings](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthWords.lean).
  The [twelve packets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthSubmission.lean) depend
  on $n$ at scale $m=66283$. Write $x=m(n+1)$. The products have
  $m,x,x^2$ rows of widths $n+1,x,x$. Each splits off its first
  and last rows. The remaining packets cover setup, the intervening
  copy, three doublings and five drains. At $n=0$ the two empty
  transfers in setup contribute only their failed reads.
* [read_compiled](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthAcceptance.lean) gives the
  action word and the compiled step at every offset when the greedy
  core is empty. The word alone can be read by skipping whole packets
  and bisecting within one packet. Starting at the header,
  `checked_width` would give acceptance by the reader with retries
  and the individual checker, equality of configurations and run
  counts and the exact stop. `checked_plan` specializes this to the
  previous empty-input plan. No successful submission or measured
  endpoint is assumed. A general proof of success of the strict
  guides without retries remains open.

### Complete steps for an accepted interval

`f41ce3cdf6` also adds [storage of submitted band inputs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketViews.lean)
and [lookup in their own grouping](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketLookup.lean).
On strict success, an offset is local to the submitted interval. Its
[compiled transition](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedFront.lean) includes
the absolute position, both configurations and the least source
prefixes needed to reproduce the action word.

In `47d4adc9f9` the [window index](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWindowIndex.lean)
also handles a failed guide. It checks the entire submission with
retries before returning a function. This path can require a fresh
seek from the saved window entry on each lookup. Invalid continuations
release no index. A successful lookup exists exactly below the
submitted length, including when this length is zero.

[indexed_halt_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedHalt.lean) proposes that
a fixed submission yields the complete index through halt exactly
when its expansion is the ordered action list of the original
execution. The final configuration contains the count and the
clock, action bins and run count agree with the standalone execution.
The same index returns the compiled step at every in-range position
and misses from halt onward. `indexed_width` constructs the index
for the fixed width packets from the header. These are statements
about the results of queries. Exhaustive individual execution is
a separate obligation.

### Python checks and predicted Lean output

In `4d2ae51d22` the [Python checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_packets.py)
replayed the full width stage in groups at the original scale for
each size below. It checked the labels at packet boundaries and the
branch, word and register effects of selected instructions from
independently calculated states. The last column gives the number of word comparisons.

| Labels | Packets | Bands | Width instructions | Probes |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 12 | 101 | 10,774,805,353,672,819 | 65 |
| 1 | 12 | 103 | 86,198,319,806,874,954 | 68 |
| 2 | 12 | 103 | 290,919,190,951,693,363 | 68 |
| 3 | 12 | 103 | 689,586,066,379,883,560 | 68 |
| 4 | 12 | 103 | 1,346,847,593,683,201,059 | 68 |
| 5 | 12 | 103 | 2,327,352,420,453,401,374 | 68 |

At smaller scales Python compared every word and all final heights
in 230,735 steps at $n=0$ and $3\le m\le12$, and 765,094 steps at
$1\le n\le4$ and $m\in\{3,4\}$. These 995,829 steps do not enter
the original-scale coverage figures.

The [driver](lean/HasseCoverChecks.lean) would compare the 405
words with the packed instructions and check for a miss at the
endpoint. On the empty input it would query 74 complete steps from the
strict index, including both sides and the interior of the two gaps
in width coverage. It compares the label, action word and every
stack before and after. Other cases cover a rejected later packet,
a clipped guide that requires retry and a zero-length interval.
[Output checking](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) requires six ordered
`WidthSubmission` lines and one `WidthViews` line in addition to
`WidthPackets`. These are **Python predictions only**. No Lean
executable produced a receipt here.

### Individual coverage on the empty input

At `9f4b352400` the [Node interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.js)
issued **289,973,940,447** instructions in one continuous window
`[1092163,289975032610)`. Each self-loop tests the live source height,
applies the unit changes to distinct registers and checks the word.
The empty read branches separately. The interpreter checks all ten
heights at each square and cube row boundary. It saved intermediate
states after 66,283 and 1,060,528 cube rows before continuing to
2,121,056 rows. It received no restart state. [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.py)
compared the intermediate labels, times and heights with the packed
route. The command took 1,119.481 seconds including the union checks
with Python 3.14.4 and Node v24.24.0.

The first 149,380,804,015 instructions in that window were already
counted. The two later windows from calculated states in tranche 78
remain in the union. Only the first gap shrank. The missing width
intervals are `[289975032610,582433430571360)` and
`[582446611078478,10774800961130038)`. No grouped checks, isolated
probes or small-scale trials add positions. The second row includes
the first.

| Stop | Added since tranche 79 | Distinct individual total | Positions still missing | Gaps |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 140,593,136,432 | 307,557,265,783 | 3,256,448,121,114,689,258,627,586,800,333,649 | 6,838 |
| First halt | 140,593,136,432 | 307,688,728,558 | 54,806,021,878,359,603,266,699,173,897,109,327 | 73,037 |

### Local checks and coordinator handoff for tranche 80

Reproduction commands from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) are

```bash
python3 -B check_width_stream.py --long
python3 -B check_width_packets.py
python3 -B check_verify_phases.py
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
git diff --check dfa222bf2ad6
```

**137 distinct Python tests passed across runs.** During integration,
133 tests passed in 779.350 seconds. Two source checks held out of
that run and two further test cases passed in a six-test run in
4.447 seconds. A final 31 tests covering phases, input snapshots,
source checks, packet receipts, dispatch and the union passed in
117.882 seconds. The phase tests simulate the build tools. The
arithmetic checks covered 94 size bindings and fields, 229 source
definitions and 50 differences with 11,316 nonzero coefficients.

The static audit covered 742 modules and three drivers, 3,861 distinct
axiom requests and 1,336 public sample proofs. The headline closure
has 264 modules. The standalone halt driver imports a closure of
437 modules and the other executable driver 621. The last 66 modules
address the one-edge clocks. No static check supplies a kernel or
execution receipt.

On bakkie run one fresh build in a new output directory from the
repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both 823-input
snapshots, logs, runtime and peak memory. Require zero `sorry`,
`admit` or `native_decide` in the claimed modules and only
`propext`, `Classical.choice` and `Quot.sound` in the
[axiom audit](lean/HasseCoverAudit.lean). Both executables, all
47 kernel batches, the one-edge clocks and the headline still need
verification. Without the full-mode setting the standalone halt is
skipped and the other driver stops after two terms. Even a successful
grouped run would leave exhaustive individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `a5bd106da5` has SHA-256
`a273e177a67de69ed8dd67e4ec97b6db6ecd3ed2a856f8ba62b48b11fc73bc6c`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 79 grouped execution and individual checks

**PARTIAL, UNVERIFIED.** Fetching the PR branch and resetting to
`96264cca089c70af92e9fe473b23ddb2bf2000ef` left the worktree clean.
Xanthe ran the existing Python and Node interpreters and static checks.
No Lean command, build, installation or PDF renderer ran here.
The earlier bakkie receipt at `b711e49c4796` does not cover this work.
The counting program, headline statement and budgets are unchanged.

### One execution through halt

These are proposed Lean results. No output from a Lean execution of
this tranche is available.

* `4d8484c61f` adds a [packet reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketFallback.lean)
  that first tries the submitted guide. If that fails it retries the
  same tile from the original file, issuing each word. A failed retry
  rejects the entire continuation. [OnLog.retry_stream](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketExact.lean)
  characterizes acceptance with an arbitrary unread suffix. In
  `OnLog.retry_exact` the suffix is empty precisely at halt. The test
  applies to each fixed submission. The previous `packets_iff` allowed
  choosing a different encoding of the same words.
* `7e36698e68` compares the [reader and individual cursors](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketTandem.lean)
  after any successful prefix. They would agree on time, both the
  control label and the complete stack file, and the number of maximal
  runs of equal words. [solo_pair](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSoloRun.lean) projects
  the paired producer and packet reader onto a single grouped run.
  Its result includes the producer's actual file layout and full tally.
  The [same grouping](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSoloObservation.lean) would work at
  every handoff, with no retry and with the original compiled step
  at every absolute address. The projection omits the second execution
  and stores no transcript. It does not physically dispatch every
  instruction. An unsupported external packet could still require
  individual work proportional to its entire expansion.
* `135e56bd8e` gives the [standalone driver](lean/HasseCoverHalt.lean)
  its own `solo.log` in full mode. It starts on the encoded empty
  poset with search depth 65,536, without sample data, requested
  positions, supplied duration or tile cap. Its import closure has
  437 modules. After kernel replay, the [script](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  runs it before the 611-module window driver whenever its own imports
  compiled. Each driver can report a result if the other fails.
  A failed phase still fails the overall check.

The standalone phase requires three standard-only axiom reports for
`solo_pair`, `solo_halt` and `empty_solo`. It checks the halt label,
one output bit and every other stack, then compares three ordered
receipt lines. The [clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_empty_clock.py),
[frequency model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_full.py) and
[run counter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_word_runs.py) predict
54,806,021,878,359,603,266,699,481,585,837,885 transitions,
36 positive buckets including 50 occurrences of word 29, and
625,957,327,019,178,971,757 maximal runs. The script requires every
bucket and both endpoint words. Matching counts alone cannot prove
the order.

### All width steps in groups

The [twelve packets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthPackets.lean) in `f516e48cb3`
use 101 bands. Each unary product has a separate first row, an
interior family and a final row followed by restoration. The first
row opens two tapes and the last consumes the counter. The other
three packets cover setup, the intermediate copy and the three
doublings followed by five drains. A failed read has its own word.

In `cb4ba3f01d` the [duration proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthPacketCheck.lean)
reduces the sum of the band areas. The proposed `window` equivalence
tests any fitting submission against the independent packed width
index at every offset. The empty-input specialization `plan_iff`
uses the calculated duration. Neither equivalence asserts that a
specific submission passed the Lean checker. `7481b94c34` makes
the endpoint arithmetic explicit.

In `1c1644a771` [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_packets.py) checked
the entire width stage on the parsed labels. It threaded the heights
through all packets. For each repeated row it checked the same
branches and translation at both ends of the family. Both the
lower bound for a successful transfer and the equality for a failed
read are affine conditions. This grouped check covered
10,774,805,353,672,819 steps, including the two intervals still
missing from individual width coverage. Python also matched every
instruction in 230,735 steps at ten small scales. Tests rejected
changes to the word and length of each band and both one-row changes
to each repetition count.

The [window driver](lean/HasseCoverChecks.lean) would start the strict
check on the live width entry and compare the file and tally with the
ordinary grouped traversal at the mask reader. It tests retries on
clipped spans, an invalid word and, in full mode, requests at halt.
The following line is a **prediction only** for either mode.

```text
WidthPackets start 1092163 packets 12 bands 101 stop 10774805354764982 width 2329680994297496.
```

### Individual dispatch on the empty input

In `a4f4de66ac` [Node](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.js) used local
registers for self-loops with distinct source and destination stacks.
It tested the source height, applied the unit changes and checked the
action word at every step. It checked all ten heights at each product
row boundary. The [prefix run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.py) received
neither restart state. It issued 149,380,804,015 instructions in
`[1092163,149381896178)`, from width entry through 1,060,528 cube rows.
It took 617.865 seconds including the union calculations, with
Python 3.14.4 and Node v24.24.0.

The first 17,574,738,610 positions in that window were already
counted. The two later windows from calculated states in tranche 78
remain in the union. Only the first gap shrank. The remaining width
intervals are `[149381896178,582433430571360)` and
`[582446611078478,10774800961130038)`. No grouped step was added
to the individual totals. The second row includes the first.

| Stop | Added since tranche 78 | Distinct individual total | Positions still missing | Gaps |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 131,806,065,405 | 166,964,129,351 | 3,256,448,121,114,689,258,627,727,393,470,081 | 6,838 |
| First halt | 131,806,065,405 | 167,095,592,126 | 54,806,021,878,359,603,266,699,314,490,245,759 | 73,037 |

### Local checks and coordinator handoff for tranche 79

Run the local checks in the report directory.

```bash
python3 -B check_width_stream.py --prefix
python3 -B check_width_packets.py
python3 -B check_verify_phases.py
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
git diff --check 96264cca089c
```

**133 distinct Python tests passed across runs.** All 130 then
present passed in 649.236 seconds. A 26-test run including the
three new packet and coverage tests passed in 80.448 seconds.
A final 26 tests covering inputs, phase handling, packets and
prefix dispatch passed in 2.527 seconds. The phase tests simulate
the build tools. The arithmetic checks covered 94 size bindings and
fields, 229 source definitions and 50 differences with 11,316 nonzero
coefficients.

Static checks covered 732 modules and three drivers, 3,824 distinct
axiom requests and 1,316 public sample proofs. The headline closure
has 264 modules. The 66 one-edge modules follow the first 666.
The full audit, 46 kernel batches, both executable drivers, the
one-edge clocks and headline verification remain pending.

On bakkie run a single fresh build in a new output directory from
the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Without this setting the standalone halt is skipped and the window
driver stops after two terms. Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`,
both 813-input snapshots, logs, runtime and peak memory. Require zero
`sorry`, `admit` or `native_decide` and only `propext`, `Classical.choice`
and `Quot.sound` in the [audit](lean/HasseCoverAudit.lean).
Exhaustive individual observation would still remain open after a
successful grouped execution.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `d6e7de247f` has SHA-256
`5539ee1cd0c2911a4b32fd47076e5d4001e5cebe6ae571d40926479e8a12f6c3`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 78 streaming individual observations

**PARTIAL, UNVERIFIED.** Fetching the PR branch and resetting to
`b024260d4f7618829531331122c72b323a867c00` left the worktree clean.
Xanthe ran Python, the existing Node interpreter and static checks.
There was no Lean run, build, installation or PDF rebuild. The earlier
bakkie receipt at `b711e49c4796` does not cover these changes. The paired
program, target and time budgets are unchanged.

### Checking every word in order

The following statements describe proposed Lean proofs. They await
elaboration, kernel replay and the axiom audit on bakkie.

* In `adce32b180` [two live cursors](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandem.lean)
  exchange roles after each block. One issues individual instructions
  while the other travels in groups. At a handoff, `joined` identifies
  the two configurations and run counts. `block_spec` and `block_rest`
  describe the observer's accumulator and the unread suffix, including
  a block clipped at the first halt.
* In `709e0fd624` the [continuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemHalt.lean)
  selects each positive block size from the current accumulator. Starting
  at the header, `complete` identifies the result with the ordered fold
  on both configurations of every compiled step. No commutativity
  assumption is needed. From any handoff, `finish_output` gives the
  encoded count on both machines at the first halt.
* In `5aeac04148` the [word comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFirstMismatch.lean)
  needs a counter and a flag in addition to the predictor and machines.
  On a mismatch the counter freezes at the first bad position while
  both machines continue. The [checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemCheck.lean)
  distinguishes a short block from a complete match. Its `verify_iff`
  requires the correct halt time and the predicted word at every
  compiled transition, for any independent lookup depth. The program
  tests the claimed time only after execution.
* In `89beacd235` [width prediction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemWidth.lean)
  uses a separate packed index. For an empty core, `check_width`
  covers any interval inside width construction, including the entire
  stage or an empty interval at its exit. Both cursors compute the
  starting state from the header.
* In `87cf81e94f` the [consumer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemTile.lean)
  looks up each prediction inside the current tile. The live program
  determines the actual instructions. For any supplied list of tiles,
  [`consume_exact`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemRun.lean)
  characterizes acceptance through halt by equality of the expansion
  with the unread words. In `cross_check` a third, grouped execution
  supplies one tile at a time from the encoded input. All three would
  halt with the count, without a prior run, supplied clock or stored
  transcript. The reference log occurs in the proof. **The execution
  still needs an individual dispatch per transition.** The roughly
  $5.48 \cdot 10^{34}$ individual steps predicted for the empty input
  remain beyond the scope of the runs recorded here.

### Individual width checks on the empty input

In `415e5d2e44` [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.py)
parses the unary width program and passes its instruction table to
[Node](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_stream.js).
Every bit in the ten unary registers is true, so their heights suffice.
The interpreter dispatches on the current label, tests the heights,
performs the reads and pushes and compares the resulting base-five
action word at each step. It checks all heights at each product row
boundary. Python compares the returned counts, labels and heights
against the [width index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_route.py).
For $m=66283$, the maximum height $8m^3=2329680994297496$ and all local
counts fit below $2^{53}$. Python keeps the absolute positions as
integers because the exit position exceeds that threshold.

The standalone run took 508.324 seconds with Python 3.14.4 and Node
v24.24.0. The first window starts with the scale from the preceding
stage. The next two start from calculated states. Endpoints count
from zero and exclude the right end.

| Section | Start | End | Steps issued |
| --- | ---: | ---: | ---: |
| Setup, all square rows, restoration, first 66,283 cube rows | 1,092,163 | 17,575,830,773 | 17,574,738,610 |
| Last 66,283 cube rows and restoration | 582,433,430,571,360 | 582,446,611,078,478 | 13,180,507,118 |
| Five final drains | 10,774,800,961,130,038 | 10,774,805,354,764,982 | 4,393,634,944 |

Of the 35,148,880,672 instructions issued, 17,499,103 overlap earlier
checks. The union gains **35,131,381,569** positions at either stop.
The second row below includes the first. The full stop comes from
the compressed model.

| Stop | Previous distinct | New distinct total | Positions still missing | Gaps |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 26,682,377 | 35,158,063,946 | 3,256,448,121,114,689,258,627,859,199,535,486 | 6,838 |
| First halt | 158,145,152 | 35,289,526,721 | 54,806,021,878,359,603,266,699,446,296,311,164 | 73,037 |

The interval sweep replaces the first gap
`[18591266,10774805354764982)` with two smaller ones. The middle cube
rows occupy `[17575830773,582433430571360)` and the three doublings
occupy `[582446611078478,10774800961130038)`. Every later gap is
unchanged. This split increases the number of gaps by one.

### Driver predictions and local checks

In `f8f30bb693` the [Lean driver](lean/HasseCoverChecks.lean) tests
the last square row, restoration, two cube rows and seven indexed
instructions across the failed square test. It compares the cursors
at each handoff and tests rejection of a wrong final word. In full
mode it also checks the last 94 caller instructions from a live
checkpoint, including a short stream, an extra instruction and first
discrepancies at offsets 0, 17 and 93. These smaller checks add no
positions to the union above. The following lines are **predictions
only**. The second requires full mode.

```text
PairedTandem width 8788560892 test 8788693461 cube 8788759746 stop 8789024884 mismatch 8788759745.
PairedTandem tail 54806021878359603266699481585837791 short 54806021878359603266699481585837884 halt 54806021878359603266699481585837885.
```

The standalone width run is separate from the Lean driver. To reproduce
the local checks from the report directory, use the following commands.

```bash
python3 -B check_width_stream.py
python3 -B check_verify_phases.py
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
git diff --check b024260d4f76
```

**127 distinct Python tests passed across runs.** All 125 then present
passed in 812.176 seconds. A 25-test run including the new receipt
checks passed in 1.104 seconds. In `542dbba45a` a regression test pins
the window endpoints and both union counts. The final 28 tests passed
in 80.775 seconds, covering input and phase handling, the width ledger,
stream and receipt checks. The tests include six small scales and
mutations of the instruction, restart state and exit. The phase tests
use simulated build tools. The arithmetic checks covered 94 size
bindings and fields, 229 definitions and 50 differences with 11,316
nonzero coefficients.

The static plan covers 725 report modules and both drivers, with 3,806
distinct axiom requests including 1,304 public sample proofs. The
headline closure has 264 modules, the executable driver 607,
`HasseTandemRun` 437 and `HasseTandemWidth` 454. The 66 one-edge
modules follow the first 659. This checks source structure only.

### Coordinator handoff for tranche 78

On bakkie run one fresh build per worktree with a new output directory,
from the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Without the environment setting the paired check stops after two terms.
Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both 804-input
snapshots, logs, runtime and peak memory. Require zero `sorry`, `admit`
or `native_decide` and only `propext`, `Classical.choice` and `Quot.sound`
in the [axiom audit](lean/HasseCoverAudit.lean). The headline theorem,
one-edge clocks, 46 kernel batches, axiom audit and full executable
checks are pending. Even a successful grouped run would leave
exhaustive individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`3d9acf5561` has SHA-256
`9fdbabaad6b6591892d35a5a8fadb2514c7c3b5a1d5f2169bf54858ece711f23`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 77 replaying missing intervals

**PARTIAL, UNVERIFIED.** Fetching the PR branch and resetting to
`ccab018ba4152d80a0aa3f2c4ad9b910186402f3` left the worktree clean.
Xanthe ran Python and source checks only. There was no Lean run,
build, installation or PDF rebuild. The paired program, target and
time budgets are unchanged. All new Lean claims below await bakkie.

### From a list of windows to issued instructions

* `fbbd43915b` adds the [complement of a validated union](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMissingRanges.lean).
  A successful [count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIssuedRanges.lean)
  validates the endpoints. The sweep skips empty intervals, including
  those strictly inside a gap. It retains only the running right end
  and the gaps already found. The proposed `gaps_exact` says that the
  resulting intervals are nonempty, ordered, strictly separated and
  cover precisely the missing positions below the stop.
* `61a3973561` adds [replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapReplay.lean)
  from the header on a single live stack file. A seek travels to
  each next start, then `Checkpoint.observe` issues each instruction
  in that interval. The return value contains actual starts, ordered
  words and a checkpoint at the requested stop. `replay_spec` compares
  those blocks with slices of the uncompressed reference log. The
  replay receives neither the log nor intermediate stacks.
* `34387321e8` adds [selection](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapSelection.lean).
  Each missing position belongs to exactly one interval, so filtering
  the schedule by a predicate and its negation partitions the gaps.
  In `310d038c5a` the [prefix recorder](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedGaps.lean)
  uses events already recorded at the current stop. Given a successful
  count of their union with supplied windows, `refill_spec` requires
  the replay to rejoin the same configuration. `refill_residual`
  identifies the positions left over in terms of the compiled step,
  windows, event selector and new words. Taking the stop as a length
  cap selects every gap in `refill_all`. These statements still rely
  on the observer for the provenance of the supplied windows.
* `3df93e3301` adds [a second pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWindowLedger.lean)
  that reissues the windows themselves by complementing the gaps.
  The proposed `ledger_count` equates the claimed union size to the
  number of positions with an actual word in this new pass. For any
  separated schedule within a legal prefix, `ledger_partition`
  assigns every compiled transition to one of the two passes, with
  its unique word. The lookup of both endpoint configurations can use
  a third search depth.
* `32560ccd69` removes the schedule and time hypotheses from the
  [through-halt construction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSplitObservation.lean).
  The initial grouped execution stops on the program counter. For
  any block size $w+1$, the second pass takes the second block of
  each complete pair. The first takes the complement, including any
  incomplete final pair. The proposed `split_complete` says both halt
  with the encoded count and exactly one reads the action word of
  each compiled step. Together they would store one word per step.
  **No full run of this construction has been attempted.** Even on
  the empty input it would store about $5.48 \cdot 10^{34}$ words.

### Empty-input observations

In `34387321e8` [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_replay.py)
takes the [previous interval sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_issued_ranges.py)
as a schedule. It checks the two failed reads at the start of width
construction on the entry heights. From the grouped width output
onward it splits constant runs at requested positions, restores
alternation in paired loops and issues ripple steps with their carry.
It rejects any requested position skipped by a grouped operation.
It compares clock, action counts and stacks with a separate grouped
run after sampling, each term, restoration and cleanup as applicable.
Every returned word agrees with the [index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_index.py).
A new sweep using actual lengths leaves exactly the longer gaps.

| Stop | Previous distinct | Gaps of length at most 1,024 | Issued in gaps | Distinct after replay |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 9,182,843 | 200 | 434 | 9,183,277 |
| First halt | 140,540,384 | 40,311 | 105,668 | 140,646,052 |

In `0754c15739` the [width check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_ledger.py)
starts at position 1,092,163 with scale $m=66283$. It runs the parsed
width program on ten unary registers, storing one byte per issued
instruction. Write $M$ for $m$ copies of 39 followed by 5 and $C$
for $m$ copies of 199 followed by 5 and $M$. The setup reads
$5,5,9$, then $m$ copies of $(39,199,5,39,5)$, then 5, $M$ and $C$.
Each square row reads 39 followed by $C$. The check compares all
530,271 setup words and 128 rows of 132,569 words each. At all
129 cuts, including the final one, the register heights must agree
with the indexed state and with $(0,m,1,m-j,m,mj,0,j,0,0)$ after
$j$ rows.

Of these 17,499,103 positions, the first two were just filled by the
short-gap check. The third was already selected before this tranche.
This leaves **17,499,100 further positions**. The first gap now begins
at 18,591,266 and ends just before 10,774,805,354,764,982, numbering
from zero. Every other surviving gap is unchanged.

| Stop | New distinct | Total distinct | Gaps left | Shortest gap | Positions outside individual coverage |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 17,499,534 | 26,682,377 | 6,837 | 407,724,930,142,686 | 3256448121114689258627894330917055 |
| First halt | 17,604,768 | 158,145,152 | 73,036 | 407,724,930,100,735 | 54806021878359603266699481427692733 |

Each second row includes the first. The totals count positions with
individual action checks, including earlier windows from calculated
states. Grouped crossings and clock predictions add no positions.

### Driver and checks for tranche 77

In `0a2d90e319` the [driver](lean/HasseCoverChecks.lean) starts a
fresh replay for each stop. It requires the same control, all stack
contents, time, maximal runs and action counts in both directions.
It checks the returned spans and the entire residual schedule. The
[receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires all the `PairedGap` and `PairedResidual` lines in order,
201 for two terms and 40,513 in full mode. In `0754c15739` and
`32560ccd69`, the driver also uses two complementary passes over the
prefix ending at 18,591,266. It checks the width words, spans,
rejoined state, register heights, exact union and updated gaps.
The checker requires one shared `PairedSquare` line and a separate
`PairedPrefix` line for each stop. These are
predictions for the Lean driver. No Lean output has been collected.

The following commands ran in the report directory. The phase tests
use mock build tools.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_gap_replay.py
python3 -B check_width_ledger.py
python3 -B check_verify_phases.py -v
python3 -B -m unittest -v check_verify_phases.InputTests check_verify_phases.PhaseTests \
  check_verify_phases.ReceiptTests.test_width_ledger \
  check_verify_phases.ReceiptTests.test_width_ledger_receipts \
  check_verify_phases.ReceiptTests.test_gap_replay_receipts
python3 -B -m unittest check_verify_phases.InputTests check_verify_phases.PhaseTests
git diff --check ccab018ba415
```

**123 distinct Python tests passed across runs.** All 121 tests then
present passed in 665.177 seconds. The 25 targeted tests, including
the two new width tests, passed in 84.617 seconds. The final 22
input and phase tests also passed after the schedule change. The
small arithmetic comparisons covered 256 cases and 8,320 issued
positions. Receipt tests reject wrong modes, changes, omissions,
repetition and reordering. The polynomial checks covered 94 size
bindings and fields, 229 definitions and 50 differences with 11,316
nonzero coefficients.

The static plan covers 718 report modules and both drivers, with
3,785 distinct axiom requests including 1,283 public sample proofs.
The headline closure has 264 modules, the executable driver 600,
`HassePairedGaps` 431, `HasseWindowLedger` 432 and
`HasseSplitObservation` 433. The final 66 one-edge modules follow
the first 652. This checks source structure only.

### Coordinator handoff for tranche 77

On bakkie run one fresh build with a new output directory, from
the repository root.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Without the environment setting the paired check stops after two
terms. Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both
795-input snapshots, logs, runtime and peak memory. Require zero
`sorry`, `admit` or `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` in the [axiom audit](lean/HasseCoverAudit.lean).
The headline theorem, one-edge clocks, 45 kernel batches, axiom
audit and full executable checks are pending. A successful grouped
run would still leave exhaustive individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`e8f5275473` has SHA-256
`ea3278a8ef3bfe8f2d6ef1931b32840e8719785480c0e88e81b3c2968be9f644`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 76 transfer order and individual coverage

**PARTIAL, UNVERIFIED.** The fetch and hard reset to
`98e34afe736ef9338e210fcbed975ff14aad698b` left the worktree clean.
The source changes through `493526618d` have static review and
Python evidence only. Xanthe ran no Lean, builds, installs or PDF
commands. The paired program, theorem target and budgets are unchanged.

### Comparing all transfer positions

Counts, run lengths and selected ranks can miss changes in order.
For example, reversing a whole row exchanges the forward and rewind
scans while preserving the two totals and the number of runs.
The [classifier](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseColumnTags.lean)
assigns tags 1 and 2 to sample transfers, 3 and 4 to Lagrange
transfers, 5 to an invalid transfer on a recognized path and 0 to
other instructions. In each pair the lower tag is forward.

Let $W=2{,}329{,}680{,}994{,}297{,}496$ and let $z$ denote the
forward tag. Write $a^m$ for $m$ repetitions of $a$. A successful
row dispatch contributes 0. The following sequence occurs once in
a product row and twice in a division row.

$$z^W,\ 0,\ (z+1)^W,\ 0$$

Each zero here is a failed read. A pass has $W$ rows. The failed
dispatch at the end begins the next gap of zeros. The empty input
has 49 sample divisions, 4,949 products and a final division.
The proposed check includes the initial gap and the suffix to halt.

* `8cb2d018a1` adds [row templates](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTagPattern.lean).
  The bit runs in a scan can change length between successive rows.
  Adding adjacent lengths with the same transfer tag can cancel
  their slopes. The checker tests positivity at both ends before
  adding, then requires constant combined lengths for mixed rows.
  A tile of just one tag needs only its total length.
* `9d4ac3d2b5` adds the [matcher](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTagMatch.lean).
  It consumes a prefix of one run or a whole number of copies of
  one row. Unsupported alignments fail. The proposed `exact_match`
  says that reaching the end with no remainder implies equality
  of the two expanded sequences. Expansion appears only in the
  specification.
* In the same commit [`guided_views`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedViews.lean)
  compares a shared producer with the two standalone executions.
  The packet reader uses its own stacks. The other consumer sees
  the labels, addresses and actions for the rank queries and the
  schedule. Conditional on acceptance, [`ordered_exact` and
  `ordered_position`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderedSurvey.lean)
  identify the tag at every position with the class of the indexed
  compiled step. The lookup can use a different search depth.
  An entire class can contain different words and stack contents.

In `a4a6b04c66` the [driver](lean/HasseCoverChecks.lean) obtains
each pass start and type from the first probe in that pass. In
full mode a fresh producer and reader start at the header. The
survey checks the schedule while answering the 21 earlier rank
queries. A residual schedule or failed match rejects the run.
[Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_tag_pattern.py)
predicts the 4,999 `PairedOrder` lines and final gap from the
dispatch clocks and register wiring. Acceptance by the Lean
producer remains untested.

Python compared all 264,664 positions in 488 small arithmetic
examples and checked the compressed schedules of four isolated
wide passes. The tests reject a reversed row with unchanged
counts, a changed slope, wrong repetition counts and a missing
or extra tile. Both driver modes require the four wide
`ColumnOrder` lines. These examples add no paired positions.

### Individual observations at failed reads

Also in `a4a6b04c66`, [`boundary_spec` and `boundary_compiled`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScanBoundary.lean)
relate every word in a window to its absolute position and compiled
step. Given tape height $h$ and radius $r<h$, the recorder issues
the probe, seeks over $h-r-1$ instructions and issues $2r+1$
individually. The driver would use live stacks. It retains the
old central 17 words as `PairedScan` and reports the full 8,193
words by run length as `PairedBoundary`.

The [Python reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_replay.py)
starts from a calculated intermediate row. It compares each action
with the positional index and checks the control and all six tapes
on rejoining a separate grouped execution. The [interval checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_scans.py)
exclude overlaps with the other windows, earlier literal ranges,
selected events, probe approaches and the first, penultimate and
last rows. Each sampled failed read adds $8193-17=8176$ positions.

| Stop | Windows | Previous individual | New individual | Distinct individual | Gaps |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 600 | 4,277,243 | 4,905,600 | 9,182,843 | 7,037 |
| First halt | 10,098 | 57,979,136 | 82,561,248 | 140,540,384 | 113,347 |

The first row is a prefix of the second. The first uncovered
position in both runs is 1,092,163, numbering from zero. The last
gap through halt ends immediately before the 94-step caller suffix.

### Counting individual coverage

In `582dd5bbbe` the [counter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIssuedRanges.lean)
sorts half-open intervals by start, rejects reversed intervals and
endpoints beyond the stop, and maintains the largest previous end
$H$. An interval $[a,b)$ contributes $\max(0,b-\max(a,H))$.
Each selected event contributes a singleton interval to the same
union. The proposed [`coverage_exact` and `coverage_full`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedCoverage.lean)
give its cardinality and characterize equality with the halt time.
At every earlier position the indexed compiled step must either lie
in a supplied interval or have a selected action word. These results
assume the observer supplies the actual intervals. Counting a list
of ranges alone cannot establish which instructions were issued.

In `493526618d` the driver records literal windows, issued strips,
probe approaches and probes, scan ends, 19-step windows and the
94-step suffix. A repeated strip advances the clock without adding
an interval. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires `PairedCoverage` after two terms and, in full mode, at halt.
An [independent sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_issued_ranges.py)
recovers the windows from the operands and clocks, counts active
intervals at their endpoints and sums the lengths of the gaps.
It gives these predictions, including steps still grouped.

| Stop | Steps | Outside individual coverage |
| --- | ---: | ---: |
| Two terms | 3256448121114689258627894357599432 | 3256448121114689258627894348416589 |
| First halt | 54806021878359603266699481585837885 | 54806021878359603266699481445297501 |

### Checks and coordinator handoff for tranche 76

Commit `0083666a26` follows the earlier conditional lemma repair
for warnings treated as errors. The 41 files differ from the base
only by 71 substitutions of `ite_eq_left` for `if_pos` and 58 of
`ite_eq_right` for `if_neg` in that commit. The final source scan
found neither old name, proof placeholders, native decisions nor
new axiom declarations outside comments and strings.

The following checks ran from the report directory. The phase
tests mock the build tools.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py -v
python3 -B check_issued_ranges.py
python3 -B -m unittest -v check_verify_phases.InputTests check_verify_phases.PhaseTests \
  check_verify_phases.ReceiptTests.test_union_of_issued_ranges \
  check_verify_phases.ReceiptTests.test_issued_range_receipts
git diff --check 98e34afe736e
```

**118 distinct Python tests passed across two runs.** The suite
passed all 116 then present in 632.911 seconds. The two additional
coverage tests and 22 repeated tests passed in 43.227 seconds. The
new tests include all triples of intervals for limits 0 through 5,
malformed intervals and altered counts. The final 22 input and
phase tests passed again. The polynomial check covered 94 size
bindings and fields, 229 definitions and 50 differences with
11,316 nonzero coefficients.

The static plan covers 712 report modules and both drivers, with
3,764 distinct axiom requests including 1,271 public sample proofs.
The headline closure contains 264 modules, the executable driver
594, `HasseOrderedSurvey` 460 and `HassePairedCoverage` 427. The
final 66 one-edge modules follow the first 646.

For the coordinator on bakkie, use one fresh build in this worktree
with a new output directory. From the repository root run

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Omitting the environment setting stops the paired execution after
two terms. Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both
787-input snapshots, logs, runtime and peak memory. The headline
verification, [axiom audit](lean/HasseCoverAudit.lean), 45 kernel
batches and full execution remain pending. Require zero `sorry`,
`admit` and `native_decide` and only `propext`, `Classical.choice`
and `Quot.sound` as axioms. A successful grouped run would still
leave exhaustive individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`071c662227` has SHA-256
`fad6b23e4ddff2f4751732519b3f29bac3e694f86100d7bcee8123e489055c5b`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 75 selecting stack operations by rank

**PARTIAL, UNVERIFIED.** The fetch and hard reset to
`148019e639b16772afe7dcd9b97674ef68581ad7` left the worktree clean.
The Lean and test sources through `020bb4b1bd83` have source review,
static checks and Python evidence only. Xanthe ran no Lean, builds,
installs or PDF commands.

### Counting and locating addressed paths

A step's action word records digits and failed reads. Two different
stack transfers can give the same word. The [new projection](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseViewTags.lean)
associates every word with the control label at the same position.
The proposed proof uses the chronological sequences of labels and
words separately. Their alignment lets the decoder follow the
instruction tree and recover every stack address, even if the same
address occurs twice in a single step.

A classifier assigns a natural number, called a tag, to a label and
its ordered list of addresses and digits. Replace each band's word
by its tag and keep its affine lengths. The following are proposed
results for every input and every search depth.

* [`tag_tiles` and `tag_count`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTags.lean)
  identify the expanded tags, counts and runs of equal tags with
  those obtained from the original compiled log. Chronological
  queries agree with the single-step observer.
* [`Tile.eventAt`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileSelect.lean)
  bisects the row range by the total area of bands with the chosen
  tag. The [row search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowSelect.lean)
  subtracts matching lengths from the requested zero-based rank.
  It counts **all** preceding instructions for the absolute position.
  The proof also permits empty rows and missing classes.
* [`pick_once`, `pick_miss` and `pick_compiled`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedSelect.lean)
  give each matching position exactly one rank. A rank misses exactly
  when it reaches or exceeds the total. Each hit links to the full
  compiled transition, even if the index uses a different depth.
* [`survey_tags`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTagSurvey.lean)
  combines the tally and a list of searches in a single pass. The
  increase in the tally for one tag lets every pending search for
  that tag skip a whole tile. A hit needs a row search. The survey
  keeps one state per request and can discard earlier tiles.
  [`survey_absent`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseColumnTags.lean)
  equates zero hits with absence of the tag at every compiled edge.

The class may depend on the label and the operations executed there.
Properties of untouched stack suffixes generally require the [full
configuration index](#tranche-74-direct-access-to-both-configurations).
The survey groups steps. It gives no execution receipt for issuing
each instruction separately.

### Predictions for the transfer check

The two arithmetic units use different stacks. A forward column
reads the operand and old accumulator, saves the operand and writes
a result bit. A rewind reads the saved pair and restores both bits
to the operand and accumulator stacks. Tag 5 flags a wrong digit
pattern on these four-address paths, including a changed operand
or an incorrect copy on rewind. A failed read ending a scan has
a shorter path and contributes to tag 0.

[Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_address_tags.py)
used the [recorded wiring and pass boundaries](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_index.py)
to predict counts and absolute positions. Let $W=2{,}329{,}680{,}994{,}297{,}496$.
Each of 49 sample divisions contributes two scans in each direction
per row. Each of the 4,949 products contributes one in each direction
and the final division contributes two. Each pass has $W$ rows.

| Tags | Class | Predicted positions per tag |
| --- | --- | ---: |
| 0 | Other instructions | 1,192,346,167,048,802,416,317 |
| 1, 2 | Sample forward, rewind | $98W^2$ |
| 3, 4 | Lagrange forward, rewind | $4951W^2$ |
| 5 | Invalid transfer on a recognized path | 0 |

These are model predictions. In particular the zero for tag 5 still
requires execution of the Lean check. Separating successive scans
by the failed reads gives $1+2\cdot10098W$ runs of equal tags, or
47,050,237,360,832,229,217. This differs from the [action word run
count](#tranche-72-replaying-words-on-independent-stacks).

For each nonzero direction count $n$, the [driver](lean/HasseCoverChecks.lean)
requests ranks $n-1$, $\lfloor n/2\rfloor+\lfloor W/3\rfloor$, $0$,
$n$ and $0$ in that order. A final request asks for rank zero of tag 5.
The receipt encodes a hit at position $i$ as $i+1$ and a miss as zero.
In four isolated wide arithmetic passes, Python matched all 44 answers
and the tag counts and runs against the row arithmetic. On 488 small
examples it compared all 264,664 tags with literal execution and
checked 26,488 occurrence queries. Isolated tests add no positions to
the paired coverage below.

### Individual positions in the penultimate row

The [six-tape replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_penultimate_rows.py)
uses the operands at the indexed dispatch. After consuming the high
$W-2$ bits of a negative factor $x$, the unsigned prefix differs from
$\lfloor x/4\rfloor$ by $2^{W-2}$. Its product with $y$ therefore
needs a correction on just the top two bits modulo $2^W$. Before the
penultimate division row the dividend equals the divisor and the
prefix is smaller, so all quotient bits so far are zero.

The reader checks each proposed action against its own stacks. It
issues the dispatch, the significant low columns with four extra bits,
the four highest columns and the failed reads individually. It checks
the intervening constant spans in groups. All six tapes on return
must match the last row's calculated inputs. Separate uninterrupted
runs matched the starting tapes, the actions and the return in 464
small cases covering 28,666 steps.

The new intervals avoid the older windows, selected events, first
and last rows, scan probes and their approaches. The two-term run is
a prefix of the run through halt.

| Stop | Rows | Previously checked | New individual | Grouped in new rows | Distinct individual total |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 251 | 4,232,668 | 44,575 | 1,397,808,596,578,453,876 | 4,277,243 |
| First halt | 4,999 | 55,746,639 | 2,232,497 | 23,525,118,680,413,897,208 | 57,979,136 |

The Lean driver would seek to the penultimate row on the live stacks
and carry the result directly into the last row. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires the first, penultimate and last rows in order for each pass.
It also requires four `ColumnSurvey` lines. Full mode adds the
21-request `PairedSurvey` line from a fresh streaming pass from the
header after the guided execution. Its resource cost is unmeasured.

### Checks and coordinator handoff for tranche 75

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/),
the local checks were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
git diff --check 148019e639b1
```

All **112 Python tests passed** in 338.193 seconds. The build phases
in these tests use mocks. After the last Lean edits, the 22 phase
and input tests and the static and polynomial checks passed again.
The source scan found no forbidden proof placeholders, native
decisions or added axiom declarations outside comments and strings.
The plan covers 705 report modules and both drivers with 3,738
distinct axiom requests including 1,262 public sample proofs. The
polynomial check covered 94 size bindings and fields, 229 definitions
and 50 differences with 11,316 nonzero coefficients. The headline
closure contains 264 modules, the executable driver 587 and
`HasseColumnTags` 446. The final 66 one-edge modules follow the
first 639.

For one fresh coordinator build on bakkie, use the repository root
and a new output directory. Omitting the environment setting checks
only the two-term paired prefix.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Retain both 778-input snapshots and the full logs. Keep
`-M49152 -j2 --trust=0 -DwarningAsError=true`. The headline checks,
[axiom audit](lean/HasseCoverAudit.lean), 45 kernel batches, execution,
runtime and peak memory remain pending. Require zero `sorry`, `admit`
and `native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` as axioms. A grouped halt would still leave exhaustive
individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`06569b3aba` has SHA-256
`3aa1549b3a7fb03667e9fa6a336dbde07e3ae15b33c94bbabad7c81cb83c91ca`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 74 direct access to both configurations

**PARTIAL, UNVERIFIED.** Fetch and hard reset to `385af51d51b5`
left the worktree clean. The Lean and test sources through `f37b2b6a21e1`
have source review, static checks and Python evidence only. Xanthe
ran no Lean, build, install or PDF command.

### Recovering one step from a saved band

The [collector](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowView.lean)
saves the label, the affine stack file and the band at each band
entrance. One file describes every row in that family. For row $i$
and column $j$ the [packed operation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedPower.lean)
first evaluates the file at $i$. It drops $j$ bits by skipping whole
blocks, or pushes a block of $j$ equal bits, for each addressed tape.
A failed pop leaves an empty tape empty. The [path argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePathPower.lean)
uses [distinct addresses](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineIssue.lean)
to commute the edits across repeated copies. A singleton can visit
the same tape twice. Its only column is zero.

[BandView.shot](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBandView.lean)
decodes the path, reconstructs the source and issues one compiled
instruction. The proposed proofs link the resulting configurations
within each band, across bands and between successive rows. The
[tile check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileView.lean)
includes the single-instruction fallback and the return condition
on the entire affine file.

The [query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseViewIndex.lean)
skips tiles by their lengths and bisects the row range. A band of
length $a+di$ contributes $r(2a+(r-1)d)/2$ steps before row $r$.
`Tile.Solid.before_eq` justifies the formula for every nonempty
prefix used in the search. Subtracting the preceding band lengths
gives $j$. Once the files are saved, this lookup needs no replay
of earlier steps.

### Scope of the proposed Lean results

* [driveViews_spec](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseViewDrive.lean)
  permits either streaming one tile at a time or retaining the index.
  The program counter controls termination. The expanded list of
  edges occurs in the specification.
* [paired_views and view_fold](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedViews.lean)
  identify the tile list after erasing the saved files with
  `recordAll`, and the expanded sequence with `pairedLog`. Folding
  any observer over those edges gives its single-step result.
  The [guided observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedWatch.lean)
  now rewrites the fold seed before unfolding the next instruction.
* For every input and search depth, `view_compiled` specifies the
  transition, addressed digits and minimal stack prefixes at every
  position below `pairedTicks`. The first miss is exactly at that
  length, and all later queries miss. The result agrees with a fresh
  seek even at another depth. For the empty input the proposed
  cutoff is 54,806,021,878,359,603,266,699,481,585,837,885.
* [Checkpoint queries](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecorderView.lean)
  address the next tile relative to a live recorder. `Recorder.indexRest_spec`
  covers the remaining suffix through halt. Both recover the absolute
  positions in the same log, even when the grouping changes.

Storage for a retained index of the entire paired run is unmeasured.
The driver uses local queries and a short suffix. Neither a pointwise
specification nor a grouped run supplies a receipt for observing every
individual transition.

### Individual positions checked in Python

For each scan probe $p$, the [replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_replay.py)
starts from a calculated arithmetic row and advances in groups to
$p-4096$. It issues each of the next 3,840 instructions individually
and compares its word with the indexed column. At $p-257$ the
[direct query](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_band_states.py)
checks both configurations and joins the target to the source at
$p-256$. The previous 256 instructions leading up to $p$, the probe
itself and the 17 positions around the failed read remain required.
Both configurations at $p$ also agree with the direct query.

The [coverage check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_scans.py)
places every new interval $[p-4096,p-256)$ strictly inside an
intermediate row. It excludes overlaps with prior windows, selected
events, the first and last rows, and the other probes and approaches.
The two-term count is a prefix of the count through halt.

| Stop | Probes | Previously checked | Added individually | Distinct total |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 600 | 1,928,668 | 2,304,000 | 4,232,668 |
| Halt | 10,098 | 16,970,319 | 38,776,320 | 55,746,639 |

Separately, the arithmetic tests compared the label, word and six
compressed tapes on both sides of 627,794 instructions in 2,004
small multiplication and division cases with uninterrupted literal
execution. Each case also checked the first miss. At width
2,329,680,994,297,496, four passes gave 40 matching hits and four
correct misses. These isolated tests add no positions to the table.

### Pending execution and handoff for tranche 74

The [Lean driver](lean/HasseCoverChecks.lean) would continue from
each observed first row and check that it rejoins the speculative
seek with the same label, stacks and tally. It would compare both
indexed configurations at offsets 3,839 and 4,096 with the live
execution. Full mode also reads the 94 caller steps backwards from
the index and compares the files, actions and halt flag with forward
execution, including the first miss at 94.

The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires four `BandStates` lines and 600 or 10,098 `PairedLead`
lines in addition to the previous evidence. Only the full run can
supply `GuidedHalt`. The summary distinguishes the requested and
matched scope. From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/),
the local checks are

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
git diff --check 385af51d51b5
```

All **108 Python tests passed** in 315.257 seconds. Driver simulations
use mocked build results. The static checks and 19 targeted phase and
input tests also passed on the final sources. The scan found no proof
placeholders, native decision calls or new axiom declarations outside
comments and strings. The plan covers 698 report modules and both
drivers, with 3,713 distinct axiom requests including 1,250 public
sample proofs. The polynomial check covered 94 size bindings and
fields, 229 definitions and 50 differences with 11,316 nonzero
coefficients. The headline closure has 264 modules, the executable
driver 580 and `HasseRecorderView` 441. The last 66 modules concern
one-edge reductions and follow the first 632.

For one fresh build on bakkie the coordinator can use the repository
root and a new output directory under `work`. Without the environment
setting, `--full` checks only the two-term prefix of the paired run.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both 769-input
snapshots and all logs. The headline, [axiom audit](lean/HasseCoverAudit.lean),
44 kernel batches, executable checks, runtime and peak memory remain
pending. Require zero `sorry`, `admit` and `native_decide` and only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`24abdf7e8df4` has SHA-256
`8818462aa380c3f77b431f34ce9d42752840e74f143834a0d6539c1d094c3b35`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 73 checking whole rows on separate stacks

**PARTIAL, UNVERIFIED.** The fetched head was `07f1ee65b22b`.
The tracked changes and twelve untracked files matched that revision.
The requested hard reset left a clean worktree. The Lean and test
sources through `936898c05` have source review, static checks and
Python evidence only. Xanthe ran no Lean, build, install or PDF command.

### What the grouped reader checks

A proposed band specifies one word and an affine repetition count
$a+di$ on each row $i=0,\ldots,m$. The [reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedBand.lean)
checks the word against the current label and live file at row zero.
It applies the packed instruction at the supplied span. Both endpoint
lengths must be positive. A repeated instruction must return to its
own label and use distinct stack addresses. The uniform tape tests
give the path at every column of every row.

The [row fold](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedRow.lean)
runs these checks in order. The [tile reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedTile.lean)
distinguishes a single fallback instruction, a flat row and a family
of loop returns. For a family, the receiver runs one turn on its own
file with the indicated search depth. This proposes the change in
each stack length. The affine file must agree with the initial file at
zero. The checked row must restore the label and shift the entire file
by one row, including all scratch stacks. The receiver then evaluates
the file at $m+1$. It receives no proposed state or exit label.

[Erasing the tag](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedOffer.lean)
gives the original `advance` result. The receiver accepts that offer
with the same compressed file. In particular `advance_solid` rules
out the expansion branches of the area and maximal-run formulas on
producer output. [Packet acceptance](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedStream.lean)
also implies positive endpoints on externally supplied bands. A failed
packet leaves the reader in the rejected state.

### Order and completeness in the proposed source

* [packets_watch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuidedWatch.lean)
  supplies one ordered list of linked compiled edges for any accepted
  prefix. Replaying the words one at a time from the same initial file
  gives the fold over those edges for every callback that reads the
  two configurations. Forgetting the observations recovers `supply`.
* [send_packets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedPackets.lean)
  starts at any reached checkpoint. The producer’s PC controls the
  loop. Its remaining literal log length occurs only in a termination
  proof. The receiver accepts through halt with the same compressed
  stacks and tally. The executable loop passes one packet at a time.
* [guided_pair and guided_observation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedGuided.lean)
  start both executions at the header for any input and depth. They
  identify the count, time, word frequencies and maximal runs, and
  relate expanded replay to the original single-step observer.
* [recorded_packets and packets_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketRecord.lean)
  compare the unexpanded tile list with `recordAll`, including the
  boundaries and slopes. A word list has **some** accepted packet
  encoding through halt exactly when it is the full single-step list.
  A malformed encoding can fail despite expanding to the right words.

This gives a proposed way to check the full stream in groups. There
is no claim that the grouped reader invokes every individual callback.
Even on the empty input that traversal would require
54,806,021,878,359,603,266,699,481,585,837,885 separate instructions.

### First arithmetic rows

The [six-tape Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_guided.py)
matched 2,004 dense examples covering 627,794 instructions and rejected
14 altered streams. Mutations included an extra row, an altered slope,
swapped bands and an instruction after halt. At width
2,329,680,994,297,496 it checked three whole products and one unsigned
division in groups. This model derives slopes from the supplied first
row. Lean uses an independent first return with a depth bound.

On the [indexed empty-input run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_first_rows.py),
the reader starts each pass from its two operands and zero accumulator.
It checks the first factor dispatch, every failed test, the four highest
columns and all low columns through four beyond the significant part
of the operand, rounded up to a multiple of 1,024. The long interior of
each scan is checked as a single band. The individual counts exclude
those interiors. The first rows are disjoint from the earlier literal
windows, selected events, approaches, scan probes and last rows.

| Stop | First rows | Previously checked | Added individually | Distinct total | Grouped in first rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 251 | 1,311,017 | 617,651 | 1,928,668 | 1,397,808,596,577,880,800 |
| Halt | 4,999 | 6,187,406 | 10,782,913 | 16,970,319 | 23,525,118,680,405,346,792 |

The [Lean driver](lean/HasseCoverChecks.lean) would go back to the
preceding live checkpoint, seek to the first dispatch recovered from
the probe, and [issue that row](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConstantSpan.lean).
It also tries malformed packets and compares guided arithmetic with
the original grouping. The full setting starts a fresh paired producer
and reader at the header, with search depth 65,536. It compares both
halts with the existing checkpointed computation. The receipt checker
requires four `Guided` lines, 251 or 4,999 `PairedFirst` lines and,
only in full mode, one `GuidedHalt` line. Prior receipts remain required.

### Local checks and handoff for tranche 73

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/),
the local checks are

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_guided.py
python3 -B check_first_rows.py
python3 -B check_verify_phases.py
git diff --check 07f1ee65b22b
```

All **104 Python tests passed** in the consolidated run. The receipt
tests check missing, altered, repeated and reordered lines, including
distinguishing the prefix from the full run. The static plan covers
689 report modules and both drivers. It lists
3,678 distinct axiom requests, including 1,238 public sample proofs.
The source scan found no proof placeholders, native decision calls or
new axiom declarations outside comments and strings. The polynomial
check covered 94 bindings, 229 definitions and 50 differences with
11,316 nonzero coefficients. The headline closure has 264 modules,
the executable driver 570 and `HassePacketRecord` 437. The first 623
modules precede the last 66 involving one-edge reductions.

For one fresh build on bakkie, the coordinator can run the following
from the repository root with `work` set to a new output directory.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both 759-input snapshots
and all logs. The headline, [audit](lean/HasseCoverAudit.lean), 44
kernel batches, executable checks, runtime and peak memory remain
pending. Require zero `sorry`, `admit` and `native_decide` and only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`1b494f4cd` has SHA-256
`002e68a5c7553f65b05eadaaf1e22138e8c4ecb04acef7769bdb55218d885957`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 72 replaying words on independent stacks

**PARTIAL, UNVERIFIED.** The fetched PR head and clean worktree
after the hard reset were both `7efd7e5c1ec3`. The source through
`43955e7f0` has only Python tests, static checks and source review.
Xanthe ran no Lean commands, builds, installs or PDF renderer. The
last reported bakkie receipt at `b711e49c4796` predates this work.

### From an action word to a compiled step

At a fixed label [wordPath](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWordPath.lean)
uses base-five digits to choose the branches and recover the stack
addresses. A proposed path must reproduce the exact number and give
its own actions on the minimal stack prefixes. The [guard](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepGuard.lean)
adds two tests on the actual inputs. Each stack must begin with its
calculated prefix. On any stack with a failed pop, there must be no
suffix. A longer stack there could make the pop succeed.

The [packed check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedGuard.lean)
visits only keys of the proposed path. `accepts_path` states an
equivalence for arbitrary stack files, including repeated keys.
[Reissue](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWordReplay.lean)
returns a step only for the actual word. It takes its label and
replacement bits from Mathlib’s compiled step and reattaches each
unconsumed suffix. [Recorder.feed](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedSupply.lean)
resumes with the new file, cumulative tally and selected events.
`Recorder.through_halt` characterizes every supplied list that
reaches halt from any checkpoint. At the header, `paired_supply`
compares the whole list with the one-step observer.

[ReaderState.visit](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileReplay.lean)
takes the compressed rows directly. It iterates through the bands
and issues every copy individually. Neither a list of row indices
nor a list of repeated words is needed. In [replayTiles](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTileReplay.lean)
the producer starts with the encoded input, and the consumer starts
with another copy of that input. Only the compressed words pass
between them. The proposed `replay_tiles` conclusion gives both
halts, equal terminal stores, the encoded count, exact step count,
word frequencies and the number of maximal runs. It takes no
numerical clock, hit count or successful replay hypothesis.

The empty-input instance still requires the consumer to issue
54,806,021,878,359,603,266,699,481,585,837,885 individual instructions.
There is **no execution receipt** for that traversal. The [driver](lean/HasseCoverChecks.lean)
would test the full consumer on small products and divisions, test a
clipped band ending in a single failed read and reject a wrong word
and an instruction after halt. On the full-width input it would also
supply the 94 caller steps from the final checkpoint, compare the two
resulting stores and reject both a reversed list and a trailing step.

### An order-sensitive count across all cuts

The [reference observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWordRuns.lean)
counts a run at the first instruction and whenever the action word
differs from its predecessor. For a [tile](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileRuns.lean)
with all lengths positive at both endpoints, each band remains
nonempty. The sequence of changes inside the row is therefore
constant. The first row uses the incoming word. Subsequent rows
use the end of the row pattern. A tile failing the endpoint check
uses the literal definition. The [invariant](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionResume.lean)
includes the run count at every pause. [Recorder.finish_runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedWordRuns.lean)
compares the final tally with a callback on every original edge.

The [independent Python calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_word_runs.py)
takes an XOR of adjacent digits in each relevant operand and
accumulator, then counts positions where any digit changes. A
rewind omits the old accumulator. Negative products require a
separate comparison across the cut between low and high parts.
The last failed rewind and failed dispatch share word 5.
The three cumulative results are as follows.

| Stop | Steps | Maximal runs | First word | Last word |
| --- | ---: | ---: | ---: | ---: |
| Records | 1,063,773,052,897,491,358,313,679,454,236,471 | 4,000,062,289,176,847,217 | 6 | 9 |
| Two terms | 3,256,448,121,114,689,258,627,894,357,599,432 | 13,908,195,557,925,668,380 | 6 | 5 |
| Halt | 54,806,021,878,359,603,266,699,481,585,837,885 | 625,957,327,019,178,971,757 | 6 | 5 |

These totals distinguish some reorderings that leave the earlier
frequencies unchanged. They do not specify all the words in order.
The run counter matched dense execution in 934 Python cases covering
2,069,564 instructions.

### Additional individual steps

For each earlier probe at position $p$ the [Python replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_replay.py)
starts at a calculated row, seeks to $p-256$, and issues all 256
instructions up to but excluding $p$. It compares each with the
indexed column and with the word predicted for $p$ at $p-4096$,
then compares the label and all six tapes with a grouped seek.
The [coverage check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_scans.py)
excludes previous windows, final rows and selected events.

| Stop | Previous distinct | Probes | Added | Distinct total |
| --- | ---: | ---: | ---: | ---: |
| Two terms | 1,157,417 | 600 | 153,600 | 1,311,017 |
| Halt | 3,602,318 | 10,098 | 2,585,088 | 6,187,406 |

The Lean driver would obtain the proposal from the uncut tile and
feed the predicted word 256 times on the live file. It checks the
grouped label, stacks, elapsed steps and run tally against that
replay, then uses the replay state for the original probe. The
small [Python decoder tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_word_path.py)
also compared 9,075 two-stack executions. Of the four single-bit
extensions per case, 29,204 preserved the word and 7,096 violated
an empty read. All 36,300 altered words were rejected. The separate
representative tests made 58,536 comparisons across all 36 words.

### Local checks and handoff for tranche 72

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/),
the following are the local checks.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_word_path.py
python3 -B check_word_runs.py
python3 -B check_paired_scans.py
python3 -B check_verify_phases.py
git diff --check 7efd7e5c1ec3
```

All **99 Python tests passed**. One earlier sweep encountered two
new modules before their audit registration. The source membership
check and the complete suite passed after registration. Receipt tests
reject missing, duplicated, reordered or altered lines. The checker
requires one `StepGuard` line, two or three cumulative `PairedRuns`
lines and 600 or 10,098 `PairedApproach` lines, as well as the earlier
receipts. The polynomial check covered 94 bindings, 229 definitions
and 50 differences with 11,316 nonzero coefficients.

The static plan includes 680 report modules and both drivers.
It found 3,653 distinct axiom requests, including 1,231 public
sample proofs. The source scan found no proof placeholders, native
decision calls or new axiom declarations outside comments and
strings. The headline closure has 264 modules, the executable driver
561 and the combined dependencies of `HassePairedTileReplay`,
`HassePairedFront`, `HasseConstantSpan`, `HasseScanWindow`,
`HasseRecorderFile`, `HasseEventStop` and `HasseEventHalt` have 438.
The first 614 modules precede the last 66 involving one-edge reductions.

Use the [coordinator command](#local-checks-and-coordinator-verification)
with `HASSE_AFFINE_FULL=1` for one fresh build on bakkie in a new
directory. Retain `-M49152 -j2 --trust=0 -DwarningAsError=true`,
both 748-input snapshots and all logs. Check the headline, [audit](lean/HasseCoverAudit.lean),
43 kernel batches and the executable receipts. Require zero `sorry`,
`admit` and `native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` as axioms. Runtime and peak memory are unknown. The full
driver flag continues the grouped computation to the first halt.
It does not request exhaustive individual replay at the original width.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`f071d7b36` has SHA-256
`5d2daf8bdd97e7c085375a87efa28330504a988d88803f9117f3008d0fd7c442`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 71 compiled steps and final arithmetic rows

**PARTIAL, UNVERIFIED.** After fetching PR #187 and resetting to
`a335a0d3988c`, the worktree was clean. The code through `6542d190c`
has Python and static checks only. Xanthe ran no Lean commands, builds,
installs or PDF renderer. The earlier bakkie receipt at `b711e49c4796`
predates these changes.

### What one compiled step supplies

The [prefix calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepFront.lean)
reads the addressed actions backwards. A successful pop requires its
bit, an empty read adds none and a push cancels the next required bit
on its stack, if any. The [suffix argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepSuffix.lean)
starts with the path on the full stacks. This direction matters because
cutting a stack too short can create a spurious empty read. Any cut
below the required bits preserves the path and exit label, with the
discarded suffix unchanged on each stack.

* [frontStep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrontStep.lean)
  calls Mathlib's `Turing.TM2.step` on these prefixes. For a direct
  observation the packed traversal supplies the addresses and digits.
  [compiledWrite](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrontWrite.lean)
  takes the exit label and replacement bits from the compiled step.
  It removes the input prefixes from the live file and installs the
  new bits above the remaining runs. [expose](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineStep.lean)
  uses this result to resume the run.
* [compiledIssue](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrontIssue.lean)
  shares a compiled return label across a band. The packed handler
  checks the reads and applies the writes at their full multiplicities.
  `issue_columns` gives the proposed correspondence for each column of
  each represented row, including its own untouched suffixes.
* [inspect_compiled](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedFront.lean)
  relates an arbitrary query before the first halt to both configurations
  of the corresponding logged edge. At a fixed label the action word
  determines the addressed path. Every stack file giving that word must
  contain the calculated prefixes. `Passage.inspect` includes positions
  inside constant spans. These are pointwise statements in Lean source.
  Exhaustive individual execution remains open.

### Last rows on the empty input

The [driver](lean/HasseCoverChecks.lean) would continue on the live
stacks from the last interior probe of each pass. From the first
dispatch it advances by $W-1$ rows of length $2W+3$ for a product or
$4W+5$ for a division, where $W=2{,}329{,}680{,}994{,}297{,}496$.
The [passage](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepPassage.lean)
retains the words in order from the final successful factor test
through the failed one. A product has one forward scan and rewind.
A division has two such pairs, for comparison and subtraction.

For the operand and accumulator, count the bits before the first
run longer than $W/2$. Let $b$ be four plus the larger count.
The driver requires $b\le 65{,}536$. The Python maxima were 414 at
two terms and 8,418 at halt. Each [scan pair](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConstantSpan.lean)
issues $b$ low columns, checks a constant middle, issues nine steps
across the high end and the failed read, checks the rewind middle
independently, then issues $b+1$ steps through the failed rewind.
Each middle must span exactly $W-b-4$ transitions, return to its own
label and contain no selected event. Failure stops the check.

The [Python replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_last_rows.py)
starts each row with calculated stacks. For a product the signed
prefix gives $d=\lfloor x/2\rfloor y$. If $x<0$, the unsigned
prefix adds $2^{W-1}y$, toggling the top bit exactly when $y$ is odd.
Every division has $x=y>0$, so entering the last row the remainder
is $\lfloor x/2\rfloor$ and the earlier quotient digits are zero.
The replay checks each individual word against the index, the runs
and control on both middles, and all six output stacks.

| Stop | Products | Divisions | Prior distinct | Issued in last rows | Overlap | Added | Distinct total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two terms | 202 | 49 | 1,112,272 | 45,194 | 49 | 45,145 | 1,157,417 |
| Halt | 4,949 | 50 | 1,355,588 | 2,246,780 | 50 | 2,246,730 | 3,602,318 |

The overlaps are exactly the quotient-one writes (word 29). The
individual totals exclude 1,397,808,596,578,453,508 grouped steps
in the last rows at two terms and 23,525,118,680,413,887,924 at halt.
The full compressed Python run has 54,806,021,878,359,603,266,699,481,585,837,885
transitions. There is no Lean execution receipt for this revision.

### Checks and coordinator handoff

The [checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
expects one `StepFront 9075 paths 6211.` line. The two-stack
[Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_step_front.py)
enumerates all sequences of reads and Boolean pushes through length
four with inputs up to each stack's read count. The Lean driver would
compare full and trimmed compiled steps, the installed writes and
the effect of removing one more bit. Python also checked examples
for all 36 paired words and rejected 11 malformed step records.

The checker requires 251 or 4,999 ordered `PairedLast` lines.
Each gives the pass start, last row start, $b$, dispatch word, five
fields per scan pair and final failed dispatch. The five fields
alternate literal word lists and constant words. Dense replays
at widths 17 and 24 matched all 11,770 final-row steps in 252 cases.
Tests reject missing, duplicated, reordered and altered records.

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
the following checks passed.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_step_front.py
python3 -B check_last_rows.py
python3 -B check_verify_phases.py
git diff --check a335a0d3988c
```

All **94 Python tests passed**. The static plan covers 670 modules
and both drivers, with 3,627 distinct axiom requests including 1,223
public sample proofs. The source scan found no proof placeholders or
native decision calls outside comments and strings. The polynomial
check covered 94 bindings, 229 definitions and 50 differences with
11,316 nonzero coefficients.

The headline requires 264 modules and the executable driver 551.
The combined dependencies of `HassePairedFront`, `HasseConstantSpan`,
`HasseScanWindow`, `HasseRecorderFile`, `HasseEventStop` and
`HasseEventHalt` cover 428 modules including those six. The first
604 precede the final 66 involving the one-edge reductions.

The coordinator's [full command](#local-checks-and-coordinator-verification)
uses `HASSE_AFFINE_FULL=1` for one fresh build on bakkie with a new
output directory. Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`,
both 736-input snapshots and all logs. Check the headline, the
[axiom audit](lean/HasseCoverAudit.lean), 42 kernel batches and
all executable receipts. Require zero `sorry`, `admit` and
`native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` as axioms. Runtime and peak memory remain unknown,
especially for repeated compilation of instruction trees and the
last division. Even a successful grouped run would leave exhaustive
individual observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`daf8d359c` has SHA-256
`f0cb497b1caa26df179daf5f80bf532bc733a8fe1cb7a61f4afcaa1f72a16298`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 70 continuation indexing the paired run

**PARTIAL, UNVERIFIED.** Fetch and fast-forward found that the PR
and the clean worktree were both at `8da03da4675a`, ten commits past
`0a8488a3bf8f`. The [earlier tranche 70 result](#tranche-70-observing-every-occurrence-of-selected-words)
is preserved below. The new code through `a0c67e7af` has Python and
static checks only. Xanthe ran no Lean commands, builds, installs
or PDF renderer.

### Index and individual observations

The [Python index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_index.py)
starts at the paired header. It stores short instruction sequences,
repeated words and alternating pairs of test and body words. The width
builder supplies its checked path. Each [column pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_column_index.py)
supplies its own operands and first dispatch position. When the first
factor is negative, its unsigned prefix after $i$ bits equals its
signed prefix plus $2^i$. The index calculates a requested bit of the
accumulator by splitting at $i$, so it never constructs a full-width
integer. Rewinds read the saved result in reverse order.

On zero labels the indexed run ended at
54,806,021,878,359,603,266,699,481,585,837,885 steps. The index
agreed with every previously recorded individual position. For
$W=2{,}329{,}680{,}994{,}297{,}496$, the [new probes](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_scans.py)
are the zero-based positions

$$
\lfloor W^2/3\rfloor+\lfloor W/5\rfloor+jW^2,\qquad j=0,1,\ldots
$$

up to the relevant stop. For each product these cover one forward
scan and one rewind. For each division they cover comparison, its
rewind, subtraction and its rewind. Python checked this separately
for every call against its recorded start. The probes land on
different rows and cover only a small part of each scan.

| Stop | Wide products | Divisions | Probes | Additional individual positions | Total distinct |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two terms | 202 | 49 | 600 | 10,800 | 1,112,272 |
| Halt | 4,949 | 50 | 10,098 | 181,764 | 1,355,588 |

The [Python replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_replay.py)
reconstructs six tapes at the start of each probed row. Every
preceding factor digit is zero or every preceding digit is one.
In the latter case the accumulator after $i$ rows is $(2^i-1)y$
modulo $2^W$, with $y$ the other operand. All division probes are
still in the leading zeros. The replay checks the proposed band
4,096 steps ahead, issues the interior instruction and issues
another 17 from eight before to eight after the failed read.
All 18 words agree with the index in every case. The 50 failed
comparison reads in these windows push zero. The earlier check of
all 50 quotient-one writes remains separate. The new positions are
disjoint from the earlier literal ranges and selected events.

### Lean source awaiting verification

* [Tile.wordAt](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileIndex.lean)
  bisects the prefix lengths of the rows, then searches the runs of
  just one row. [Queries.visit_eq](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTileQueries.lean)
  compares a batch of requests with issuing all words individually.
  Each request gives the number of instructions to skip before its
  answer. A request can cross several groups.
* [answerAt](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedQueries.lean)
  runs to the first halt. Its proposed equality includes pending requests
  and ordered answers for arbitrary inputs. `answerAt_step` compares a
  lookup with a separately issued step. `empty_index` gives the exact
  first missing index. `answerAt_all` describes asking for every word.
  Such a request would still require the full output list.
* The [driver](lean/HasseCoverChecks.lean) carries the same live state
  through all stops. It [prioritizes the arithmetic registers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecorderFile.lean)
  in the linked file, then [checks the lookahead](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecorderIndex.lean)
  against the individual instruction. The height of its first source
  tape locates the [window](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScanWindow.lean).
  `scanWindow_spec` gives the log positions when the window fits.
  The driver checks the central word and recovers the first dispatch
  from the remaining factor length, quotient height, scan direction
  and instruction after the failed read.
* The [checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  requires 600 or 10,098 ordered `PairedScan` lines in addition to
  the earlier receipts. Each line gives the probe position, direction,
  word, failed-read position, first dispatch, row, scan number and
  17 words. The Lean run would use live stacks at the probe, whereas
  the Python replay calculates its row checkpoint. No Lean receipt
  has been obtained. Runtime and memory use remain unknown.

### Checks and pending work

From the report directory the checks used were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_paired_scans.py
python3 -B check_verify_phases.py
git diff --check 8da03da4675a
```

All **91 Python tests passed**. The dense comparisons cover 229,808
instructions for widths one through five and 1,381,188 instructions
on four small sample and reconstruction runs. Negative tests include
changed dispatch, row, direction and scan fields, swapped instructions
and missing, duplicate or reordered lines. The static plan covers 662
modules and both drivers with 3,609 distinct axiom requests, including
1,218 public sample proofs. The source scan found no proof placeholders
or native decision calls outside comments and strings. The polynomial
check covered 94 bindings, 229 definitions and 50 differences with
11,316 nonzero coefficients.

The plan puts 264 modules in the headline closure and 544 in the
executable driver's closure. The first 596 precede the last 66
involving the one-edge reductions. The combined closure of
`HasseScanWindow`, `HasseRecorderFile`, `HassePairedQueries`,
`HasseEventHalt` and `HasseEventStop` has 420 modules.

The coordinator's fresh bakkie build still needs the full continuation
with `HASSE_AFFINE_FULL=1` and the [existing command](#local-checks-and-coordinator-verification).
Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, both 726-input
snapshots and all logs. Check the headline, the audit, 42 kernel
batches and the executable receipts. Require zero `sorry`, `admit`
and `native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` as axioms. Even a successful grouped run would leave
exhaustive single-step observation open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`ecd9e9ced` has SHA-256
`a1031e48687c74b77a152fde7c2b319f1e185df91f4d2f458f559c1c54e6e694`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) at `7da6eae82cfe`
is unchanged at SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 70 observing every occurrence of selected words

**PARTIAL, UNVERIFIED.** The checkout was clean at `0a8488a3bf8f`.
Fetch and fast-forward found no newer commits. Xanthe ran no Lean
command, build, installation or PDF renderer. The results below
come from Python. The Lean additions through `6380bb50a` are source
only. The earlier bakkie receipt does not cover them.

### Ordered positions through halt

The [Python observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_events.py)
starts with the false delimiter and ends with one true bit on the
output stack. It selects all eleven action words whose frequencies
in the previous empty-input run were positive and below 100,000.
At halt it checks this choice against the new tally. The action
word encodes the ordered reads and writes, including failed reads.
The position counts instructions from zero at the header.

| Word | Records ready | Two terms | Halt |
| ---: | ---: | ---: | ---: |
| 9 | 1,843 | 1,848 | 1,944 |
| 29 | 49 | 49 | 50 |
| 128 | 0 | 2 | 49 |
| 129 | 49 | 49 | 49 |
| 164 | 1,397 | 1,502 | 22,335 |
| 188 | 1,287 | 1,372 | 21,635 |
| 189 | 46 | 73 | 19,372 |
| 698 | 147 | 147 | 147 |
| 699 | 0 | 95 | 1,176 |
| 899 | 0 | 1 | 1,176 |
| 4749 | 98 | 462 | 9,016 |
| **All selected** | **4,916** | **5,600** | **76,949** |

The [front end](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_front.py)
issues every instruction through the scale builder. In the unary
width builder each selected occurrence must have multiplicity one.
The [tape interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_tape.py)
splits repeated instructions on a match. For a loop with a separate
body instruction it alternates the test and body whenever either
can match. The model rejects a grouped arithmetic tally containing
any selected word.

For word 29, the previous model calculated the location of the
failed operand read that also writes one. Here each division has
equal positive operands. The model runs the proper dividend
prefixes in groups, checking that each leaves a remainder below
the divisor. It passes the last bit and current remainder to the
[instruction interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_affine.py)
for the last comparison, rewinds, subtraction and failed dispatch.
All 50 singleton writes agree with the earlier positions. The first
selected event of any kind was word 9 at step 5. The last was word 9
at step 54,806,021,878,359,603,266,699,481,585,837,867.

The same run logged complete ranges. There were 1,092,163 steps
from the header through scale construction and 5,494 from the mask
reader through the first zero digit. Setup and 50 outer tests
contributed $51\cdot19=969$ more. All 94 caller steps through halt
include the old 13-step suffix.

| Stop | Range steps | Selected inside ranges | Distinct positions logged |
| --- | ---: | ---: | ---: |
| Two terms | 1,097,714 | 1,842 | 1,101,472 |
| Halt | 1,098,720 | 1,845 | 1,173,824 |

This is the union of the explicit ranges and selected events.
The intervening work still uses grouped execution, including
column masks. The complete run represents
54,806,021,878,359,603,266,699,481,585,837,885 transitions.

### What the Lean observer would establish

* [Tile.quiet_spec](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionEvents.lean)
  tests all bands of a proposed group against a predicate on words.
  If a match is possible the [monitor](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEventScan.lean)
  discards the proposal and issues one instruction on the original
  stacks. A second [loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEventStop.lean)
  polls a control predicate at group boundaries. The predicate
  chooses where to pause. The event test still covers the interior.
* [Tracks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEventJournal.lean)
  relates the selected prefix and the remaining compiled edges to the
  full chronological log. [Recorder.observe](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEvents.lean)
  issues bounded literal windows on the same stacks.
  [Recorder.finish_spec](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEventHalt.lean)
  would give the ordered list of all matches in the single-step
  `walkPaired` log, final stacks, time and frequencies. The final
  traversal stops at the absent label. The proposed `empty_run`
  specializes the remaining length to 94. None of these arguments
  assumes a list of expected hits.
* The [driver](lean/HasseCoverChecks.lean) tests this mechanism on
  small arithmetic runs by selecting failed reads inside the rows,
  stopping inside a scan and comparing positions with the full
  column trace. On the original input it reads the front in pieces
  of at most 1,024 steps, traverses the width builder at depth 256,
  issues the 5,494 steps and polls for the records label for up to
  2,500,000 advances. It still checks all stacks there and the
  unreduced partial sums during reconstruction. Depth is 1,024
  through two terms and 65,536 thereafter. The [search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineSearch.lean)
  limits speculative counter trials for word 39 to 256 bands.
  Factor dispatches keep the full depth. Runtime remains unknown.
* At the final cut a request for 107 instructions must stop at 94.
  The uncapped continuation must agree on the entire suffix, the
  selected log, time and stacks. A further one-step request must
  yield no instruction.

The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires every line in order within its family. `PairedLiteral`
prints an absolute start and runs of words after individual issue.
`PairedEvents` prints the zero-based event index and up to 64
position/word pairs. Each line starts with an absolute position,
then gives positive deltas. The earlier action, quotient and
window checks remain in force.

| Expected Lean lines | Two terms | Through halt |
| --- | ---: | ---: |
| `PairedLiteral` | 1,073 | 1,074 |
| `PairedEvents` | 88 | 1,203 |
| `PairedSelect` | 49 | 50 |
| `PairedFocus` | 3 | 52 |
| `PairedActions` | 2 | 3 |
| `AffineHalt` | 0 | 1 |

### Local checks and coordinator verification

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) the following checks passed.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_paired_events.py
python3 -B check_verify_phases.py
git diff --check 0a8488a3bf8f
```

All **85 Python tests passed**. Four smaller runs matched all
977 selected events, the tallies and the final tapes against
1,381,188 individually issued instructions. Tests decode every
event line and reject moved, swapped, missing and duplicate data.
The static plan covers 656 modules and both drivers, with 3,593
distinct axiom requests including 1,210 public sample proofs.
The time-bound check covered 94 bindings, 229 definitions and 50
polynomial differences with 11,316 nonzero coefficients.

The plan needs 264 modules for the headline, 414 for the union of
`HasseEventStop` and `HasseEventHalt`, and 538 for the executable
driver. It places 590 modules before the final 66 involving the
one-edge reductions. For one fresh build on bakkie, from the
repository root with a new output directory, use

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, the logs and
both 716-input snapshots. Require zero `sorry`, `admit` and
`native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` as axioms. Compilation, the [audit](lean/HasseCoverAudit.lean),
41 kernel batches, headline and executable checks and resource
measurements remain pending. Even a successful grouped Lean run
would leave individual observation of every transition open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `f69a89ff7` has SHA-256
`d64eb14df652c850131513a90971a2f6722422a3576d499713967c5cde6683c2`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 69 literal windows and quotient bits

**PARTIAL, UNVERIFIED.** The checkout started at `b711e49c4796`.
All 98 differing paths already matched the fetched tree byte for
byte. Aligning the index and fast-forwarding to `2d921ef9825e`
left a clean checkout. Xanthe ran no Lean command, build, install
or PDF renderer. All execution results in this section are Python
results. The nine Lean modules and both changed drivers await bakkie.

### From a live label to the first halt

[Stride](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineLimit.lean)
charges a jump its expanded length. If it crosses the cut, the
mean row length suggests a smaller family. The interpreter checks
that family again against the live stacks. It can also shorten a
run of one label or fall back to one instruction. Each accepted
stride is positive and fits the remaining budget.
[OnLog](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineSuffix.lean)
tracks the suffix of the original list of configuration pairs as
well as every action count. [Travel](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineSeek.lean)
moves from time $t$ to $\min(t+b,T)$ for budget $b$ and halt time
$T$. In particular a cut can lie inside a repeated row.

A [Shot](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineStep.lean)
retains the label, the two compressed stack files, the next label
and the ordered reads and writes with their stack addresses.
`expose_step` compares one such instruction with `TM2.step`.
[Windows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineWindow.lean)
call the observer once per instruction, clipping at halt.
[inspect_at](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedFocus.lean)
identifies a selected pair of configurations with `watchOne`,
including absence at or past halt.

[directRest](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedDirect.lean)
runs from any aligned state until the first absent label. The
remaining log length appears only in the termination argument.
`direct_rest` specifies the final stacks, duration, every action
frequency and the observer result on the suffix. `direct_all`
starts at the input header and compares the result with `walkPaired`
for any observer of successive configurations. These statements
are written only. Even for the shortest input the full traversal
would issue 54,806,021,878,359,603,266,699,481,585,837,885 instructions.

### Which individual instructions the checks cover

The [driver](lean/HasseCoverChecks.lean) carries one
[checkpoint](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedCuts.lean)
from the encoded empty input. It polls at tile boundaries for word
29, an empty read followed by a write of one. It issues that
instruction separately and checks the cumulative number of hits
before and after it. The 49 samples each divide one by one. The
final division uses equal positive 8,414-bit operands.
[complete_index](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionRank.lean)
says that one checked position at every rank and the matching
total at halt account for every occurrence of a chosen word. A
skipped hit inside a tile would change the next rank or the final
count. This is conditional. No concrete Lean certificate of the
50 positions has been checked.

The sample searches use depth 256 and at most 2,500,000 tiles
per pause. At the records boundary the driver compares every
stack. It uses `lagSetupCost` and `outerStepTicks + 1` to select
later cuts. The same stacks continue through the intervening
instructions. Setup and the first two terms use depth 1,024,
then the depth is 65,536. At the outer test after $i$ terms the
driver checks the time, both counters, the table and both
unreduced registers against

$$
D_i=\prod_{j=0}^{i-1}(-1)^j j!(48-j)!,\qquad
N_i=D_i\left(1-(-1)^i\binom{48}{i}\right).
$$

Here $0\le i\le49$ and $\binom{48}{49}=0$. The default check ends
at $i=2$. With `HASSE_AFFINE_FULL=1` the driver continues through
the failed test at $i=49$, searches for hit 50, and seeks to
`pairedMinimum - 13`. A request for 19 instructions must stop at
halt after 13. A further request must return no words. From the
same checkpoint, `ending` runs without a length argument and must
match those 13 words, the final stacks and the time. The driver
requires halt at the minimum with only one bit on the output
stack, set to one, and every other stack empty.

| Expected lines in the Lean log | Two terms | Through halt |
| --- | ---: | ---: |
| `AffineFocus`, isolated arithmetic | 4 | 4 |
| `PairedSelect`, single word 29 | 49 | 50 |
| `PairedFocus`, ordered windows | 3 | 52 |
| `PairedActions`, cumulative counts | 2 | 3 |
| `AffineHalt` | 0 | 1 |

The [Python run](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_focus.py)
at width 2,329,680,994,297,496 recorded 19 instructions at setup
and at each of the 50 outer tests. It replayed the caller from
the returned stacks to obtain the last 13 words. That gives
$51\cdot19+13=982$ individual instructions in the 52 windows.
For word 29 Python **calculated** each position from the live
operands and the row lengths. The offset from division entry is
$7(w+1)+(w-1)(4w+5)+1+w$. The exit time is another $7(w+1)+2$
instructions later. The model checked both the exit time and a
count increment of one. The Lean driver would issue these 50
instructions individually as well.

| Event | Zero-based position | Python result |
| --- | ---: | --- |
| First quotient bit | 21709654140766116310118110658075 | calculated |
| Last sample quotient bit | 1063773052897491321038783545476515 | calculated |
| Records ready | 1063773052897491358313679454236471 | 19 copies of 199 |
| First outer test | 1063773052897491393258894368699023 | zero terms |
| Third outer test | 3256448121114689258627894357599432 | two terms |
| Failed outer test | 54784312224218839094799394096873042 | 5 then 18 copies of 39 |
| Final quotient bit | 54806021878359603003445529230220612 | calculated |
| Caller suffix | 54806021878359603266699481585837872 | `5 5 7 7 5 5 5 39 33 5 6 39 5` |
| Halt | 54806021878359603266699481585837885 | output one |

### Local comparisons and pending verification

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/)
the following checks passed.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_affine_focus.py
python3 -B check_paired_focus.py
python3 -B check_verify_phases.py
git diff --check 2d921ef9825e
```

All **81 Python tests passed**. Four smaller sample and
reconstruction runs matched all 26 windows and all 22 positions
of word 29 against 1,381,188 individually issued instructions.
The [arithmetic checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_affine_focus.py)
compared 618 windows and 8,627 instructions across 32 small cases
with uninterrupted traces, including the remaining budget and
every tape. Four original-width windows agreed with independent
indexing into uncut tiles and resumed to the same final tapes.
The [log checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
compares ordered lines within each family. Swapping the last two
actions preserves all frequencies and both bit balances but fails
the window check.

The static scan covered 650 modules and both drivers, with 3,577
distinct axiom requests including 1,202 public sample proofs.
The time-bound check covered 94 bindings, 229 definitions and 50
polynomial differences with 11,316 nonzero coefficients. The plan
has 264 modules for the headline, 409 for `HasseActionRank` and
532 for the executable driver. It schedules 584 modules before
the final 66 concerning one-edge reductions.

For **one fresh build on bakkie** from the repository root, use a
fresh output directory and include the continuation.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, the logs and
both 709-input snapshots. The [audit](lean/HasseCoverAudit.lean),
41 kernel batches, execution receipts and resource readings are
pending. Require zero `sorry`, `admit` and `native_decide` and only
`propext`, `Classical.choice` and `Quot.sound` as axioms. A successful
grouped execution would still leave individual observation of
every transition open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) in
`3c718e8a4` has SHA-256
`1012d1882c7c6d3c071ce9be6575d5a1e891ae410ab5384e5a915418d9c91963`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 68 paired action counts through halt

**PARTIAL, UNVERIFIED.** Fetch and fast-forward left the clean
checkout at `36e22b47237a`. The nine new Lean modules and the
changes to both drivers are source only. Xanthe ran no Lean command,
build, installation or PDF renderer. All observations below are
from Python.

### Empty input at the original width

The [model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_full.py) started with the false
delimiter on the source stack. It ran through the grid, the unary
width builder, the mask, all 49 point solves and all 49 terms
of reconstruction. The final division and cleanup returned to
the saved caller. That caller checked its stacks on return and
reached halt with a single one on the output stack and all other
stacks empty. The following frequencies are cumulative. The
absolute times agree with the separate clock formulas.

| Stop | Transitions | Distinct words | Failed reads |
| --- | ---: | ---: | ---: |
| Records ready | 1063773052897491358313679454236471 | 27 | 456617483669498948 |
| Two terms | 3256448121114689258627894357599432 | 36 | 1397808605365697449 |
| Halt | 54806021878359603266699481585837885 | 36 | 23525118689203551925 |

Each word starts at 1. Appending a digit $d$ changes $z$ to
$5z+d$. A digit records a failed read (0), a read of zero or one
(1 or 2), or a write of zero or one (3 or 4). A word can contain
several digits. For example the last failed operand test of a
successful quotient-bit comparison also pushes one. This gives
word 29, which occurred 50 times. The histogram drops the order
between words and does not store labels or stack addresses.

| Bit | Successful reads | Writes | Change on all stacks |
| --- | ---: | ---: | ---: |
| Zero | 89297234894497256947470300390115171 | 89297234894497256947470300390115170 | −1 |
| One | 20314808862221023431441694618480923 | 20314808862221023431441694618480924 | +1 |

The model compared the net changes with the populations on the
live tapes at the record boundary, after every term and at halt.
For $1\le i\le49$ it also checked the unreduced denominator and
numerator after term $i$ against

$$
D_i=\prod_{j=0}^{i-1}(-1)^j j!\,(48-j)!,
\qquad N_i=D_i\left(1-(-1)^i\binom{48}{i}\right).
$$

Indeed the first $i$ weights sum to $\sum_{k=1}^i(-1)^{k-1}\binom{49}{k}$.
Pascal's identity cancels adjacent summands. At $i=49$ both
registers held the positive 8,414-bit integer $\prod_{j=0}^{48}(j!)^2$.
The checks read the registers after each term. They supply no
operand or loop bound to the execution.

### What Python groups

* The [front end](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_front.py) in `769ee91ea`
  issued 1,092,163 instructions through the scale builder. For the
  unary width builder the [index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_route.py)
  checks the branches and stack heights over families of iterations.
  The model counted the word of each family with its multiplicity.
  It reached the mask at step 10,774,805,354,764,982 with width
  $W=8\cdot66283^3=2{,}329{,}680{,}994{,}297{,}496$.
* The [column calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_columns.py) in
  `62e5d5fd8` computes a row of the product by doubling the old
  accumulator and adding the operand when the factor bit is set.
  For division it compares the shifted remainder with the divisor
  and subtracts conditionally. Intersecting the operand, old and
  new digit masks counts the words of both the forward and return
  scans. Division includes the separate comparison scans.
* After $i$ leading ones of a negative factor the accumulator is
  $(2^i-1)y$ modulo $2^W$ for operand $y$. Once the two parts
  separate, the low part is $-y$ and a negative low part borrows
  one from the shifted high part. In the interior only the lengths
  of the sign runs vary. Each mask population there is affine in
  $i$, so the model sums it from the two endpoints. It treats the
  overlapping portions and the remaining factor bits separately.
* The [tapes](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_tape.py) and [sample reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_samples.py)
  in `d120c9b7e` use runs of equal bits. The [continuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_full.py)
  in `e58fa23bc` uses those same tapes for all 2,352 off-diagonal
  visits and 49 diagonal visits. It receives no prepared records,
  convolution, answer or duration. The model parses Lean flow and
  instruction bodies and separately models register maps, wrappers
  and arithmetic. It is specific to this input path.

### What the Lean code would establish

1. In `44d856c9f`, [visit_spec](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionTally.lean)
   sums the lengths of the runs carrying a given word. For each
   possible word the result would equal its count in the expanded
   tile. [Accounted](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionResume.lean) ties the
   consumed prefix and the exact remaining path to the current
   label and stacks, even when the budget expires. For any input,
   two stop predicates and a final search depth,
   [continue_exact](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionRun.lean) would give the
   halted state, every final stack, the time and each frequency
   in the literal list captured by `walkPaired`.
2. The [driver](lean/HasseCoverChecks.lean) in `7ab320f81` keeps
   the original stack and clock checks and prints each cumulative
   distribution. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
   compares every entry against the Python run. It requires exactly
   two `PairedActions` lines by default. With `HASSE_AFFINE_FULL=1`
   it requires the third distribution and the `AffineHalt` line.
3. In `89f96a784` the [scan and rewind](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseColumnActions.lean),
   [multiplication](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMultiplyActions.lean) and
   [unsigned division](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivideActions.lean) arguments
   would link chronological word lists to compiled steps from the
   first dispatch through the final failed dispatch. In `3b0e14aab`
   [maskCount_eq](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseColumnMasks.lean) would count a
   forward word by three intersecting masks. The driver compares
   complete lists at 80 and 127 bits and tests masks at eight widths.
   These arguments do not cover Python's grouping of long sign
   extensions or certify the Python wrappers.
4. In `aa817bb61` and `c117c7e1c`, [net_step](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActionBalance.lean)
   decodes each bit's population change in one instruction.
   [word_balance](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedBalance.lean) would sum those
   changes over the paired execution on any input. The driver checks
   the two signed totals at halt.

The live Lean controller still uses the [affine search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineSearch.lean).
The first two stops allow 2,500,000 and 12,000,000 tiles at depths
256 and 1,024. The optional continuation uses depth 65,536 with no
tile cap. Neither checkpoint nor halt has been observed in Lean.
Runtime and memory use remain unknown. Direct observation of all
individual transitions remains open even if the grouped checks pass.

### Reproduction and coordinator handoff

The local checks from the report directory were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_paired_front.py
python3 -B check_paired_columns.py
python3 -B check_paired_samples.py
python3 -B check_paired_full.py
python3 -B check_verify_phases.py
git diff --check 36e22b47237a
```

All 77 Python tests passed. The width comparison covered 16 small
cases. Column counts matched 474 direct examples, three more signed
products and four original-width affine scans. The 31 small mask
tests covered 307,383 individual instructions. Four sample and
reconstruction runs at widths 4, 16, 24 and 49 matched every final
stack and all frequencies over 1,381,188 individual instructions.
The receipt tests reject missing, duplicated or reordered rows and
a change moving one instruction between buckets while preserving
the total.

The static scan covered 641 modules and both drivers. It found
3,550 distinct axiom requests including 1,188 public sample proofs.
The time-bound pass checked 94 bindings, 229 definitions and 50
polynomial differences with 11,316 nonzero coefficients.

For **one fresh build on bakkie** from the repository root use
a new output directory. The following command includes the full
continuation. Omit the environment assignment for the two stops alone.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Keep `-M49152 -j2 --trust=0 -DwarningAsError=true`, the logs and
both 698-input snapshots. The six headline checks require 264
modules, the paired balance proof 402 and the executable driver
523. The planner puts 575 modules before the last 66 involving
one-edge reductions. The [axiom audit](lean/HasseCoverAudit.lean),
41 kernel batches, resource readings and executable checks are
pending. Require zero `sorry`, `admit` and `native_decide` and only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) in
`008e83f49` has SHA-256
`54a0e6cda63439bf79bf51dc569a0fc4c8b24ddbfd70d6aaf88c4db8d57c455b`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
Its coordinator rebuild is pending.

## Tranche 67 running the paired code in groups

**PARTIAL, UNVERIFIED.** Fetching the PR branch and checking for
a fast-forward left the clean checkout at `c12ff74bc332`. This
tranche adds 14 Lean modules. Xanthe ran no Lean command, build,
installation or PDF renderer. All statements about the new Lean
definitions and proofs below describe source awaiting bakkie.

### What the interpreter executes

The previous [literal checker](#tranche-66-checking-supplied-instructions)
accepts one word per instruction. Its compact alternative checks
three phase lengths and uses convolution. The new pass obtains
its words from `pairedCode`, starting with `encodeInput I` on the
source stack at the header. Only that code decides what happens
inside an interpolation. No visit record, sample, width, coefficient,
duration or prescribed answer enters the execution.

1. In `b0583528e`, a [run of equal bits](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineTape.lean)
   has length $a+bi$ in row $i$. The endpoint inequalities suffice
   for all rows of an affine family. A read must split the run the
   same way throughout, either exhausting it or leaving a positive
   remainder. An empty read is a separate branch.
2. In `9cf07a554`, [issue](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineIssue.lean) follows
   the actual instruction tree and returns all the digits, including
   failed pops. To execute several copies together, the [stack
   argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineFrame.lean) requires distinct
   destinations for all stack operations on that branch. This lets
   the interpreter group operations on disjoint stacks. A single
   instruction can still touch one stack more than once.
3. In `e9a9fd738`, a [band](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineLog.lean) repeats a
   label only on a checked return to it. The band carries its word
   and multiplicity. The [row check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineRows.lean)
   verifies a loop of bands, allowing different multiplicities in
   different iterations. It checks the entire starting file and
   requires the entire resulting file to coincide with the predicted
   input shifted forward by one row. This includes every private
   stack. Expanding a tile visits the rows in order, then the bands
   of each row, then the individual instructions.
4. The [label comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineControl.lean) in
   `02f3b8a0b` covers the width builder, the sample loop including
   the empty-core solver, and reconstruction. It can decline to
   recognize a label. The [search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineSearch.lean)
   in `32180ae8f` uses differences of consecutive states only to
   suggest lengths. It may retry a smaller range. Every accepted
   group must pass the checks above.
5. The [bounded pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffinePass.lean) streams tiles
   to an observer. The [prefix theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffinePaired.lean)
   in `ab07c647c` would identify the exact remaining suffix of
   `pairedLog` starting at the returned configuration, even on
   budget exhaustion. The [counter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineLength.lean)
   sums multiplicities by arithmetic progression. The stored
   transcript can instead be expanded into single-instruction
   words and submitted to the tranche 66 literal checker.
6. In `c901fe98e` a [fallback](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineProgress.lean)
   always issues one instruction on failure. Each advance at a
   live label removes at least one edge. Thus [complete_pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineComplete.lean)
   gives the worst-case sufficient budget of one tile per original
   instruction. The specialization `empty_pass` uses the previous
   minimum-time argument. Neither proof evaluates that many steps.
7. In `95a4d86f7` the [unbounded pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineDrive.lean)
   uses the remaining log length only in its termination proof.
   The program counter supplies the only runtime stop test.
   For **every** input and search depth, [run_time and run_actions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineRun.lean)
   would identify the final stacks, total number of transitions and
   ordered expansion with the literal observer's output. The latter
   equality compares whole lists, so a permutation preserving all
   the frequencies would be insufficient.

### Local arithmetic observations

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_affine.py) in `628ab9d52`
starts at `Mul.next` and `Div.dispatch` and includes the final
unsuccessful dispatch. Loading the unit, sign handling and cleanup
are outside these tests. At widths 2, 3, 8, 33, 34, 49, 80 and 127,
48 examples gave identical chronological lists, frequencies and
final stacks with and without compression. They total 498,648
instructions. The multiplication lists also agreed with the
previous caller model.

At $W=8\cdot66283^3=2{,}329{,}680{,}994{,}297{,}496$ the model
ran the following scans in compressed form. A row starts at the
factor test. The last row has only the failed test. The group
counts below describe the Python representation. The numbers of
expanded instructions were computed from the returned runs and
cross-checked against $W(2W+3)+1$ or $W(4W+5)+1$.

| Operation | Groups of rows | Bands stored | Expanded instructions |
| --- | ---: | ---: | ---: |
| $(-1)\cdot1$ | 69 | 675 | 10854827070381946169184086632521 |
| $(-3)\cdot(-5)$ | 75 | 1,440 | 10854827070381946169184086632521 |
| $49\cdot(-48)$ | 9 | 120 | 10854827070381946169184086632521 |
| Unsigned $1/1$ | 5 | 53 | 21709654140763890008687178967545 |

### Pending tests on the original controller

The [Lean driver](lean/HasseCoverChecks.lean) also compares the
complete arithmetic action lists at 80 and 127 bits. For the
four wide scans the [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires all word frequencies and the totals above. The last two
`Affine` lines from Python are **predictions from earlier clock
formulas**. No paired checkpoint below was reached locally.

| Empty input, starting at the header | Expected absolute step | What the driver must see |
| --- | ---: | --- |
| 49 records, before the first width copy | 1063773052897491358313679454236471 | Reconstruction entry, all stacks of `packedRecords` |
| After two terms | 3256448121114689258627894357599432 | Outer test, counters 47 and 2, restored table, unreduced pair |
| Optional first halt | 54806021878359603266699481585837885 | No label, output bit one, all other stacks empty |

The two fractions at zero have values 49 and $-1176$. With
$D=-48!\,47!$ the expected pair is $(-1127D,D)$. The driver tests
the supplied expectations only after reaching each label. It
resumes the same state each time. The first two searches allow
2,500,000 and 12,000,000 tiles with row depths 256 and 1,024.
These are experimental limits. A miss fails the check.

Setting `HASSE_AFFINE_FULL=1` for the coordinator's single build
continues that state to halt with search depth 65,536 and **no
tile cap**. Runtime and memory use remain unknown. Large signed
intermediate products can still require many different instructions.
The checker requires exactly one matching `AffineHalt` line when
enabled and rejects such a line otherwise. Neither a passing prefix
nor a proof in source is evidence of that halt. Even a successful
compressed run would leave direct one-step-at-a-time observation
as a separate open task.

### Coordinator handoff

From the report directory these local checks passed.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_affine.py
python3 -B check_verify_phases.py
git diff --check c12ff74bc332
```

All 72 Python tests passed. The static scan covered 632 modules
and both drivers, with 3,521 distinct axiom requests including
1,183 public sample proofs. The bound checks covered 94 size
bindings, 229 definitions and 50 polynomial differences with
11,316 nonzero coefficients. These checks do not elaborate Lean.

For one fresh build on bakkie, from the repository root, the
following command includes the optional continuation. Omit the
environment assignment for the bounded checkpoints alone.

```bash
HASSE_AFFINE_FULL=1 bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Use the driver's `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Keep both 684-input snapshots and the logs. The six headline
checks require 264 modules, the unbounded paired pass 397 and
the executable driver 514. The planner puts 566 modules before
the last 66 involving one-edge reductions. Check the group 63
resource line, [axiom reports](lean/HasseCoverAudit.lean), 40
kernel batches and executable results. A full receipt requires
zero `sorry`, `admit` and `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `1c1b002ce551903c5be1bf8382d9b6705d77657dd5a875fc10645acd3beb8d33`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 66 checking supplied instructions

**PARTIAL, UNVERIFIED.** The clean worktree started at `048e0bc24f37`.
Fetch and fast-forward against the PR branch left that head unchanged.
This tranche adds 13 Lean modules. Xanthe ran no Lean command, build,
install or PDF renderer. The coordinator's bakkie receipt at
`b711e49c4796` predates this work.

### What the checker reads

The [previous decoder](#tranche-65-recovering-the-complete-step-log)
accepts saved edges as given. The new [checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessCheck.lean)
reads the input, a proposed output and a list of items. It starts
with the encoded input at the header. It accepts the end of the list
only at halt with the proposed bits on the output port and every
other stack empty.

* A literal item supplies a natural number. Start at 1 and append
  one base-five digit per stack operation in program order. The
  digits 0, 1, 2, 3, 4 represent an empty pop, reading false, reading
  true, writing false and writing true. The initial 1 distinguishes
  leading empty tests from an absence of operations. Given the code
  tree, [stamp_exact](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepActions.lean)
  in `6e8bfb737` recovers the stack names and the next control
  label as well. The checker issues one original instruction.
* A visit supplies the tuple index, natural subtotal and three
  lengths for grid construction, record production and reconstruction.
  The checker tests the control label, validity of the tuple, the
  full entry store and the unwrapped subtotal. It recomputes the
  three durations, obtains the coefficient by convolution and
  resumes at the compiled continuation. The witness provides no
  snapshot or return value. The arithmetic can still be expensive
  on nonempty cores.

In `e9f1e9eb4`, [validate_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessExact.lean)
states that acceptance is equivalent to describing the actual
`pairedLog` of complete configuration pairs. The definition of
`Describes` uses the supplied phase lengths. It requires a
[linked sequence](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessLog.lean)
of single compiled TM2 steps for each visit, with the indicated
observations on both sides of each edge. Appending the remaining
run to halt identifies that sequence by determinism. Counting
each phase [recovers the lengths separately](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessPhases.lean),
so transferring one step between phases cannot pass. The total
cost and output follow from acceptance.

The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessBuild.lean)
in `73af53799` uses the old schedule finder. Validation does not
run that search. The proposed [size](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessCompact.lean)
is $s+q$ items for $s$ caller steps and $q$ visits. On the empty
poset the supplied example gives 63 instructions, the following
visit with index and subtotal zero, then 94 instructions.

| Phase | Transitions |
| --- | ---: |
| Grid | 758,147 |
| Production | 1,063,773,052,897,491,358,313,679,453,478,261 |
| Reconstruction | 53,742,248,825,462,111,908,385,802,131,601,320 |

### Full resolution and the limits of the checks

In `97e69e76c`, [literal_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessLiteral.lean)
specifies the unique acceptable list with one action word per
transition and no visits. The single-pass observer `capture` would
write that same list in reverse. A [packed window](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedActions.lean)
checks successive words against the original code without unpacking
the tapes. The [window theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessWindow.lean)
identifies these words with a prefix of the literal list after
dropping the given number of steps. In `fdf8ca331`,
[complete_chunks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessChunks.lean)
requires that adjoining all submitted pieces give the full
chronological list. It allows empty pieces and checks the final
address. Each piece starts from an independent cursor. Some
cursors still need a long scan. Checking every piece this way
would still issue every instruction.

In `51411977e`, the proposed [action words](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyActions.lean)
for the first reconstruction copy on an antichain have a
[four-run description](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyWitness.lean).
For $W=8(66283(n+1))^3$, these are $W$ copies of 199, one 5,
$W$ copies of 39 and one 5. At zero labels those four runs cover
4,659,361,988,594,994 instructions. The proof compares the
expansion to an interval of the full log, including the failed pop
at the end of each loop. It does not reduce this list in the kernel.

### Python observations and pending executable checks

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_step_witness.py)
records the parsed caller and implements the stack operations of
table access, addition and multiplication in their source order.
It checks the complete incoming and returned stores and the final
count. Convolution supplies the sole coefficient on each input.

| Labels | Before call | After call | Stack operations | Empty pops | Window steps |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 63 | 94 | 201 | 87 | 196 |
| 1 | 139 | 235 | 594 | 153 | 197 |
| 2 | 301 | 670 | 1,934 | 253 | 198 |
| 3 | 654 | 1,885 | 6,128 | 405 | 199 |
| 4 | 1,363 | 4,846 | 17,149 | 627 | 200 |
| 5 | 2,653 | 11,239 | 41,992 | 937 | 201 |

The 24,142 caller instructions contain 67,998 stack operations,
including 2,462 empty pops. The five windows per input start at
grid entry, nine steps before the mask reader, eight steps before
each failed width-copy pop and at the final drain. Of 1,191 window
steps, 48 are also in the caller lists. The fourth window includes
32 writes of zero to the Lagrange numerator. In `06d3fce4f` the
model also checks the four runs by affine stack heights at each
original width and compares against all 16,768 literal instructions
for widths 1 through 128.

The [Lean driver](lean/HasseCoverChecks.lean) in `e2379bb32` and
`06d3fce4f` includes the Python input for the 158-item check.
It tests changed action words, a wrong tuple, a missing visit, shifted
phase boundaries, an accumulator alias, a wrong result and extra
or missing steps. It also splits the last 144 steps at zero labels,
including empty pieces. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires exact agreement with all six rows of each of `Witness`,
`ActionWindows` and `CopyActions`. The Lean execution of these
tests is pending. **No full literal list has been generated or
checked.** The shortest proposed pass still takes
54,806,021,878,359,603,266,699,481,585,837,885 steps.

### Coordinator handoff

These local checks passed from the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_step_witness.py
python3 -B check_verify_phases.py
git diff --check 048e0bc24f37
```

All 69 Python tests passed. The static scan covered 618 modules
and both drivers, with 3,467 distinct axiom requests including
1,171 public sample proofs. The size and polynomial checks covered
94 bindings, 229 definitions and 50 differences. These results
concern the source and models only.

On bakkie the coordinator can run one fresh build from the root.

```bash
bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

Use the driver's `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 669-input snapshots and the logs. The six headline
checks depend on 264 modules, witness validation on 382, the
generator on 384, the chunk theorem on 411, the copy window on
412 and the executable driver on 500. The planner puts 552
modules before the final 66 involving the one-edge reductions.
Check the group 63 resource line, [axiom reports](lean/HasseCoverAudit.lean),
39 kernel batches and executable results. A full receipt requires
zero `sorry`, `admit` and `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `24c3868b8011b7b2326da1116fdc5af826d53dcdabbb2014f984cd50c3f2fd49`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 65 recovering the complete step log

**PARTIAL, UNVERIFIED.** The clean worktree was at `6659ae81b5bc`.
Fetching the PR branch and checking for a fast-forward left that
head unchanged. This tranche adds 15 Lean modules. Xanthe ran no
Lean command, build, install or PDF renderer. The bakkie receipt at
`b711e49c4796` predates these changes.

### What can be recovered from the 160 entries

The [previous projection](#tranche-64-observing-caller-stacks-at-every-step)
stores 157 caller edges and three runs of events on the empty
poset. Each caller edge contains both complete configurations.
The header is the first such edge. The new decoder needs only
these edges, the lengths of the intervening runs and the original
compiled program. The statements below concern the output of
`pairedBlocks` on any input. A decoder that accepts the saved
edges as given cannot certify arbitrary supplied blocks.

* In `1a28ab690`, [restore_at](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRestore.lean)
  identifies the result at every index with the corresponding
  entry of `pairedLog`, including a miss at and after halt.
  [Seeking](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepRestore.lean) keeps the most recent
  saved destination and the number of steps since then. A saved
  hit or miss needs no private execution. A hidden hit requires
  executing the pending steps and the requested instruction.
* In `d105cfad0`, [stream_blocks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedStream.lean)
  gives the same result as the original header-to-halt walk for
  every observer of the two full configurations, in order. It
  also gives the final halted state with only the count on output.
  The [stream](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepStream.lean) reads each block once
  after finding the first edge. A saved edge resets the
  [list of writes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepOverlay.lean). A hidden edge
  issues one instruction, including any writes of empty words.
  With a list accumulator, `restore_log` would recover the complete
  chronological log. For zero labels `restore_zero` specifies
  54,806,021,878,359,603,266,699,481,585,837,885 edges and output 1.
  **That expansion has not been run.**
* In `50057a814`, [restore_cursor](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRoundTrip.lean)
  compares the lookup with the independent absolute index.
  `restore_frame` gives the configurations at the two consecutive
  indices. If two source configurations agreed, the deterministic
  suffixes to halt would coincide, including their lengths.
  Consequently `restore_once` assigns each log edge a unique rank.

### Direct access throughout the unary width builder

On antichains let $m=66283$, $x=m(n+1)$ and $W=8x^3$.
This is the computation that constructs $W$ before reading the
mask. The [first copy](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyCursor.lean) indexed in
tranche 64 occurs later, after all point records are built.

* In `3c91d3a7f` and `af0b298df`, a [route](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedRoute.lean)
  supplies a local source label and packed stack contents at each
  instruction. In a [product](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductRoute.lean) of
  $a$ by $b$, a row comprises one outer test, $b+1$ fork steps and
  $b+1$ restores. Division by $2b+3$ selects the row and instruction.
  The final outer test and $a+1$ steps restoring the counter give
  $a(2b+3)+a+2$ steps in all. The two destination rewrites in the
  [unary proofs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnaryRoute.lean) were made explicit in
  `43836887e`.
* In `c6ed4b024` the [fourteen operations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthRoute.lean)
  take $37x^3+7x^2+10x+5m+3n+32$ steps. The source address passes
  through [both placements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthMount.lean).
  [width_edge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthCursor.lean) compares the issued
  edge with both the full log and the decoder. The grid and scale
  prefix supplies the untouched words. No earlier width loop
  has to run. In `60442ecca` the [absolute query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedObservation.lean)
  can [resume](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthResume.lean) from the final empty
  test. Later parts of production and reconstruction can still
  require extremely long scans.

### Which instructions were exercised

The [Python index](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width_route.py) in `3f8fd70f5`
parses the original width program. It infers a change in stack
heights from one iteration and checks that change at the corners
of the ranges of surrounding indices. Pushes and pops change
heights by constants. The branch must agree at all corners, and
each loop count must be fixed over its enclosing range.
The checks cover 71 instruction families at zero labels and 73
on each other input. A separate literal interpreter agreed at all
137,444 positions of the 16 small cases $0\le m,n\le3$, including
instruction identity, branch and ten stack heights on both sides.

The following starts and ends are absolute, with the end excluded.
The probes issue individual width instructions at selected indices.
The last column counts consecutive instructions beginning at the
reader, with the grid and mask initialized to $n+49$ true bits
and the width from the indexed result.

| Labels | First width step | Width steps | First reader step | Probes | Steps from reader |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,092,163 | 10,774,805,353,672,819 | 10,774,805,354,764,982 | 65 | 5,494 |
| 1 | 1,132,504 | 86,198,319,806,874,954 | 86,198,319,808,007,458 | 68 | 5,706 |
| 2 | 1,174,331 | 290,919,190,951,693,363 | 290,919,190,952,867,694 | 68 | 5,922 |
| 3 | 1,217,773 | 689,586,066,379,883,560 | 689,586,066,381,101,333 | 68 | 6,142 |
| 4 | 1,263,019 | 1,346,847,593,683,201,059 | 1,346,847,593,684,464,078 | 68 | 6,366 |
| 5 | 1,310,318 | 2,327,352,420,453,401,374 | 2,327,352,420,454,711,692 | 68 | 6,594 |

The 405 probes include row boundaries and failed tests.
In `60442ecca` Python also transferred the points, removed the
largest and issued the first two instructions of the zero word.
Those six windows total 36,224 steps and end with $W-1$ marks on
`pw`, one on `base` and one false bit on `z`. Intervening wide
arithmetic is outside the literal checks.

The [Lean driver](lean/HasseCoverChecks.lean) is written to stream
from the first saved event through grid and scale preparation,
compare a short private log with a lookup, test the final edge
and miss, and issue the same probes against the indexed stacks.
It starts the reader from the absolute query. The [receipt checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires all six `WidthRoute` rows including the sum of source
height plus twice destination height for each of ten registers.
These executable comparisons remain pending.

### Checks and coordinator handoff

These local checks passed from the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_width_route.py
python3 -B check_verify_phases.py
git diff --check 6659ae81b5bc
```

All 66 Python tests passed. The static screen covered 605 modules
and both drivers, with 3,437 distinct axiom requests including
1,146 public sample proofs. The size and polynomial checks covered
94 bindings, 229 definitions and 50 differences. These are source
and model checks only.

On bakkie the coordinator can run one fresh build from the root.

```bash
bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

The driver uses `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 655-input snapshots and the logs. The six headline
checks depend on 264 modules, the stream on 381, the width cursor
on 393, the combined uniqueness result on 405 and the executable
driver on 487. The planner places 539 modules before the final 66
involving [one-edge reductions](#tranche-59-positive-bit-counts-and-literal-cutoffs).
Check the group 63 resource line, [axiom reports](lean/HasseCoverAudit.lean),
38 kernel batches and executable results. A full receipt requires
zero `sorry`, `admit` and `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `4ef2747af8f60997394de78446ddb23e10ef7edcce53e68830b66dd106dc1257`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 64 observing caller stacks at every step

**PARTIAL, UNVERIFIED.** After fetching the PR branch, the clean
worktree was already at `96192a808693`. The fast-forward check
required no change. This increment adds twelve small Lean modules
and extends the query, audit and executable checks. Xanthe ran no
Lean command, build, install or PDF renderer. The coordinator's
`b711e49c4796` receipt does not cover this increment.

### What the compressed log retains

The proposed [observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEvent.lean)
reads an actual pair of configurations. It classifies the source
label with the compiler's placement map. Outside interpolation it
keeps both complete configurations. Inside, it keeps the phase
and the contents of the caller stacks before and after the step.
These include the source matrix, private loop registers, subtotal,
spare, public value and output. It masks the size port, sample,
grid and Lagrange registers, working width and local output.

* In `1aef26779`, [decoding](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepProjection.lean)
  repeats each event according to its duration. The certificate
  requires a linked list of compiled TM2 edges between the two
  endpoints. A [placed flow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSiteProjection.lean)
  contributes one block when all of those edges give the same
  observation. The jump to the continuation counts. The standalone
  interpreter's extra halt lies outside the interval.
* In `c1a671a36`, the [frame rule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSiteFrame.lean)
  preserves an excluded stack at every internal address. This
  includes calls of the renamed solver. The [three blocks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCallProjection.lean)
  cover the grid, production of all sample records and Lagrange
  reconstruction in order. Their [lengths](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProjectionTimes.lean)
  come from the individual runs. Production includes cleanup,
  scale and width construction, the sweep and the point calls.
* In `4ff006232`, [replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProjectionReplay.lean)
  issues the caller instructions, inserts the three blocks at
  each accepted tuple and resumes at the compiler's return label
  using the coefficient from convolution. [paired_blocks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedProjection.lean)
  takes the input alone and states that decoding gives exactly
  `(pairedLog I).map observeEdge`. The length before expansion is
  $s+3q$ for $s$ caller steps and $q$ visits. Lookup should agree
  with the single-pass observer at every index and return no event
  precisely at and after the duration. Even on the empty poset
  expanding the blocks would require more than $5\cdot10^{34}$
  entries. Nonempty cores can also make the block calculation costly.
* In `18127eb44`, [paired_port_total](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePortObservation.lean)
  equates a weighted sum over stored blocks to the original online
  fold. The summand can be any natural-valued function of the two
  words on a protected stack. Taking the length of the first word
  counts the number of bits stored, summed over all steps.

The [Python calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_projection.py)
followed the parsed caller from the header to the sole visit and
from the reconstructed return through halt. It used grid charges,
unary lengths, individual two-cell solves and the signs of the
unreduced Lagrange pair for the three intervening durations.
It charged the saved stacks for those durations and measured the
caller stacks before each outside instruction. The last column
gives the decoded count.

| Labels | Steps to entry | Grid steps | Steps from return | Entries | Count |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 63 | 758,147 | 94 | 160 | 1 |
| 1 | 139 | 798,411 | 235 | 377 | 1 |
| 2 | 301 | 840,075 | 670 | 974 | 2 |
| 3 | 654 | 883,163 | 1,885 | 2,542 | 6 |
| 4 | 1,363 | 927,699 | 4,846 | 6,212 | 24 |
| 5 | 2,653 | 973,707 | 11,239 | 13,895 | 120 |

At zero labels the production and reconstruction charges were
1,063,773,052,897,491,358,313,679,453,478,261 and
53,742,248,825,462,111,908,385,802,131,601,320. The five lengths
sum to the [proposed minimum](#tranche-63-from-header-to-halt).
The bit totals for source, subtotal, value and output were
$1$, $109612043756719206533398963171675697$, $6$ and $1$.

### The changing stacks of the first width copy

For an empty core, write $B$ for the start of reconstruction and
$W=8(66283(n+1))^3$. In `c854dfe93` the [restoration trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRestoreWindow.lean)
starts immediately after the empty fork. For each $0\le i\le W$,
the source lengths on the three stacks are as follows.

| Absolute step | Instruction | `pw` | `qw` | `t1` |
| --- | --- | ---: | ---: | ---: |
| $B+i$ | fork | $W-i$ | $i$ | $i$ |
| $B+W+1+i$ | restore | $i$ | $W$ | $W-i$ |

The last test in each row fails. The proposed [copy_edge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyCursor.lean)
recovers both complete configurations at every one of these $2W+2$
indices without walking either loop. At zero labels that interval
has 4,659,361,988,594,994 instructions. The [general query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedObservation.lean)
can resume at the last empty test. Other intervals can still require
a long scan. In `30f048d62`, [copy_bit_steps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyObservation.lean)
gives the bit totals over this interval as $D,3D/2,D$ respectively,
where $D=W(W+1)$. It reads the original chronological log in the
statement and pairs the two rows at each $i$ in the proof.

In `b7208c455` the [Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_packed.py)
used the parsed instruction trees on affine stack lengths.
Pushes and pops change lengths by constants. Both endpoints of
each successful range must take the same branch. Each failed pop
is checked separately. Literal Python runs for widths 0 through 11,
65 and 1,024 agreed with the three sums. At the six original widths
the model rebuilt 309 records and issued the [earlier 198 steps](#what-was-sampled-after-the-point-calls)
plus the last eight restores, the empty test and the following
drop on each input. This gives 252 steps of the copies and six
drops, all from calculated positions. **The private steps omitted
by the projection have not all been executed.**

### Verification and paper status

These checks passed on xanthe in the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_packed.py
python3 -B check_projection.py
python3 -B check_verify_phases.py
git diff --check 96192a808693
```

All 63 Python tests passed. The static screen covered 590 modules
and both drivers, with 3,398 distinct axiom requests including
1,127 public sample proofs. The polynomial check covered 94 size
bindings, 229 definitions and 50 differences. These checks provide
no Lean elaboration or kernel evidence.

The [Lean driver](lean/HasseCoverChecks.lean) includes the last
window from `e3241c85e`, checks both continuations, and compares
the first, middle and last positions of each phase. It also checks
the initial and halted stores and a lookup at the time of halt.
The [Python driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires six `Projection` and six `Packed` rows with all bit totals.
The executable comparisons remain pending.

On bakkie the coordinator can run one fresh build from the root.

```bash
bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

The existing driver uses `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Retain both 639-input snapshots and all logs. The six headline
checks depend on 264 modules, the slice on 380, each of the two
stack sum modules on 377 and the executable driver on 473.
The planner orders 524 modules before the final 66 involving
the [one-edge reductions](#tranche-59-positive-bit-counts-and-literal-cutoffs).
Check the group 63 resource line, the [axiom reports](lean/HasseCoverAudit.lean),
all 37 kernel batches and the executable results. A full receipt
requires zero `sorry`, `admit` and `native_decide` and only
`propext`, `Classical.choice` and `Quot.sound` as axioms.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `4e79702c765143c7449daa7506e5466f3887f3ba85e97e95e1eb6c0f339e55b9`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`7da6eae82cfe` with SHA-256
`40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild is pending.

## Tranche 63 from header to halt

**PARTIAL, UNVERIFIED.** The clean worktree advanced from
`b711e49c4796` to `7da6eae82cfe` by fetch and fast-forward. Only
the PDF changed in that step. This tranche adds fourteen small Lean
modules, makes the existing `first_two` trace lemma available outside
its module and extends both drivers. Xanthe ran no Lean command,
build, install or PDF renderer.

### What the full observation would establish

The [proposed lower bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedMinimum.lean) in
`72a130b85` gives the exact minimum number of paired instructions
from the encoded header through the step entering halt,

$$M=54{,}806{,}021{,}878{,}359{,}603{,}266{,}699{,}481{,}585{,}837{,}885.$$

For an empty core, the [doubled polynomial](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainPolynomial.lean)
has constant term $2M$, positive linear coefficient and a nonnegative
additional charge. Equality occurs at zero labels. A nonempty core
requires at least one interpolation and even the weaker core bound
$h\ge 1$ gives a call floor of $2^{872}$. Thus `all_paired_live`
would make $b<M$ equivalent to every input still being live after
$b$ steps. The shortest input takes 63 steps to reach interpolation.
Its remaining time agrees with [tranche 61](#tranche-61-from-the-first-grid-test-through-halt).

The following are statements in the new source. No build has
established them for this revision.

* In `cd4cb50df`, [Linked](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepLog.lean) checks that
  each pair begins at the previous destination and performs one
  Mathlib TM2 step on the compiled program. It checks the whole
  configuration, including private stacks. The [transcript](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepTranscript.lean)
  records the actual observer events and reverses the accumulator
  once. [paired_log_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedLog.lean) identifies every
  locally valid log from the encoded input to a halted store with
  that transcript and fixes the output. Splitting it at the first
  accepted tuple includes all later calls.
* In `36419f42c` and `27e3a99bf`, [watchOne](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepSelect.lean)
  keeps one selected pair and continues to halt. The [cursor](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedCursor.lean)
  can start at a proved checkpoint. [locate_walk](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedObservation.lean)
  says that looking up index $j$ returns what the online pass saves.
  It returns no pair exactly when $j\ge T$, where $T$ is the total
  time from the header. A query on a nonempty core runs from the
  header. Even an empty-core query can still need a long literal scan.
* [full_path](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedPath.lean) in `27e3a99bf` requires
  the correct initial store, a single compiled step from frame $j$
  to frame $j+1$ for **every** $j<T$, the output-only store at
  $T$ and no successor there. The two queries may use different
  checkpoints. `full_path_zero` specializes the entire statement to
  $T=M$ and output 1. This uses the existing terminating trace and
  scalar clock. It does not evaluate $M$ calls of the step function.
* In `9f480b367`, [paired_log_slice](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedSlice.lean)
  splits the chronological log at any two indices, including equal
  endpoints. The three pieces are generated by independent queries.
  Folding all pairs in order would agree with running any observer
  online, including one which depends on every step.

### What was sampled after the point calls

In `1f1986155` the [packed stacks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedStack.lean)
represent a nonempty run by its bit and the number of repetitions
after the first. A high padding block uses one entry. The
[interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedStep.lean) still issues exactly one
finite instruction tree per control label. It never needs to
construct $2^W$ to truncate or pad a nonnegative word.

In `a858695ff` the [table](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePackedRecords.lean) for an
empty core uses $G=n+49$ point and value pairs in increasing order.
The pair width is $W=8(66283(n+1))^3$ per word. The
[proposed start index](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordBoundary.lean) $B$ adds
the entry distance to the interpolation duration less its Lagrange
suffix. At $B+i$ for $0\le i\le W$ the [width copy](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseForkWindow.lean)
would have $W-i,i,i$ marks in the source, temporary and destination.
The other stacks, including the $2GW$ bits of the table, stay fixed.
The empty test occurs at $B+W$ and starts the restoration loop.

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_packed.py) in `3669f4859` added
the separate costs of the approach, grid and scale setup, width
builder, sweep and point solves to compute $B$. It compared all 309
two-cell results after factorial division to
$\sum_{i=0}^n t^i(2t+1)^{n-i}$ and checked the packed lengths.
The final column counts transitions from the encoded header.

| $n$ | Pairs | Table blocks | $W$ | Calculated $B$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 49 | 384 | 2,329,680,994,297,496 | 1,063,773,052,897,491,358,313,679,454,236,471 |
| 1 | 50 | 665 | 18,637,447,954,379,968 | 347,354,466,252,222,717,399,773,159,279,085,144 |
| 2 | 51 | 965 | 62,901,386,846,032,392 | 7,264,289,081,695,144,947,962,049,832,570,039,564 |
| 3 | 52 | 1,273 | 149,099,583,635,039,744 | 60,111,774,511,744,547,971,284,254,641,440,405,294 |
| 4 | 53 | 1,591 | 291,210,124,287,187,000 | 305,631,224,700,441,494,135,095,388,539,089,015,189 |
| 5 | 54 | 1,924 | 503,211,094,768,259,136 | 1,148,612,297,152,737,801,326,164,985,858,290,210,516 |

For each row Python issued eight instructions at $B$, eight at
$B+W/2$ and seventeen at $B+W-8$. The last window covered eight
forks, the failed pop and eight restores. Python checked the active
loop and the three changing stacks at every position. It represented
the unary stacks by counts and used the parsed instruction trees.
That gives $6(8+8+17)=198$ modeled transitions. These windows are
disjoint from the [earlier live prefixes](#tranche-62-observing-individual-transitions).
The intervening steps have not been observed.

### Local checks and outstanding verification

Commands on xanthe in the report directory included

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_packed.py
python3 -B check_verify_phases.py
git diff --check 7da6eae82cfe
```

All 60 Python tests passed. The new tests exercise zero width,
every starting fork at widths through nine, the change to restoration
and rejection of altered block counts, empty-test indices and
restored lengths. The polynomial screen checked 94 size bindings,
229 definitions and 50 polynomial differences. The static source
screen covered 578 report modules and both drivers with 3,371
distinct axiom requests, including 1,108 public sample proofs.
These checks provide no Lean elaboration or kernel evidence.

The [executable driver](lean/HasseCoverChecks.lean) now compares
complete packed tables and checks the original labels and all stacks
in the windows. It also queries the header, interpolation entry,
width copy, drain, last two steps, halt and seven steps past halt.
The short adaptive run at zero labels exercises both an entire log
and the online selector. The [Python driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires all six `Packed` rows along with the earlier checks.
Neither driver attempts a full single-step paired run.

On bakkie use one fresh work directory with the pinned dependencies.
Run the following once from the repository root.

```bash
bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"
```

The driver uses `-M49152 -j2 --trust=0 -DwarningAsError=true`.
Keep both 626-input snapshots and all logs. The six headline checks
depend on 264 modules, the slice on 378 and the executable driver
on 462. The build orders 512 modules before the final 66 involving
the long numerical reductions. The [one-edge clocks](#tranche-59-positive-bit-counts-and-literal-cutoffs)
still need 161,712 kernel comparisons. Record elapsed time and
peak RSS from the [group 63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
`Resources` line in this build. Check the [axiom reports](lean/HasseCoverAudit.lean),
all 37 kernel batches and the executable results. Require zero
`sorry`, `admit` or `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` as axioms. The default
40-module command alone cannot establish the full result.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `56df3704afe25c589f8166a7773556fc2302e8a543af01a623c80185a497a4ae`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) at `7da6eae82cfe`
has SHA-256 `40eab44c57e742cfe3ce5d6d035761e586ea1378486206b9d0f085b52207ee34`.
The coordinator rebuild of the tranche 63 source is pending.

## Tranche 62 observing individual transitions

**PARTIAL, UNVERIFIED.** Fetch and fast-forward found the xanthe
worktree clean at `3ab026b87e25`. Source through `1804a3852547`
adds eleven Lean modules, updates the shared width and entry proofs,
and extends the drivers. Xanthe ran no Lean command, build, install
or PDF renderer. The last reported coordinator check remains the
40-module tranche 47 receipt.

### What the single pass would establish

The [first trial that succeeds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFirstVisit.lean) is the
head of the filtered list of trial indices. The proof uses existence
of a compatible order and strict ordering of the indices to rule out
earlier contributions to its accumulator. In particular the computed
initial configuration does not assume that trial zero succeeds. A
trace from the header identifies its label and all stacks. Removing
that trace from the paired run gives a terminating suffix.

[walkEntry](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryWalk.lean) starts the original paired
controller on those cells. [walkPaired and walkAdaptive](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseHeaderWalk.lean)
start with only the input word at the header. Each uses the same
[loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepWalk.lean). Its termination argument chooses
a length in a proof. Issuing the next instruction consumes one step
of any terminating trace, so the chosen length must decrease. The
proof is erased. No budget search, expected word, schedule, transition
price or arithmetic jump drives this loop.

Let $f$ be any function of an observer value and two complete TM2
configurations. [Each instruction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepFold.lean) is
issued on sparse cells and applies $f$ once to the old and new
configurations. The reference computation uses Mathlib's compiled
step directly. The [meter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepMeter.lean) counts the
updates, including the transition to halt. It excludes the work of
applying $f$ itself. The proposed count from entry plus the approach
time is the full paired time for every input. On the empty input
the proposed count from entry alone is
**54,806,021,878,359,603,266,699,481,585,837,822**.

For a measured count $T$, let $r_i$ be the result of scanning with
budget $i$. The [pointwise statements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryIndex.lean)
cover every $i<T$, including inside the previously skipped middle.

* The label and all stacks in $r_{i+1}$ come from exactly one TM2
  step on $r_i$. The count increases by one and the observer changes
  by $f$ on those same two endpoints.
* [Distinct indices](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepIndex.lean) through $T$ have
  distinct configurations. Otherwise the same terminating state
  would admit two different remaining lengths.
* [Resuming](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStepPause.lean) at any $i\le T$ from the
  actual sparse cells and accumulated value gives the identical
  result, including the order of the sparse cells. A bounded scan
  equals that final result exactly when its budget is at least $T$.

These are source statements. A proof of a loop's behavior does not
supply a log of its execution.

### Inside the width builder

For an antichain put $m=66283$, $x=m(n+1)$. After the grid, cleanup
and scale, the [unary setup](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthBuilder.lean) copies
$n$, pushes one, forms $x$ and duplicates it. Its duration is

$$2n+3 + m(2(n+1)+4)+2 + 2x+2.$$

The [square loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSquareRows.lean) saves one counter
mark, forks the $x$ bits of the second factor to the temporary and
product stacks, tests for empty and restores the factor, including
the last empty test. Thus a row costs $2x+3$. The [mounted prefix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryScale.lean)
and [resumption statement](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntrySquare.lean) concern
the same program as the unbounded walk. At the test after $i$ rows
the remaining and saved counters contain $x-i$ and $i$ marks. The
second factor is $x$, the product is $ix$ and the temporary is empty.

The [Python interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_steps.py) started from the
header, reused the [grid and scale model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_entry.py),
and expanded every unary instruction of the setup and two rows.
The first four time columns are local to paired interpolation entry.
The two middle events record the exact transitions from a nonempty
second factor to empty. Each live stop is before the third row test.
The last two columns are separate adaptive runs from the header.

| $n$ | Setup complete | First depletion | Second depletion | Paired live | Product length | Adaptive halt | Count |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,622,371 | 1,688,655 | 1,821,224 | 1,887,509 | 132,566 | 168 | 1 |
| 1 | 1,927,770 | 2,060,337 | 2,325,472 | 2,458,040 | 265,132 | 388 | 1 |
| 2 | 2,234,569 | 2,433,419 | 2,831,120 | 3,029,971 | 397,698 | 994 | 2 |
| 3 | 2,542,792 | 2,807,925 | 3,338,192 | 3,603,326 | 530,264 | 2,577 | 6 |
| 4 | 2,852,463 | 3,183,879 | 3,846,712 | 4,178,129 | 662,830 | 6,268 | 24 |
| 5 | 3,163,606 | 3,561,305 | 4,356,704 | 4,754,404 | 795,396 | 13,978 | 120 |

The paired prefixes cover 19,911,379 modeled steps from entry,
including 12,726,444 after the scale builder. Python checked the
two product lengths at depletion and every stack at the live stop.
The adaptive runs took 24,373 modeled steps and skipped interpolation.
The paired program still has to complete the square, cube, doublings,
sample evaluations, reconstruction and caller. Even the empty input
would require a width of 2,329,680,994,297,496 cells. The full paired
pass has not been run on either host as part of this tranche.

### Checks and pending coordinator work

Commands run in the report directory on xanthe included

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_steps.py
python3 -B check_entry.py
python3 -B check_verify_phases.py
git diff --check 3ab026b87e25
```

All 58 Python tests passed. Negative cases include a changed
depletion time, product length and adaptive halt time. The weighted
replay still completed all 309 records. The polynomial screen checked
229 definitions and 50 differences. The static source screen covered
564 modules and both drivers, with 3,325 distinct axiom requests
including 1,081 public sample proofs. It does not elaborate Lean.

On bakkie run one fresh build with the pinned dependencies and
`-M49152`. From the repository root use
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"`
with a fresh object directory. Retain both 611-input snapshots and
all logs. The six headline checks use 264 modules. There are 498
modules before the 66 involving the long numerical reductions.
Record elapsed time and peak RSS for [group 63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
from that build's `Resources` line. Check the [axiom audit](lean/HasseCoverAudit.lean),
all 36 kernel batches and the [executable checks](lean/HasseCoverChecks.lean)
with their 447-module closure. Require zero `sorry`, `admit` and
`native_decide` and only `propext`, `Classical.choice` and `Quot.sound`
in the axiom reports.

The [driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) requires all six `Steps` rows.
The Lean checks pause at the first depletion and resume the sparse
observer to the third row test. They run the unbounded loop on the
adaptive shortcuts and require exactly one halt observation per
input. They retain all previous `Entry`, `Drain` and `FullDrain`
checks. No test attempts the full paired walk.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) has
SHA-256 `a7df5cb68b45b5a1f10c050a661f9bda90b542b89ae80fdefc3d38c579b2968d`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the
four-page tranche 47 build with SHA-256
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page inspection await bakkie.

## Tranche 61 from the first grid test through halt

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`9f1a2795e019` after fetch and fast-forward. The Lean sources and
drivers for this tranche are at `f413e9941`. No Lean command, build,
installation or PDF rendering ran on xanthe. The latest receipt
remains the coordinator's default check at tranche 47.

### Literal transition statement

[Entry replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryHalt.lean)
uses the original compiled site, the incoming stacks and a local fuel
budget. The configuration includes the current subtotal, tuple and
census. On a checked visit, `entry_header` compares all stacks, the
control label and spare fuel with the corresponding execution from
the encoded input. The proposed `entry_halt` criterion includes all
subsequent visits. Only later visits pay the extra dispatch charge.
These statements apply to either controller when it reaches the site.

On antichains the original paired program has one visit. The adaptive
program takes a shortcut. For the paired program, the [approach](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryDistance.lean)
costs $n+1$ for the header, $5n^2+7n+15$ for width and accumulator
setup, the greedy cover cost plus seven for the loop setup, four for
the empty trial and its tests, and $26n+24$ for the census. This gives

$$D(n)=\frac{5n^4+5n^3+36n^2+106n+126}{2}.$$

Let $P(n)$ be [the paired clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainClock.lean).
The proposed [literal_entry_steps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryLiteral.lean)
removes this prefix from the terminating trace. Starting at the first
grid test, the iterated Mathlib TM2 step reaches a halt with final
store $S$ at iterate $m$ exactly when

$$m=P(n)-D(n),\qquad S=\mathrm{slots}([],[],[],\mathrm{encodeCount}(n!)).$$

This specifies every stack. In the sparse interpreter, $s$ unused
steps correspond to local fuel $m+s$. Neither statement needs a
schedule, a time measurement or an accelerated replay as a premise.
For $n=0$ the proposed cutoff from entry is
**54,806,021,878,359,603,266,699,481,585,837,822**. The scalar
calculation uses $D(0)=63$. It does not enumerate the transitions.

### What the executable observer does

1. Find the first visit with the ordinary budget `zeroOutside n`.
   The unused part is the time $b$ from return to halt. Start from
   the checked entry configuration and run the [original grid](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryScale.lean),
   the cleanup and the mounted scale builder. The latter two cost
   $n+60$ and 333,893 steps. Read the reversed mask, grid size and
   unary scale 66,283 from the actual sparse store.
2. [Compute the records](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntrySamples.lean)
   in descending point order, dividing each two-slot numerator by $n!$.
   Read the resulting records in ascending order. Form the unreduced
   Lagrange pair, use both signs to price the final division and
   encode the integer quotient at width $n^2+2$.
3. [Charge the middle](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryJump.lean)
   from the start of width construction to the first test of the
   final loop. Clear the three temporary stacks and put the quotient
   and all $n+49$ marks on their stacks. No answer or total time is
   supplied to this computation. The proposed [trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryReplay.lean)
   connects the counter and store returned by the interpreter to the
   state computed by this arithmetic. The proof cancels the executed
   prefix of the existing reconstruction trace.
4. Run the original code for all marks, the empty test and the caller.
   The [guarded observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryResult.lean)
   checks the final store and rejects nonempty cores. Its computed
   budget includes all four parts. The proposed equality of trials
   holds for every budget. Below the charge to the final loop, the
   accelerated trial simply reports no halted result. Inside the
   compressed part it makes no intermediate stack observations.

### Tranche 61 checks on xanthe

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_entry.py)
started at the encoded header on six antichains. It ran the grid
and scale builder, read the mask, followed both unary index loops,
tested all 15,931 index pairs and multiplied the 15,622 off-diagonal
factors using integers. It compared every sample with the independent
coefficient calculation and checked the unreduced pair, exact division,
word narrowing, restored store, final loop and controller output.
The table separates ticks counted by the stack model from the total
local charge. The front column starts at entry and includes the grid,
cleanup and scale. The last column starts at entry and includes the
formula charges and the caller.

| $n$ | $D(n)$ | Grid | Front | Records | $b$ | Stack ticks from header | Count | Predicted steps from entry |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 63 | 758,147 | 1,092,100 | 49 | 94 | 1,366,193 | 1 | 54806021878359603266699481585837822 |
| 1 | 139 | 798,411 | 1,132,365 | 50 | 235 | 1,422,946 | 1 | 3926494886515128319412354868614393847 |
| 2 | 301 | 840,075 | 1,174,030 | 51 | 670 | 1,482,122 | 2 | 49655135062785458132591290720731270108 |
| 3 | 654 | 883,163 | 1,217,119 | 52 | 1,885 | 1,544,348 | 6 | 307583769284207730852508862778102061866 |
| 4 | 1,363 | 927,699 | 1,261,656 | 53 | 4,846 | 1,610,791 | 24 | 1285788187821335833685569005854817870790 |
| 5 | 2,653 | 973,707 | 1,307,665 | 54 | 11,239 | 1,683,398 | 120 | 4185243396679993687190825725708431327645 |

The six stack counters sum to 9,109,798. Long unary and padded word
operations use length arithmetic or transition formulas. All six
weighted totals agree with the paired clock. **The middle has not
been run one instruction at a time.** The weighted computation is
specific to empty cores. The proper-core examples retain the earlier
prefix and suffix checks.

Commands run in the report directory were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_entry.py
python3 -B check_lagrange.py
python3 -B check_drain.py
python3 -B check_segments.py
python3 -B check_outside_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check 9f1a2795e019
```

All 57 Python tests passed. They include a changed sample, invalid
divisions and an independent decomposition of the entry charge for
64 sizes. The static screen covered 553 modules and both drivers,
with 3,294 distinct axiom requests including 1,062 public sample
proofs. The polynomial check covered 229 definitions and 50
differences. The earlier checks matched 16 controller suffixes,
16 private halt boundaries, 19 resumed prefixes per controller,
four absolute grid predictions and eight predicted halt times.

### Pending coordinator checks for tranche 61

Use one fresh build on bakkie with pinned dependencies and
`-M49152`. From the repository root run
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"`
with a fresh object directory. Preserve both 599-input snapshots and
all phase logs. The six headline checks use 264 modules. The first
487 modules precede the 66 that depend on the expensive numerical
comparisons. Record the per-process peak RSS and times from the
`Resources` line for [group 63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
in that build's `compile.log`. Kernel resource measurements are pending.

Check the [axiom audit](lean/HasseCoverAudit.lean), all 35 kernel
replay batches and the [executable checks](lean/HasseCoverChecks.lean)
with their 438-module closure. Require zero `sorry`, `admit` and
`native_decide` and only `propext`, `Classical.choice` and `Quot.sound`
in the axiom reports. The [driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
now requires six `Entry` rows, including the local and total budgets
and every digit of all 309 records. Retain the earlier `Drain` and
`FullDrain` checks. The new Lean probes include the guard, reversed
mask, scale, return store, a budget before the final loop, one step
short of halt, the exact budget and seven spare steps.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) has SHA-256
`4df8043b40c3668af2abe158916f00c4fecef37042c879f4f3ba0835d499694c`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Its rebuild and page check await bakkie.

## Tranche 60 replay from inside interpolation

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`73ce589b7277` after fetch and fast-forward. No Lean command, build,
installation or PDF rendering ran here. The proofs and executable Lean
tests below await the coordinator's build on bakkie.

### Which state is reached

The final instruction of [Lagrange cleanup](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrange.lean)
is a loop test on the unary stack `lag .kn`. The test consumes one
mark if present. Let $k$ be the number of retained points, $c$ the
duration of the call up to return, and $0\le r\le k$. The proposed
[trace invariant](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinalDrain.lean)
locates this test after $c-(r+1)$ steps. All stacks have their return
contents except for the $r$ remaining marks. In particular the output
word has already been written. The invariant includes the original
run and composes with each preceding flow. The
[record split](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordClock.lean)
uses it through reconstruction. The machine and its prices are unchanged.

The [executable restart](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDrainReplay.lean)
follows the right children of the compiled sequence to that test.
It serializes the incoming stacks from the input, tuple index and
subtotal, writes the convolution value to the output stack and adds
$r$ marks. The proposed `drain_view` equality compares the counter,
all stacks and surplus fuel with a run from the call's entry at every
continuation budget. In the standalone program `private_steps` reduces
the actual sparse replay on an arbitrary tail of cells. The empty test
reaches the fresh exit at $r+1$. The extra halt at $r+2$ is discounted
in `flowTrial`. The branch $r=0$ still costs an empty test.

### Local and absolute time

Write $b$ for the distance from the last return to the controller's
halt. For $0<h<n$, the proposed [local halt criterion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDrainHalt.lean)
applies to the last visit of the automatic schedule, even if there are
earlier visits. Either program halts from this state with $s$ spare
steps and only the word $y$ on the output port exactly when

$$F=r+1+b+s,\qquad y=\mathrm{encodeCount}(\mathrm{count}(I)).$$

The suffix takes fuel $F$ and requires no numerical clock. To compare
with a trial from the header using the same *total* budget, `drainLiteral`
charges $t-(r+1+b)$ for the skipped prefix, where $t$ is the full
duration. Below the prefix charge it returns no result. Otherwise it
executes the suffix and checks the full halted store. The analogous
charge for the standalone trial is $c-(r+1)$.

For [one edge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeDrain.lean)
on three through six labels the proposed [specialization](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean)
uses $k=n+60555264$ and the [published paired time](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json)
$p$. It identifies the accelerated and original trials at every budget,
using $p$ and $p+11$ for the controllers and $p-o$ for the standalone
call, where $o$ is the paired time outside interpolation. The latter
allows any incoming accumulator at tuple index 1. This absolute
specialization depends on the previous numerical proofs.

### Finding the paired visit on every input

On empty and full cores the adaptive shortcut has no interpolation
visits. The earlier joint schedule was restricted to $0<h<n$. The
[shared traversal proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentComplete.lean)
now takes the history of the calls as a parameter. Applying it to the
paired program itself gives a proposed [paired schedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedSchedule.lean)
for all inputs. Its search succeeds exactly at and above the ordinary
time outside calls. The proof cancels the same list of call costs from
two trace lengths, one from the schedule and one from the arithmetic
clock.

For [antichains](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainDrain.lean)
both the standalone and the paired trial use all $n+49$ marks. The
paired replay searches from the header using `zeroOutside n` and charges
the prefix using `antichainPaired n`. Its proposed equality with the
literal trial at every budget requires no successful check or numerical
duration as a premise.

### Tranche 60 checks on xanthe

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_drain.py)
checked the path to the last loop in the Lean definitions and ran the
controller from the header to the first call. It reconstructed the
checkpoint separately by convolution, interpreted the original
`dropAll` code and followed each controller continuation, using the
existing arithmetic models. The table gives paired entry times and
suffix lengths $r+1+b$. Both one-edge controllers have the same suffix
length. Adaptive entry is 11 steps later.

| Core $h$ | Labels $n$ | Entry | Marks $r$ | After return $b$ | Suffix | Word value | Count |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 63 | 49 | 94 | 144 | 1 | 1 |
| 0 | 1 | 139 | 50 | 235 | 286 | 1 | 1 |
| 0 | 2 | 301 | 51 | 670 | 722 | 1 | 2 |
| 0 | 3 | 654 | 52 | 1,885 | 1,938 | 1 | 6 |
| 0 | 4 | 1,363 | 53 | 4,846 | 4,900 | 1 | 24 |
| 0 | 5 | 2,653 | 54 | 11,239 | 11,294 | 1 | 120 |
| 2 | 3 | 2,154 | 4,096 | 2,656 | 6,753 | 3 | 3 |
| 2 | 4 | 3,426 | 4,096 | 5,897 | 9,994 | 6 | 12 |
| 2 | 5 | 5,424 | 4,096 | 12,650 | 16,747 | 10 | 60 |
| 2 | 6 | 8,463 | 4,096 | 25,561 | 29,658 | 15 | 360 |

Two additional cases on full cores tested the paired program alone
with one mark left. For a chain of two labels, the ordinary search
cost 2,594 steps and the last suffix cost 1,243. For two disjoint edges,
the ordinary search cost 305,923 steps over six visits. The last tuple
index was 177. The subtotal 5 and coefficient 1 gave output 6 after
62,233 steps from the checkpoint. For all six empty cores and both
full cores the paired search failed one step short.

All 16 controller cases remained live one step short and halted at the
predicted suffix length with the expected output, also with seven extra
steps. The 16 standalone cases include $r=0$ for each one-edge input
with isolates.
The logged prefix charges come from the clock formulas. Even on the
empty input the 144-step suffix starts at predicted paired time
54,806,021,878,359,603,266,699,481,585,837,741. **The intervening grid,
sample solves and reconstruction were not executed in these runs.**

Commands run from the report directory were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_lagrange.py
python3 -B check_drain.py
python3 -B check_segments.py
python3 -B check_outside_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check 73ce589b7277
```

The static screen covered 545 report modules and both drivers with
3,269 distinct axiom requests including 1,037 public sample proofs.
All 54 Python tests passed. They include rejection of a wrong counter,
a missing empty test and malformed replay rows. Time analysis covered
229 definitions and 50 polynomial differences. The segment checks
matched 19 resumed prefixes per controller. The outside time comparison
covered 32 inputs including eight adaptive shortcuts. The absolute
timing check reproduced four grid predictions and eight halt predictions.

### Pending coordinator checks for tranche 60

On bakkie use one fresh build with the pinned dependencies and
`-M49152`. From the repository root run
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"`
with a fresh object directory. Preserve both 590-input snapshots and
the phase logs. The six headline checks have a 264-module closure.
The first 479 modules are independent of the final 66 modules that
require the expensive comparisons. The [driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
now records Linux exit status, elapsed and CPU seconds and peak RSS in
KiB for each child process. Read the `Resources` line for
[group 63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
in `compile.log` from that same build. This is a per-process peak.
Python subprocess tests checked the logger and a simulated signal
checked negative exit status. **Kernel resource measurements remain pending.**

Check the [combined audit](lean/HasseCoverAudit.lean), all 35 kernel
replay batches and the [executable checks](lean/HasseCoverChecks.lean)
with their 430-module closure. Require the ten `Drain` rows with exact
prefixes and both `FullDrain` rows. Require zero `sorry`, `admit` and
`native_decide`, and only `propext`,
`Classical.choice` and `Quot.sound` in the axiom reports. A successful
suffix replay still leaves full execution from entry unobserved.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) has SHA-256
`b5e34c1df3f6ba310802f0edc51e49cbaf782e2e123746d4ab3a60c740d42bfc`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Its rebuild and page check await bakkie.

## Tranche 59 positive bit counts and literal cutoffs

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`ba987a4285ab` after fetch and fast-forward. No Lean command, build,
installation or PDF rendering ran here. The [numerical theorem statements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean)
have no bit-sum premise. Their proofs require the kernel to complete
all the new comparisons and to check the earlier reductions.

### From the normalized polynomials to one integer

Let $q=2^w$ and $P_B(f)=\sum_{i<B}q^if(i)$. For the forward difference
$\Delta f(i)=f(i+1)-f(i)$ the [endpoint calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridGeometric.lean)
gives

$$(q-1)P_B(f)=q^B f(B)-f(0)-qP_B(\Delta f).$$

The difference of order $d+1$ vanishes for degree at most $d$.
This gives a signed exact division per degree, using a shift by $wB$
for the top weight. The [slice proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSlices.lean)
identifies the resulting table with the earlier [packed expansion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridPacking.lean).
Its initial values can extend beyond the interval. Only the blocks
actually counted need positive entries that fit the fields.

A job starts at its own first point. The first 15 slices have
$231\cdot16384=3784704$ points each. The last takes the remainder
through 60,555,268 inclusive. An initial partial block leaves a whole
number of blocks per slice. In the actual jobs the first point lies
between 2 and 132. Empty and shorter test intervals also use the same
clipped boundaries.

[Each certificate](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeCertificates.lean)
lists the normalized coefficients, the first point and one hexadecimal
word. The low 29 bits give the first proposed count. For each batch,
compare the entire ordered input list with the jobs from `singleCodes`,
so a repeated job is charged once per occurrence. Compare each extracted
entry to the **untruncated** natural result with `decide +kernel`.
A separate comparison checks the batch total. The [join](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean)
requires contiguous spans covering batches 0 through 255.

| Proposed equality | Value |
| --- | ---: |
| Positive set bits $Q$ | 37,278,589,560,845 |
| Nonlinear inspections $149623119873982+Q$ | 186,901,709,434,827 |
| Common inspections including affine terms | 189,863,551,316,776 |

The proposed `edge_bit_test` now concludes `edgeBitTest B = true` for
every block length via the earlier equivalence. The 64 proof modules
carry 10,107 job occurrences and 161,712 slice comparisons. The largest
contains 350 occurrences. The first scheduled group,
[63](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean),
has one degree-six job, then three empty batches. It measures the cost
of 16 full-size comparisons when built on the coordinator's host.
Memory and time for these reductions remain unknown. A static source
check cannot establish that they finish.

### What a literal observer would return

Let $p$ denote the paired time in the [published table](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json).
For every budget the [observer statement](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeLiteral.lean)
gives `none` below the threshold, and the duration, answer word and no
cuts at or above it. The paired and adaptive thresholds are $p$ and
$p+11$. The standalone interpolation has threshold $p-o$,
discounting the private halt. It updates only the output stack at
the unique surviving tuple index 1.

| Labels | Paired steps outside interpolation $o$ | Interpolation value | Count after factorials |
| ---: | ---: | ---: | ---: |
| 3 | 4,810 | 3 | 3 |
| 4 | 9,323 | 6 | 12 |
| 5 | 18,074 | 10 | 60 |
| 6 | 34,024 | 15 | 360 |

For any number $m+1$ of isolates the proposed interpolation value is
$((m+3)!/2)/(m+1)!$. The single surviving order supplies the whole
count and the isolates supply the only nontrivial factorial.
**No complete literal interpolation was observed through halt.**
The [replay lower bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayBarrier.lean)
on proper nonempty cores still exceeds $2^{2422}$ transitions.

### Tranche 59 checks on xanthe

The proof sources through `d6fdc5b273f5` passed the static screen.
A fresh four-process Python pass used the existing system GMP routines,
4,096-field blocks and a single forward-difference traversal per distinct
job. The traversal recorded a subtotal at every slice boundary and checked
the last whole block by direct polynomial packing. This pass recomputed
603,736,009,916 distinct polynomial-point pairs and matched all five
[degree totals](#full-nonlinear-recomputation) from tranche 58. Including
multiplicities gives 612,032,081,495 values. The 159,520 distinct job-slice
entries range from 73,714,439 to 410,903,058.

The [reproducer](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_certificates.py)
can recompute the same certificates with fresh initialization at each
boundary using `python3 -B check_edge_certificates.py --full --processes 4`.
The full pass above shared state between slices. It did not run this
second full recalculation. To regenerate the source files, replace
`--full` with `--emit "$new_directory"` for a fresh directory.
The following additional checks ran from the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_edge_tails.py
python3 -B check_edge_inspections.py
python3 -B check_edge_certificates.py --pilot
python3 -B check_edge_certificates.py
python3 -B check_successor_clock.py --absolute
git diff --check ba987a4285ab
```

* The default certificate check matched the 65 generated files, both
  17-point endpoint blocks for all 9,970 jobs and three full-sized slices
  per degree using the proposed 16,384-field recurrence. The pilot
  recomputed all 16 entries of group 63 and directly enumerated
  11,354,115 values in slices 0, 7 and 15.
* The static screen covered 539 modules and both drivers, with 3,243
  distinct axiom requests including 1,014 public sample proofs. All 49
  Python tests passed. They include a transfer of one bit between slices
  preserving the aggregate, clipped boundaries, out-of-range certificate
  fields and signed geometric sums. The phase tests simulate processes.
* The timing checks matched all four grids and eight halt predictions,
  624,600 oriented determinant values, the 256 nonlinear batches,
  the five final windows and the earlier doubling bounds. The time
  analysis covered 229 definitions and 50 polynomial differences.
  The four literal statements also matched the grid numbers, outside
  prices and the counts of endpoint position pairs on three to six labels.

### Pending coordinator checks for tranche 59

Use one fresh build on bakkie with the pinned dependencies and
`-M49152`. Run
`bash research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh --full "$work/objects"`
from the repository root with a fresh object directory. Preserve the
two 583-input snapshots and the phase logs. The six headline statements
still have a 263-module closure. The driver puts the 66 modules that
need the new comparisons after all 473 independent modules. Record
peak memory and elapsed time for the pilot in that build. Check the
[combined audit](lean/HasseCoverAudit.lean), all 34 kernel replay
batches and the [executable checks](lean/HasseCoverChecks.lean) with
their 414-module closure. Require zero `sorry`, `admit` and
`native_decide`, and only `propext`, `Classical.choice` and `Quot.sound`
in the axiom reports. Failure or exhaustion of resources on any group
leaves the numerical result unverified.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) has SHA-256
`a701d2851a0d695105148874d4046af6896c7a54d10617ebc9bc1ab0b0075c46`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Its rebuild and page check await bakkie.

## Tranche 58 nonlinear inspections and replay budgets

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`c1ae791f36d1` after fetch and fast-forward. The source through
`387cd1880` awaits bakkie. No Lean command, build, installation or
PDF rendering ran on xanthe.

### The remaining equality

Let $N=60555267$ and let $R$ denote the [nonlinear inspection sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeInspections.lean)
for $2\le t\le N+1$. At each point discard the 366 visits already
charged by the affine calculation. The [cancellation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeCancellation.lean)
uses only equality of opposite codes. It consumes one occurrence at a
time within each of 256 batches, preserving the other multiplicities.

| Part of $R$ | Visits over the whole interval | Charge | Evidence at this revision |
| --- | ---: | ---: | --- |
| 7,776 opposite pairs per point | 941,755,512,384 | 149,623,119,670,333 | Lean source and Python |
| Exceptional prefixes of the 10,107 singles | 2,074 | 203,649 | Lean source and Python |
| Positive parts of the singles | 612,032,081,495 | 37,278,589,560,845 | Python only |
| Total | 1,553,787,595,953 | 186,901,709,434,827 | Conditional in Lean |

For a pair, decode six balanced coefficients at $B=2^{328}$ and
[check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePairCodes.lean) that the polynomial $p$ has the
required value at $B$. Substitution at $t$ agrees modulo $B-t$. A bound
on the sum of absolute terms gives $|p(t)|<2^{318}$, so both centered
residues have the intended signed values. A [clipped valuation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePairDepth.lean)
of 318 at zero makes the two charges there sum to four. On nonzero
values the pair costs $322-v_2(p(t))$, regardless of the sign.

The [recursion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeValuations.lean) shifts the argument by
two and separates even and odd indices. When every coefficient is
even, divide by two and charge the entire interval once. After a
parity split, a child with odd constant term contributes zero.
The fallback is the original sum. The weighted depth is
1,999,517,823,491, subtracted from $322\cdot7776N$.

For a single, [check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositive.lean) that multiplying
a proposed normalized polynomial by the proposed power of two restores
the code at $B$. At the first tail point check positivity of the
polynomial and nonnegativity of each Horner suffix. This gives
monotonicity, so the final value checks every field width at once.
[The six columns per batch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeTailData.lean) are pair
count, depth sum, single count, number of exceptional visits, their
charge and the sum of all field widths. [The checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeTailChecks.lean)
use sixteen groups of sixteen rows.

In [the resulting identity](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRemainder.lean),
$R=149623119873982+Q$. The last term counts the bits of all normalized
positive values, with the original multiplicities. It has no
determinant evaluations inside the point loop. The [field total](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeTailBounds.lean)
gives $Q\le77962725999390$. Including the affine charge therefore gives
$152584961755931\le S\le230547687755321$ for the full short sum $S$.

The [packed version](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSingleCosts.lean) counts a scalar
prefix before the whole blocks. The [mask](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridBitPairs.lean)
for $n$ adjacent pairs of $w$-bit fields is
$(2^{2wn}-1)/(2^w+1)$. Each pass combines the two halves. After
[five passes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridBitCount.lean), reduction modulo $2^{32}-1$
adds the 32-bit fields. Size checks guard both the input and the sum.
The [loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridBitLoop.lean) advances a list of $d+1$ signed
differences using the previous row. The [comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePacked.lean)
`edgeBitTest B` for block length $B$ is equivalent in source to the
original equality for $R$. **No theorem here establishes that this
Boolean is true.** The full build checks that equivalence and the
conditional implication to the eight thresholds. It does not attempt
a kernel reduction of 612 billion values.

### Full nonlinear recomputation

The four-process Python pass used the existing system GMP library
and held its results in memory. It ran `check_edge_tails.full(4, True)`
from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) without reading saved subtotals.
The equivalent command with the additional small comparisons is

```bash
python3 -B check_edge_tails.py --full --processes 4 --gmp
```

The [new enumeration](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_tails.py) starts from the actual
oriented determinant codes. It matches the normalized jobs from the
[previous arithmetic model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_absolute.py), dropping the
affine jobs and starting at 2 or later. The two models share the
packed summation routine. Each distinct job is evaluated once. The
last packed block is compared to direct evaluation.

| Degree | Distinct jobs | Distinct polynomial-point pairs | With multiplicity | Set bits with multiplicity |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1,460 | 88,410,689,800 | 95,374,545,505 | 3,246,405,878,620 |
| 3 | 2,378 | 144,000,424,916 | 145,332,640,790 | 7,245,504,249,343 |
| 4 | 4,410 | 267,048,725,727 | 267,048,725,727 | 17,936,313,941,237 |
| 5 | 1,512 | 91,559,563,497 | 91,559,563,497 | 7,599,637,734,429 |
| 6 | 210 | 12,716,605,976 | 12,716,605,976 | 1,250,727,757,216 |
| **All** | **9,970** | **603,736,009,916** | **612,032,081,495** | **37,278,589,560,845** |

The result recovers $S=189863551316776$. The separate successor check
matched the four grid predictions and the eight halt predictions in
[the published table](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json). That check uses
the earlier stored correction. The full pass above recomputed $Q$.

### What the replay result says

Swapping the ranks of the two endpoints gives the [answer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeOutputs.lean)
$(m+3)!/2$ on `oneEdge m`. The [budget theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReplay.lean)
gives the same first successful exponent for both original controllers.
For every budget through $2^{k-1}$ the control label remains live. For
every budget at least $2^k$ the literal observer returns the encoded
answer, a fixed duration for that program and no cuts. The full store
passes the halted-state test in the same statement.

| Labels | Answer | First exponent $k$ | Leading digits fixed for each clock |
| ---: | ---: | ---: | ---: |
| 3 | 3 | 2,472 | 730 of 745 |
| 4 | 12 | 3,468 | 1,029 of 1,044 |
| 5 | 60 | 3,470 | 1,030 of 1,045 |
| 6 | 360 | 3,472 | 1,030 of 1,046 |

These conclusions use bounds on $S$ only. The [general lower bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayBarrier.lean)
already keeps both controllers live through $2^{2422}$ transitions
on proper nonempty cores. **No complete unmodified interpolation
through halt was observed.**

### Tranche 58 checks on xanthe

In addition to the full pass, the following ran from the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_grid_pairs.py
python3 -B check_grid_absolute.py --gmp
python3 -B check_edge_inspections.py
python3 -B check_edge_tails.py
python3 -B check_successor_clock.py --absolute
git diff --check c1ae791f36d1
```

* The static screen covered 469 modules and both drivers, with 3,157
  distinct axiom requests including 1,007 public sample proofs.
  The first simulated check caught the missing audit registrations
  during integration. All 45 tests passed after registration. They
  include six aggregate-preserving batch changes, 48 scalar depth
  checks, 252 clipped polynomial sums and all 65,536 two-byte words.
* Python matched 256 six-entry rows, all widths from the endpoint
  calculation (minimum 52, maximum 218) and two block lengths for
  each of five final windows of 128 points. Independent enumeration
  of 870 permutations gave the four answers. Both endpoints of each
  predicted interval gave the stated first budget and leading digits.
* The earlier checks covered 624,600 oriented determinants, 131,070
  signed words, 2,500 packed batches and 45,073 points at each
  degree one through six. The source time check examined 229
  definitions and 50 polynomial differences.

### Pending coordinator checks for tranche 58

Use one fresh build on bakkie with the pinned dependencies and
`-M49152`. From the repository root run
`bash "research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh" --full "$work/objects"` with a fresh object
directory. Keep both snapshots of the 512 source inputs and all phase
logs. The six headline statements use 263 modules, leaving 206 others.
Check the [audit](lean/HasseCoverAudit.lean), all 30 kernel replay
batches and the [executable checks](lean/HasseCoverChecks.lean) with
their 412-module closure. Require zero `sorry`, `admit` or
`native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` in the axiom reports. The grouped kernel reductions
still need resource measurements. Compare all 256 nonlinear rows
and the five scalar and packed windows with Python.

At `ff2cdc82d` the [TeX](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256 `b86279b13a5285a5d1132585657c1c12cd089da981ec188488455ced2a3c4f68`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Its rebuild and page check await bakkie.

## Tranche 57 absolute grid inspections

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`238cfe72f29b` after fetch and fast-forward. No new coordinator
receipt was supplied. No Lean command, build, installation or PDF
rendering ran on xanthe.

### What remains in the four grids

For one edge and $n-2$ isolated labels, $3\le n\le6$, let
$G=60555265+n$ and let $w$ be the grid width parameter. Each word
has $w+1$ bits. The proposed [inspection formula](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeInspections.lean)
is

$$ (w-320)(7926G+1075)+E_n+S. $$

Here $E_n$ counts the 321-bit inspections at the rejected first
point and the points after 60,555,268. The common sum $S$ covers
points 2 through 60,555,268 inclusive, also at 321 bits. The last
column adds the fixed work, sign extensions and $E_n$. Adding $S$
gives the whole [grid clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeGridTotals.lean).

| $n$ | Fixed transitions | $E_n$ | Grid transitions less $S$ |
| ---: | ---: | ---: | ---: |
| 3 | 710165170464942294215625670448598 | 2848955 | 710165170465262000342192978781978 |
| 4 | 710165205647574145973851971762551 | 6031413 | 710165205647893852110978430746098 |
| 5 | 710165240830207159731769851515932 | 9193121 | 710165240830526865879455461303268 |
| 6 | 710165276012841335489398498768653 | 12376540 | 710165276013161041647643259555861 |

* The [fixed cost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeFixed.lean) uses the 1,024 column masks
  and 64 row masks. At a given number of selected columns the price
  is affine in the sum of their base addresses. The
  [grouped sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeFixedColumns.lean) needs just the number
  of masks and the total of those address sums at each size. The
  odometer contributes 786,646 steps per sweep outside the mask prices.
* Every determinant has order at most six, since appending a row
  requires an unused row. The [bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeDrainBounds.lean)
  $6!(1+60555271\cdot6^{10})^6<2^{320}$ lets us count extra sign
  bits separately. The [batch checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeVisitChecks.lean)
  give 26,025 visits per point, five zeros at point 1, 159,595
  negatives across points 1 through 20 and 7,926 at point 21.
  Sign propagation from 21 gives $7926G+1075$ negatives. Each zero
  costs two ticks. The three added endpoints cost 3,182,458,
  3,161,708 and 3,183,419 ticks at 321 bits.
* The [recovery formula](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeResidues.lean) evaluates a
  determinant once at $B=2^{328}$. Affine entries agree modulo $B-t$
  at $B$ and $t$, and so do the oriented determinants. Their size
  bound gives $z(t)=((z(B)+2^{320})\bmod(B-t))-2^{320}$.
  For a negative value $-x$, the [byte count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeBits.lean)
  subtracts the number of set bits of $x-1$ from 321.

### The affine part of the common sum

The [affine test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeLines.lean) checks the exact signed
identity $z(B)=\pm(a(B-2)+b)$ with $a\ge0$, $b>0$ and
$aN+b<2^{52}$ for $N=60555267$. Recovery gives $\pm(ai+b)$ at
$t=i+2$ for $0\le i<N$. This also covers constant visits. For
$0\le x<2^{52}$ the [bit count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeAffineBits.lean) is
$x-\sum_{j=1}^{52}\lfloor x/2^j\rfloor$.

For $F(n,m,a,b)=\sum_{i=0}^{n-1}\lfloor(ai+b)/m\rfloor$,
first extract integral multiples of $m$ from $a$ and $b$. With
$0\le a,b<m$, put $y=an+b$. If $y<m$ the sum vanishes.
Otherwise [exchanging the axes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeFloors.lean) gives
$F(\lfloor y/m\rfloor,a,m,y\bmod m)$. The source falls back
to the defining sum if it exhausts the recursion budget.

The 366 affine visits account for 22,163,227,722 values across the
interval. The proposed identity is $S=2961841881949+R$.
The unresolved sum $R$ covers 25,659 visits per point or
1,553,787,595,953 individual inspections before grouping.
**The equality `edgeRemainder = 186901709434827` is unproved.**
It is the sole numerical premise of
[`edge_absolute_predictions`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePrefixes.lean).

### What follows without the predicted remainder

For each [published paired prediction](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json)
$p$, the new [budget statements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean)
use $p-189863551316776+S$. The adaptive budget is eleven larger.
Subtracting consecutive budgets cancels $S$ for each program. The
same cancellation gives the three numerical grid increments in
`edge_grid_increments`. Each 321-bit inspection costs between one
and 321 ticks, so $1575950823675\le S\le505880214399675$.
The [decimal comparisons](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePrefixes.lean) use this
interval for both programs.

| Labels | Digits in each prediction | Leading digits fixed in source | Digits omitted |
| ---: | ---: | ---: | ---: |
| 3 | 745 | 729 | 16 |
| 4 | 1,044 | 1,029 | 15 |
| 5 | 1,045 | 1,030 | 15 |
| 6 | 1,046 | 1,030 | 16 |

### Tranche 57 checks on xanthe

The following checks ran from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/).

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_grid_det.py
python3 -B check_grid_minors.py
python3 -B check_grid_pairs.py
python3 -B check_grid_growth.py
python3 -B check_grid_signs.py
python3 -B check_grid_absolute.py
python3 -B check_edge_advance.py
python3 -B check_edge_parts.py
python3 -B check_edge_masks.py
python3 -B check_edge_inspections.py
python3 -B check_successor_clock.py --absolute
git diff --check 238cfe72f29b
```

* The static screen passed for 453 report modules and both drivers
  with zero forbidden proof tokens. It counted 3,120 distinct axiom
  requests including 1,002 public sample proofs. The 42 simulated
  driver tests passed, including 720 floor sums, 120 progression
  bit counts and rejection of two changed batch values with unchanged
  aggregate. These tests do not run Lean.
* The [inspection comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_inspections.py)
  matched all 256 ten-entry rows against separate oriented enumeration
  at points 1 through 21 and the last three points, a total of
  624,600 determinants. It compared the affine test with the column
  selections, checked short progressions and the last 37 terms, and
  recomputed the four known parts and prefix lengths.
* The other grid checks covered all 65,536 masks, 131,070 signed
  words, 2,500 packed batches, 26,025 oriented visits per point
  at 1 through 28 and 22,284 large-mask visits per point at 2
  through 28. The default [packing comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_absolute.py)
  included 45,073 points for each degree one through six.
* The [successor comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  matched the four adjusted statements, four grid predictions and
  all eight halt predictions. It used the saved correction
  36,719,142,818,740. It did not repeat the full grid computation.
  The literal interpolation run through halt remains open.

### Pending coordinator verification for tranche 57

Use the pinned dependencies and one fresh build on bakkie with
`-M49152`. From the repository root the [full driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
runs with a fresh object directory.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Retain the two snapshots of all 495 inputs and the phase logs.
The six typed headlines have a 263-module closure, leaving 190
other modules. Require zero `sorry`, `admit` or `native_decide`
and only `propext`, `Classical.choice` and `Quot.sound` in the
axiom reports. Check the [combined audit](lean/HasseCoverAudit.lean),
all 29 kernel replay batches and the [executable](lean/HasseCoverChecks.lean)
with its 402-module closure. The executable compares each batch
with Python. The reductions in `HasseEdgeFixed` and the sixteen
groups of `HasseEdgeVisitChecks` still need kernel checking and timing.

At `12439531a` the [TeX source](preprints/hasse-vertex-cover-fpt/paper.tex)
has SHA-256
`cf83802fcbf37e22c9f756eb0cf32255a0f8f98260080053fb2870c682de729d`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check await bakkie.

## Tranche 56 first advance costs

**PARTIAL, UNVERIFIED.** The clean worktree on xanthe began at
`e040b94e536b`. Fetch and fast-forward confirmed that head.
There was no new coordinator receipt. No Lean invocation, build,
installation or PDF rendering ran on xanthe.

### Summing the determinant clock

Let $d>0$ be the matrix order, $W=w+1$ the signed width,
$b=\binom{d}{2}$ and $c=\binom{d}{3}$. The proposed
[det_formula](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetFormula.lean) computes
`Det.detTicks d w` without enumerating $d^d$ tuples. The original
machine still visits them all.

* At `21649e416` and `70cc269e1` the [single and pair charges](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetPositions.lean)
  separate work on one digit from visits to strictly earlier positions.
  The [digit sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetFees.lean) for one copy of each digit is
  $7b+14d$. Summing the filter pair cost over the entire digit square,
  including the diagonal, gives $27c+53b+20d$. The off-diagonal sign
  sum is $33c+(63+6w)b$.
* At `b821c65a5` the [original scans](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderFilter.lean)
  give these charges, including one push for each violation and the
  later drain. In the [full enumeration](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetWords.lean)
  a prescribed pair of digits at two positions occurs $d^{d-2}$
  times when $d\ge2$. At order one there are no pairs. Each low
  zero digit causes one refill. Summing these gives
  $\sum_{i=0}^{d-1}d^i$ borrowed digits, with one extra flag at wrap.
* The [rank bijection](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDeterminant.lean) now applies to
  integer terms and natural costs. Only $d!$ permutations reach the
  [product](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetCharges.lean). Every permutation reads records
  with the same sum of addresses. At `aa6d59612`, [swapping positions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDetPermutations.lean)
  pairs the two directions of the sign scan. Together they cost $d!$
  times the off-diagonal sum. Divide this total by two after multiplying.

### Writing both tables

[Separate](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWriteSplit.lean) the part that depends on the
chosen column, including the comparison at every record. It totals
6,306,236,496 across all choices. At `66809ac59` the [decoder costs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWriteDecode.lean)
use 28 searches for column offsets and 21 for row offsets. The remaining
work per target includes the whole ordinary table and one column of
right sides. The [quadratic identity](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWriteWidth.lean)
holds for this sum at all widths. Consequently three evaluations
determine it, with no fit assumption on the values in the words.

| Signed width $W$ | [Ordinary entries](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWriteEntries.lean) | Right sides | Common work per target |
| ---: | ---: | ---: | ---: |
| 1 | 3,422,202 | 1,096,242 | 1,164,539,376 |
| 2 | 3,627,834 | 1,473,633 | 1,165,263,351 |
| 3 | 3,839,514 | 1,878,408 | 1,166,020,758 |

The [writer sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWritePrice.lean) becomes
$2808288W^2+113202936W+201832840440$. At `077483eb1` the
[first unsigned advance](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeAdvance.lean) includes 336
order-168 determinants, one pair for each of 168 cells. If $T$
is the time for one determinant, the result is

$$B(w)=336T+2809296W^2+122695955W+201832881377.$$

Here $B(w)$ is `edgeAdvance w`, equal to `edgeFirst (w+1)` because
the latter takes the signed width. At `9fc3ac54f` the three
[price specializations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean) compare the
formula with the published bases, then reconstruct each base from
the unit part, first price and level increments. The following
digits identify the Python comparison values.

| Labels | Digits in $T$ | Digits in $B$ | First 12 of $B$ | Last 12 of $B$ |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1,034 | 1,036 | 845501762349 | 789286022009 |
| 5 | 1,034 | 1,037 | 252465473434 | 548771559889 |
| 6 | 1,035 | 1,037 | 636623595767 | 794645400393 |

### Tranche 56 checks on xanthe

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), the following checks used only
shell syntax validation, static source inspection and Python.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_grid_det.py
python3 -B check_edge_advance.py
python3 -B check_edge_parts.py
python3 -B check_grid_pairs.py
python3 -B check_grid_signs.py
python3 -B check_edge_masks.py
python3 -B check_writer_clock.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_successor_replay.py
python3 -B check_recursive_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check e040b94e536b
```

* The static screen covered 437 modules and both drivers, with
  zero forbidden proof tokens and 3,054 distinct axiom requests,
  including 989 public sample proofs. The 40 simulated driver tests
  passed. The bound checks covered 94 size bindings and fields,
  229 definitions and 11,316 nonzero coefficients.
* The [determinant comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_det.py) covered 64
  small tests and 24 literal tuple sums at orders one through six.
  The [writer comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_writer_clock.py) matched 1,262
  digit comparisons and 36 full producers. The [source comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_advance.py)
  at `307156672` checked all 49 searches, 84 batches of ordinary entries,
  three right-side sums and both formulas at nine widths. The driver
  tests reject swapped sample values and a one-tick error in either formula.
* The grid comparisons matched 131,070 signed words, 2,500 packed batches
  and 26,025 oriented minor visits per point at 1 through 28. The
  separate large-mask calculation matched 22,284 oriented visits per
  point at 2 through 28.
* The unit, recursive and successor comparisons use arithmetic shortcuts.
  The [absolute comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py) reproduced
  the four statements, four grid totals and eight halt predictions with
  the saved correction 36,719,142,818,740. It did not repeat the full
  bit-count calculation. Neither this comparison nor the sign proof
  supplies the absolute inspection sums in Lean. A literal interpolation
  through halt also remains open.

### Pending coordinator verification for tranche 56

On bakkie use pinned dependencies and one fresh build in the worktree.
The [full driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh) uses `-M49152`. From the repository root run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Retain both snapshots of all 478 inputs and the phase logs. The six
typed headlines have a 263-module closure, leaving 174 further modules.
Require zero `sorry`, `admit` or `native_decide` and only `propext`,
`Classical.choice` and `Quot.sound` in the axiom reports. Check the
[combined audit](lean/HasseCoverAudit.lean), all 28 kernel replay
batches and the [executable](lean/HasseCoverChecks.lean) with its
393-module closure. At `810035646` the audit checks the general
determinant and first advance identities and the three unsigned totals
by type. The executable compares 24 small tuple sums and supplies the
three full decimal determinant and advance costs for comparison with
Python. The reductions in the seven ordinary entry groups and the
address sums have yet to be timed or checked.

The [TeX source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`2beaf216e` has SHA-256
`a8012fb61b262b29e18fe6f0eecaa715772f4ebb93c5836f652d9fbd19f447bb`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check await the coordinator on bakkie.

## Tranche 55 system signs

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`3089a8c5de65`. Fetch and fast-forward left that head unchanged.
The handoff supplied no new bakkie log. No Lean command, build,
installation or PDF rendering ran on xanthe.

### The ordinary determinant in machine order

For one edge with $n-2$ isolates, $n\ge3$, write $m=n-3$ and
$G=n+60555265$. At each of the $G-1$ retained points let $D(t)$
be the ordinary system determinant used by the signed divider.
The proposed [strict sign theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePivots.lean)
says $D(t)>0$ at 2 and 4 and $D(t)<0$ at every other integer
$t\ge2$. Thus exactly $G-3$ roots incur the extra $384m(W+1)$
transitions at signed width $W$. This count concerns the successor
system. The zero tests in the grid inspect many other determinants.

At `ff031bc1b` the [sparse equations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeEquations.lean)
come from the original column and row equivalences. A convolution
row has one constant entry and two affine entries. A population
row has six affine entries. This gives $126\cdot3+42\cdot6=630$
entries, in powers of $z=t-5$. The [stored matrix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePivotData.lean)
must agree row by row with these equations after 156 row swaps
and 152 column swaps. Both permutations are even. The checks
also account for the simultaneous reindexing of the machine
table in `baseDet_eq`.

The [generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_pivots.py) at `646d95216`
chooses pivots to limit the number of new entries and removes
common integer and polynomial factors after each elimination.
Its output includes 1,238 nonzero [weights](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWeights.lean).
Lean need only check the resulting combinations of the original
rows. The [sparse multiplication](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSparse.lean)
adds contributions at coincident indices, including cancellations.

Write $A$ for the reordered matrix and $L$ for the lower triangular
weight matrix. For each row $i$ check zeros above its diagonal in
$L$ and below the diagonal in $U=LA$. The [paired pivot identity](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeTriangular.lean)
at `613e33b64` then reads

$$\prod_i L_{ii}U_{ii}=\det(L)\det(U)=\det(L)^2 D(t).$$

Test each pair at $z=-3,-2,-1$. For $z\ge0$, [check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePolynomials.lean)
a strictly signed constant coefficient and weakly signed higher
coefficients. The same computation proves that $\det L\ne0$ on
the required domain, so its square cannot change the sign.

| $t$ | Negative pairs | Sign of $D(t)$ | Extra per advance |
| ---: | ---: | :---: | ---: |
| 2 | 42 | $+$ | 0 |
| 3 | 41 | $-$ | $384(W+1)$ |
| 4 | 42 | $+$ | 0 |
| $\ge5$ | 43 | $-$ | $384(W+1)$ |

### The product and the numerical hypotheses

At `7ca4330d5` the [coefficient comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeFactors.lean)
also supplies the [tranche 54 product](#system-sign-cross-check-in-python)
on the integer domain $t\ge2$. Let $P$ be the product of the 77
factors there, with no initial minus sign. Form the two diagonal
products $u$ and $l$, projecting onto a single column before
multiplication when only $U_{ii}$ is needed. Every coefficient
of $u+lP$ must vanish. Cancellation gives $D(t)=-P(t)$.
The Python degrees of $l,u,P$ are 64, 176 and 112 respectively.

The expanded product $P$ has 113 nonnegative coefficients in $z$.
In Horner form $c+(t-5)g(t)$ the constant drops out of every
positive difference. The affine product rule then preserves
nonnegative differences at every integer $t\ge5$. This gives
[the original witness](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeDifferenceRow.lean)
`edge_system_signs : EdgeSystemSigns`, including all 169 requested
inequalities. The direct sign proof does not depend on this longer
coefficient calculation.

At `84062d40e` the six affected [numerical thresholds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean)
drop the system argument. At `3ba29cde9` the proposed
`edge_arithmetic_total` and `edge_family_budgets` take only $m$.
The symbolic thresholds retain the finite grid expression and
the unsigned root cost. The three-label numerical pair still needs
its absolute grid cost. The pairs at four, five and six labels each
need the absolute grid cost and first unsigned advance at their own
width. Evaluating the latter includes the writer sum and the time
to enumerate $168^{168}$ determinant tuples. Knowing the determinant
value does not evaluate this time. The separate negative counts
used for grid widening and a literal interpolation through halt
remain open.

### Tranche 55 checks on xanthe

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) the checks were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_edge_pivots.py
python3 -B check_edge_masks.py
python3 -B check_edge_parts.py
python3 -B check_grid_signs.py
python3 -B check_grid_pairs.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_recursive_clock.py
python3 -B check_successor_replay.py
python3 -B check_sign_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check 3089a8c5de65
```

* The static screen covers 425 modules and both drivers, with
  zero forbidden proof tokens and 3,022 distinct axiom requests
  including 975 public sample proofs. All 38 simulated driver tests
  passed after updating the expected executable message count
  from 34 to 35. The time-bound check covered 94 size bindings
  and fields, 229 definitions and 11,316 nonzero coefficients.
* The Python generator reproduced both data files, multiplied all
  168 polynomial rows and matched all 177 coefficients after
  clearing the lower product. It compared the 77 factors at
  172 points. The [independent elimination](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sign_clock.py)
  matched the degree-112 polynomial at 169 points and checked nine
  signed systems with 3,888 zero and 648 positive quotients.
  The regression test rejects a negated final upper pivot.
* The grid checks covered 22,284 larger oriented visits at each
  point from 2 through 28 and a separate 26,025-visit sweep at
  1 through 28. Packed arithmetic matched 131,070 signed words and
  2,500 batches. The writer increments matched at six widths.
  The unit, recursive and successor comparisons use arithmetic
  shortcuts. The [absolute comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  regenerated the revised statements, four grid totals and eight
  halt predictions using the saved correction of 36,719,142,818,740.
  It did not repeat the full inspection sum.

### Pending coordinator verification for tranche 55

On bakkie use pinned dependencies, a fresh private object directory
and one build per worktree. From the repository root the full
driver uses `-M49152`.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Retain both snapshots of all 465 inputs and the phase logs.
The six typed headlines have a 263-module closure with 162
further modules in the full audit. Require zero `sorry`, `admit`
or `native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` in the axiom reports. Check the combined audit,
all 27 kernel replay batches and the [executable](lean/HasseCoverChecks.lean)
with its 365-module closure. At `8d6efea7e` the executable also
checks all 168 pivot pairs, the four sign counts and rejection
of a missing diagonal weight and an altered sign. The cost and
success of the 14 groups of 12 kernel reductions, the polynomial
product check and the executable remain unverified.

The [TeX source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`5e6f73998` has SHA-256
`0593dfe8a2edfbbad0aec61a3610d0d3f8b4294f25bb48d09cb6025cf6a71ad1`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check are pending on bakkie.

## Tranche 54 grid retention

**PARTIAL, UNVERIFIED.** The xanthe worktree was clean at
`e470ad24a0f9`. Fetch and fast-forward left that head unchanged.
No Lean command, build, installation or PDF rendering ran on xanthe.
The handoff contained no new bakkie receipt.

### Removing the retention hypothesis

The statement of [`EdgePass`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSigns.lean)
is unchanged. For each equal-size selection with more than two columns,
it asks for zero-free visits at points 2 through 20 and a signed
difference row at 21. The proposed proof `edge_pass` takes no arguments.

* `3f99aeed1` expands [orders three through six](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeLaplace.lean)
  along the first row, stopping at a three-by-three formula.
* `aa32cb049` checks a [window of $d+1$ samples](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeCurves.lean)
  for each order-$d$ determinant $f$. Starting at $a=2$, require
  $f(a)\ne0$ at every point tried. If any $f(a)\Delta^j f(a)$ is negative for $0\le j\le d$, try
  the next point, stopping by 21. Affine entries give
  $\Delta^{d+1}f=0$. Each successful row [propagates](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorSigns.lean)
  to 21 and beyond, with a strictly signed head.
* `d36806a6c` splits the [1,024 column masks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeMasks.lean)
  into 256 reductions of four. Of these masks, 56 were covered
  previously and 176 select more than six columns, so no row
  set can match them. The other 792 give the counts below.

| Selected columns | Masks | Raw | Augmented row sets | Oriented visits including raw |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 120 | 2,400 | 1,800 | 9,600 |
| 4 | 210 | 3,150 | 1,260 | 9,450 |
| 5 | 252 | 1,512 | 252 | 3,024 |
| 6 | 210 | 210 | 0 | 210 |
| Total | 792 | 7,272 | 3,312 | 22,284 |

With $d$ selected columns each augmented row set gives $d+1$
choices of the last row. At `c73bc74bf` the [row permutation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeOrientations.lean)
relating each such order to increasing order is fixed across $t$.
Its sign multiplies the determinant and every difference, leaving
each product in the sign check unchanged. The 3,741 earlier visits
also supply sign rows at 21 by propagation from 5. Thus the source
now supplies `edge_sweep_signs` for all 26,025 visits. The counts
159,595 through 20 and 7,926 at 21 remain assumptions for grid
widening. Sorting cannot by itself justify a signed inspection cost.

`844753243` removes the hypothesis from the [filter and node list](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeNodes.lean),
the [shared charge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeShared.lean),
`EdgePrices` and the four prediction theorems. The separate rejection
of point 1 still applies. At `3078b086a`, `Reader.mem_retained_two`
gives $2\le t\le n+60555265$ for every actual input whose greedy core
has size two. The [three-label solve](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeUnit.lean)
uses explicit bounds $2\le t\le60555268$, covering 60,555,267
points. The combined audit now checks the types of `edge_pass` and
`Reader.edge_nodes` without any certificate parameter.

### System sign cross-check in Python

`4e9111dd5` adds a second [calculation of the ordinary determinant](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sign_clock.py).
For zero-based rows $i=0,\ldots,5$ put $x_i=(i+1)t+[i=2]$ and
$y_i=(i+1)^2t+[i=4]$. Write $V(z)=\prod_i z_i\prod_{i<j}(z_j-z_i)$.
In the Python machine order the proposed identity is

$$
D(t)=-V(x)V(y)\prod_{i<j}(x_i y_j-x_j y_i)
\prod_{i<j<k}\big((x_i-x_k)(y_j-y_k)-(x_j-x_k)(y_i-y_k)\big).
$$

The matrix has order 168 with affine entries. The product has
42 linear and 35 quadratic factors, hence degree at most 112.
The Python check evaluates the product at all 169 integers from
5 through 173 and compares it with the forward differences from
exact elimination. Agreement at these points determines the
polynomial in the model. Every factor has a strictly positive
first difference and a nonnegative second difference at 2.
Only three have negative heads there.

| Augmented rows | $t=2$ | $t=3$ | $t=4$ | $t=5$ |
| --- | ---: | ---: | ---: | ---: |
| 2, 3, 4 | −9 | −7 | −1 | 9 |
| 2, 3, 5 | −16 | −6 | 16 | 50 |
| 2, 4, 5 | −3 | 13 | 41 | 81 |

This accounts for the two positive values at 2 and 4 and the
negative sign at 3 and from 5 onward. The factorization is a
Python result. [`EdgeSystemSigns`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSystem.lean)
still needs a Lean proof. The three first advance costs, the
[absolute grid totals](#removing-the-recursive-price-hypothesis-at-three-labels)
including all oriented inspections and a literal interpolation
run through halt remain open.

### Tranche 54 checks on xanthe

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/) the checks were

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_edge_masks.py
python3 -B check_grid_signs.py
python3 -B check_edge_parts.py
python3 -B check_grid_pairs.py
python3 -B check_sign_clock.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_recursive_clock.py
python3 -B check_successor_replay.py
python3 -B check_successor_clock.py --absolute
git diff --check e470ad24a0f9
```

* The static screen covered 416 modules and both drivers, with
  zero forbidden proof tokens and 2,998 distinct axiom requests
  including 970 public sample proofs. All 37 simulated driver tests
  passed. The time-bound check covered 94 size bindings and fields,
  229 definitions and 11,316 nonzero coefficients.
* [Rational elimination and forward differences](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_masks.py)
  on 10,584 sorted determinants matched cofactor expansion in all
  22,284 orientations at each point from 2 through 28. Of the
  oriented visits, 20,636 passed at 2 and six first passed at 21.
  The separate 26,025-visit sweep found five zeros at 1 and none
  at the other 27 points. The packed arithmetic comparison covered
  131,070 signed words and 2,500 batches.
* The system check matched 169 differences of degree-112 data,
  nine signed systems, 3,888 zero and 648 positive quotients.
  The smaller checks covered both sets of small minors, 168 writer
  increments and three unsigned levels at six widths. The unit,
  recursive and successor checks use arithmetic shortcuts for some
  operations. The [absolute comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  regenerated all four revised statements and matched the four grid
  and eight halt predictions using the saved correction of
  36,719,142,818,740. It did not repeat the full inspection sum.

### Pending coordinator verification for tranche 54

On bakkie the full check requires a fresh private object directory,
pinned dependencies and one build per worktree. From the repository
root, with a new `$work/objects` path, the driver uses `-M49152`.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Retain both snapshots of all 455 inputs and the phase logs.
The six typed headlines have a 263-module closure with 153
further modules in the full audit. Require zero `sorry`, `admit`
or `native_decide` and only `propext`, `Classical.choice` and
`Quot.sound` in the axiom reports. Check the combined audit,
all 26 kernel replay batches and the [executable](lean/HasseCoverChecks.lean)
with its 360-module closure. The executable now checks both
the 56 small and 792 large column selections. Its output and
the cost and success of the separate `decide +kernel` reductions
are unverified.

The [TeX source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`e61632b14` has SHA-256
`c5b54c609396939bacfcae431e01818668abdfff21acfb13ff6124a9630816a6`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check are pending on bakkie.

## Tranche 53 small minors and level costs

**PARTIAL, UNVERIFIED.** The worktree on xanthe was clean at
`5e5702d2b0ad`. Fetch and fast-forward left it there. The handoff
supplied no new verification log. No Lean command, build, installation
or PDF rendering ran on xanthe.

### What the smaller determinants settle in source

* `03b919d11` excludes [point one](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReject.lean)
  at every width. Select column zero and row 2, then append row 3
  and the column of ones. The two rows are both $(4,1)$. This
  witness alone suffices, regardless of the number of other failures.
  The negative counts used for [widening](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSigns.lean)
  no longer enter any of the eight absolute thresholds.
* `54e34fb4c` treats all 153 oriented visits of the six-by-two
  system. At each $t\ge2$ the [minor test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeNonsingular.lean)
  gives nonsingularity over the rationals. Casting the integer
  determinant and permuting the rows gives $D(t)\ne0$ in machine
  order. In particular the order-zero inequality $D(5)\le0$ now
  implies $D(5)<0$. The inequality itself remains open.
* `f68bcdb18` applies the [same calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeMinors.lean)
  to all [56 selections](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSelections.lean)
  of up to two columns from ten, with 64 row masks each. Each
  determinant has order $d\le3$. The check tests nonvanishing at
  2, 3 and 4 and a signed difference row through order $d$ at 5.
  Affine entries make the next difference vanish. The free row
  stays last. The empty selection contributes six visits, the ten
  singletons contribute 360 and the 45 pairs contribute 3,375.
  These 3,741 visits concern retention only. The absolute inspection
  cost still includes all 26,025 visits per point.

### Cost of advancing at a fixed width

Let $m=n-3$, let $W$ be the signed pair width and set $w=W-1$.
`a463168d1` reindexes both reverse [writer traversals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWriter.lean).
Only the substituted column changes with the level. Its 21 offsets
of degree below six each give six convolution equations. Each of
the 126 changed rows costs an extra $9W+11$. Preparing the divisor
adds one more such charge in each of the 168 cells.

`22b9f6a74` evaluates [sweep control](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeBankPrice.lean)
at 3,623 steps, including rejected offsets. The first unsigned
advance $B(w)$ and the [sum over levels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeLevels.lean)
then take the following form.

$$B(w)=F(w)+336T(w)+1008W^2+9493019W+40937,$$
$$\operatorname{edgeWork}(w,m)=mB(w)+\binom{m}{2}(192024W+234696).$$

Here $F$ sums the 168 initial writer costs and $T$ is one
order-168 determinant duration. The loop exit is already in the
unit price. A negative system determinant adds $384m(W+1)$ separately.
The calculation of $T$ in Python counts classes of tuples. Direct
expansion in Lean would visit $168^{168}$ tuples.

### Remaining numerical assumptions

All [four pairs of predictions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean)
still need `EdgePass` and the corresponding grid total in the
[tranche 52 table](#removing-the-recursive-price-hypothesis-at-three-labels).
For the 22,284 remaining visits per point, `EdgePass` asks for
zero-free rounds from 2 through 20 and sign rows at 21. Equal-size
selections here use three through six columns. At three labels
these are the only grid and recursive obligations. At four, five
and six labels the additional requirements are the value of $B$
at each respective width and one [shared sign check](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSystem.lean)
for $D(2),D(4)\ge0$, $D(3)<0$ and $\Delta^jD(5)\le0$ for
$0\le j\le168$. A literal interpolation run through halt remains open.

### Tranche 53 source and arithmetic checks

Run from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/).

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_edge_parts.py
python3 -B check_grid_signs.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_recursive_clock.py
python3 -B check_successor_replay.py
python3 -B check_sign_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check 5e5702d2b0ad
```

* The static screen covered 412 report modules and both drivers.
  It found no forbidden proof tokens and counted 2,987 distinct
  axiom requests, including 970 public sample proofs. All 36
  simulated driver tests passed. The time-bound checks covered
  94 size fields, 229 definitions and 11,316 coefficients.
* The [independent comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_parts.py)
  matched both sets of oriented visits at points 1 through 9, with
  five zeros only at point 1. It checked the difference rows at 5,
  all 168 writer increments and levels 0 through 2 at widths 3,
  4, 5 and the three original successor widths. The [full grid sign
  check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_signs.py) compared 28 points.
  Six sign rows failed at 20 and all passed at 21. There were
  159,595 negative visits through 20 and 7,926 at 21.
* Python matched the unit clock at four original widths, nine
  short unit runs, eleven recursive trials and six successor frames.
  The system check covered 169 differences and nine systems.
  Some comparisons use arithmetic formulas for determinants and
  division. The [absolute check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  regenerated the four conditional statements and matched all four
  grid and eight halt predictions using the saved grid correction
  of 36,719,142,818,740. It did not rerun the full inspection sum.

### Pending coordinator verification for tranche 53

On bakkie, use one fresh build per worktree, pinned dependencies and
a private `$work` directory with no existing `objects` child.
From the repository root the full driver uses `-M49152`.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep both snapshots of all 450 inputs and the phase logs. The six
typed headlines use 263 modules, with 149 further modules in the
full audit. Require zero `sorry`, `admit` or `native_decide` and
only `propext`, `Classical.choice` and `Quot.sound` in the axiom
reports. Check the combined audit, all 26 kernel replay batches
and the executable with its 357-module dependency closure.
`193425f84` adds an [executable check](lean/HasseCoverChecks.lean)
of all 56 selections and the 3,623-step control. Its output and
the separate `decide +kernel` reductions are pending.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`5d14b7c5c` has SHA-256
`db8f68686cc05aa03180f274159a3b06cd8fc458fa804100bd6663ec61346907`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check are pending on bakkie.

## Tranche 52 one-edge recursive prices

**PARTIAL, UNVERIFIED.** The clean worktree on xanthe started at
`e6069e3457d8`. Fetch and fast-forward left that head unchanged. The
handoff contained no bakkie failure log. No Lean command, build,
installation or PDF rendering ran on xanthe.

### Removing the recursive price hypothesis at three labels

For $m=n-3\ge0$, `2df6a580f` derives the [census](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeController.lean)
$(1,1,m+1,0,\ldots,0)$ from the controller's digit scans. At $m=0$,
`1c0474153` gives a closed [calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeUnit.lean)
of the full root time $U(W)=5688W^2+206049W+839536$ at the original
pair width $W$. The proposed `edge_root_three` holds at every point.
Given membership in the retained list, `edge_unit_flow` specializes
the run from the counted root to return of the numerator with the
original pending samples and prior output. Neither result assumes a
measured duration. This run covers one solve inside interpolation.

The [four pairs of cutoffs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean)
now have the following remaining numerical hypotheses. Each row
requires the same [grid sign and failure counts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSigns.lean)
and its own grid cost including inspections. The adaptive threshold
exceeds the paired threshold by eleven in each case.

| Labels | Advances | Grid cost still to certify | Additional hypotheses |
| ---: | ---: | ---: | --- |
| 3 | 0 | 710165170465262000532056530098754 | None |
| 4 | 1 | 710165205647893852300841982062874 | `EdgeSystemSigns` and `edgeWork (W-1) 1` |
| 5 | 2 | 710165240830526866069319012620044 | `EdgeSystemSigns` and `edgeWork (W-1) 2` |
| 6 | 3 | 710165276013161041837506810872637 | `EdgeSystemSigns` and `edgeWork (W-1) 3` |

### Why only one determinant sign remains

* `86156b453` and `aea19600d` compare the [child calls](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeChildren.lean)
  at all signed targets bounded above by one. After eight zero
  coordinates the [active coordinate](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRoute.lean)
  is $m+1$. Only its finish can differ from the unit run at the
  same width. The scalar child retains $(1,1)$ and each slot child
  subtracts a nonnegative offset.
* `77b1fffad` counts [accepted slots](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSurcharge.lean)
  in the level loop. Of 49 trials, 28 pass the degree test, and
  four of these pass both unit bounds. This gives 168 divisors and
  24 nonzero numerators. With a negative ordinary determinant the
  additional time per advance is $2(168+24)(W+1)=384(W+1)$.
* `c5c516a67` gives the [point identity](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRecurrence.lean)
  for every $m,t$, without a sign or retention hypothesis. Its
  unsigned part adds `edgeWork (W-1) m` to the unit recurrence.
  This charges the level loop once, removes its already counted exit
  and adds $m(11(W-1)+25)$ for preparation and release. The sign
  term is zero or $384m(W+1)$.
* `a861cbc7e` adds the other three closed evaluations of the unit
  part and [reduces the sign test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSystem.lean)
  to the order-168 ordinary determinant $D$ in machine order.
  It suffices that $D(2),D(4)\ge0$, $D(3),D(5)<0$ and
  $\Delta^jD(5)\le0$ for $0\le j\le168$. Affine entries force the
  next difference to vanish. These conditions would make 2 and 4
  the only exceptions among the proposed nodes. Each remaining
  unsigned equality compares `edgeWork` with the recorded base less
  $U(W)$.

### Tranche 52 source checks and numerical comparisons

Run from the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/).

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_recursive_clock.py
python3 -B check_successor_replay.py
python3 -B check_sign_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check
```

* The static plan covers 405 report modules and both drivers, with
  2,973 distinct axiom requests including 964 public sample proofs.
  The source screen found no forbidden proof tokens. All 35 simulated
  driver tests passed. No kernel, axiom output or executable log was
  produced.
* `1d3118585` checks the [unit profile](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py)
  against 2,538 individual visits. The four scalar prices have 732,
  733, 733 and 734 decimal digits. The [executable driver](lean/HasseCoverChecks.lean)
  now emits a row for each width and checks the census, order and
  support. Its actual output still needs comparison on bakkie.
* Python matched nine short-width unit runs, eleven recursive trials
  and six successor frames. The interpreters use arithmetic formulas
  for division and, where applicable, determinants. The [sign check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sign_clock.py)
  tested 169 differences, nine systems and three levels per system,
  with 648 positive and 3,888 zero quotients.
* The [absolute comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  regenerated all four statements and matched every digit of the
  four grid totals and eight predicted halt times. It reused the
  saved grid correction of 36,719,142,818,740. The full grid
  enumeration was not repeated.

### Pending coordinator verification for tranche 52

On bakkie, run one fresh build per worktree from the repository root
with pinned dependencies and a private `$work` directory without an
existing `objects` child. The driver uses `-M49152`.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep both snapshots of all 442 inputs and the phase logs. The six
typed headlines use 263 modules, leaving 142 more for the full audit.
Check the four original-width `decide +kernel` evaluations and the
slot counts in particular. Require zero `sorry`, `admit` or
`native_decide`, only `propext`, `Classical.choice` and `Quot.sound`
in the axiom reports, the combined audit, all 26 replay batches
and the executable checks with their 355-module dependency closure.
Even a clean build would leave the numerical hypotheses above and
the literal interpolation run through halt open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`dba02acd5` has SHA-256
`25b620f01970547d6ca9141acbb25e871a55ebeb730d9fdd5757ca02a1892be8`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
Rebuild and page check are pending on bakkie.

## Tranche 51 numerical fuel thresholds

**PARTIAL, UNVERIFIED.** The clean worktree on xanthe started at
`3967cf55cf88`. Fetch and fast-forward left that head unchanged.
The handoff identified no new build failure. The [tranche 47 receipt](#scope-of-the-tranche-47-receipt)
covers its default 40 modules only. This tranche ran no Lean command,
build, installation or PDF rendering on xanthe.

### Antichains at the original widths

The proposed [budget theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainClock.lean)
applies to any valid input whose greedy cover is empty, including the
one-bit input. For each program the TM2 output proposition holds
exactly when the fuel reaches the corresponding threshold and the
word encodes $n!$. The [numerical instances](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainNumbers.lean)
use ordinary `decide` on scalar expressions. None assumes a measured
time or a supplied interpolant.

| Labels | Paired threshold | Adaptive threshold | Count |
| ---: | ---: | ---: | ---: |
| 0 | 54806021878359603266699481585837885 | 168 | 1 |
| 1 | 3926494886515128319412354868614393986 | 388 | 1 |
| 2 | 49655135062785458132591290720731270409 | 994 | 2 |
| 3 | 307583769284207730852508862778102062520 | 2577 | 6 |
| 4 | 1285788187821335833685569005854817872153 | 6268 | 24 |
| 5 | 4185243396679993687190825725708431330298 | 13978 | 120 |

* `fd022ac8b`, `4c1c9de76` and `d94217f23` reduce the four row
  masks to two unit visits per point. All $G=n+49$ points pass. The
  [grid time](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroGridCost.lean)
  is $4n^3+688n^2+39572n+758147$.
* `988f72451` uses the [two-slot recurrence](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroSolver.lean)
  to show both operands of each point division are nonnegative.
  Write $C=8\cdot66283^3$ and $W=C(n+1)^3$. At point $t$ the charge
  including dispatch is $4W^2+76W+89+n(16W^2+166W+154)+(9W+15)t$.
  Summation uses just $G$ and $G(G+1)/2$.
* `01035fb6d` counts every failed comparison and the reads of the
  zero tally in the [cover scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroCover.lean).
  The one empty tuple gives a [total outside interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseZeroOutside.lean)
  of $(4n^5+5n^4+67n^3+84n^2+274n+314)/2$.
* `07432205c` combines the clocks and records the twelve thresholds.
  `50d1416fd` gives the [expanded identities](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAntichainPolynomial.lean).
  The paired time has leading term $20C^2n^8$. The point solves
  contribute $16C^2n^8$ and reconstruction contributes $4C^2n^8$.
  Both operands of the final division are negative exactly when
  $n\bmod 4$ is 1 or 2, adding $4(W+1)$. Subtracting this surcharge
  and doubling gives an integer polynomial of degree eight. The adaptive
  time doubled is $4n^5+5n^4+67n^3+90n^2+274n+336$.

### What the eight one-edge predictions still require

`8e7c49f55` and `f1c5e07e5` propose a [sign certificate](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorSigns.lean)
for each tested orientation. An order-$d$ determinant $f$ of affine
entries has zero difference of order $d+1$. A nonzero head $f(21)$
and $f(21)\Delta^j f(21)\ge0$ for $0\le j\le d$ suffice to fix
the sign from point 21 on. The [finite obligations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSigns.lean)
also specify the initial failure and negative counts.

The [Python check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_signs.py) evaluated all 26,025
visits at each of the first 28 points. Six rows fail the criterion
at 20 and every row passes at 21. All five zeros occur at 1. The
two vanishing minors in the sorted-column calculation have two and
three choices of appended row respectively. There are 159,595 negative
visits through point 20 and 7,926 at 21. On $G=n+60555265$ points this
gives $7926G+1075$ negatives under the certificate. The increases in
width cost eleven transitions per negative. The comparison with the
grouped model also checks the new endpoint separately.

| Labels | Widening | New point inspections |
| --- | ---: | ---: |
| 3 to 4 | 5279571607673 | 5279579042494 |
| 4 to 5 | 5279571694859 | 5279579108930 |
| 5 to 6 | 5279571782045 | 5279579217827 |

`d5ef05be5` transfers the zero counts to the [actual word tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeNodes.lean).
The nodes would be $2,\ldots,G$, with $k=G-1$ and sum $k(k+3)/2$.
`183b06922` eliminates this list from the [common charges](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeShared.lean)
for setup, cleanup, width, sample traffic and reconstruction.
`808607f79` uses digit scans, partial tallies and the four trial
words to compute the [controller costs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeController.lean)
4810, 9323, 18074 and 34024 for the paired machine.

`6f47843f5` and `b7c5c922a` give a [pointwise reduction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReduction.lean)
and [conditional numerical statements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePredictions.lean)
for $n=3,4,5,6$. The paired thresholds have 745, 1044, 1045 and
1046 digits respectively. The adaptive thresholds add eleven.
To instantiate each statement one must still establish all three
fields of `EdgePrices` in Lean.

1. Prove the shared sign rows and initial counts in `EdgeSigns`.
2. Evaluate the absolute grid charge with the compact inspection sum.
   The increment formula still requires a starting sum and its
   endpoint charges.
3. Prove the specified recursive base price $b$ at 2 and 4 and the
   price $b+384(n-3)(W+1)$ at every other retained point, with $W$
   the pair width. This extra charge is zero when $n=3$.

The [saved predictions](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json) remain model
results. This pass reused the saved correction of 36,719,142,818,740.
It did not repeat the large packed grid evaluation.

### Checks run on xanthe

`c2702333c` addresses a warning risk on the pinned toolchain.
[PR 291](VERIFY-291.md#L779) and [PR 296](VERIFY-296.md#L287)
record deprecations of the older conditional lemmas. The full driver
treats warnings as errors. A file-by-file comparison against the parent
of this commit confirmed exactly 259 renames across 81 sources,
covering `if_pos`, `if_neg`, `dif_pos`, `dif_neg` and `if_false`.
There was no other change in that commit.

The following checks passed in the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_empty_clock.py
python3 -B check_flow.py
python3 -B check_segments.py
python3 -B check_outside_clock.py
python3 -B check_grid_minors.py
python3 -B check_grid.py
python3 -B check_grid_growth.py
python3 -B check_grid_signs.py
python3 -B check_successor_clock.py --absolute
git diff --check
```

* All 34 simulated driver tests passed. The static plan covers
  399 report modules and both drivers, with 2,954 distinct axiom
  requests including 945 public sample proofs. The source screen
  found no forbidden proof tokens. There are no new Lean logs.
* `4d2be0abb` adds the [antichain checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_empty_clock.py).
  Python matched 33 decompositions, all nine coefficients of the
  doubled degree-eight polynomial and 25 eighth differences.
  It checked both identities at 0 through 32 and at 1,000,000
  through 1,000,003. For the first six sizes it compared all
  309 short-width Boolean assemblies to integer arithmetic and
  convolution, reconstructed the unit coefficient, supplied it at
  the paired call boundary, and ran the adaptive program through
  halt and one tick short. The [Lean driver](lean/HasseCoverChecks.lean)
  still needs to compare ten pairs of scalar and unsimplified clocks.
* The outside comparison matched 32 posets and 36 proper-core
  calls per controller. The [absolute calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
  matched every digit of all four grid and eight halt predictions
  and regenerated the four conditional statements with their
  component prices. `7ecd0277e` also compares the scale construction,
  the two zero multiplicities and the decomposition into root and
  common charges. No full paired interpolation ran through halt.

### Pending coordinator verification for tranche 51

On bakkie, use the pinned dependencies, a private work directory
without an existing `objects` child and one fresh build per worktree.
The driver uses `-M49152`. Run once from the repository root.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the two snapshots of all 436 inputs and all phase logs. The
six typed headline statements depend on 263 modules. Another 136
modules complete the set. Require zero proof holes or forbidden
tokens, the combined audit, only `propext`, `Classical.choice` and
`Quot.sound` in axiom reports, all 25 kernel replay batches and
the executable checks with their 355-module closure. Even a clean
build would leave the hypotheses of the one-edge statements open.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`52680e19c` has SHA-256
`fba8e2bf40a135ba52da2276729ef36e0e32e7750819f3737c6f8d24391d15f4`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
The coordinator rebuild and page check are pending.

## Tranche 50 time outside interpolation

**PARTIAL, UNVERIFIED.** The clean PR worktree on xanthe started at
`badb664c43e8`. Fetch and fast-forward left that head unchanged.
The handoff reported no new Lean failure to fix. The
[tranche 47 receipt](#scope-of-the-tranche-47-receipt) covers only
the default check at that revision. No Lean command, build, installation
or PDF rendering ran on xanthe.

### Proposed least fuel budgets

For an input $I$, let $J$ be the valid indices in the $h^h$ trials of
the greedy core of size $h$. Write $q=|J|$ and $O$ for
[`Segment.outsideTicks I`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOutsideClock.lean).
Let $P_j$ be the time of the original interpolation on trial $j$,
and let $U=3(n^2+1)+8$. The proposed transition counts are

$$
\begin{aligned}
T_{\rm paired} &= O + \sum_{j\in J} P_j,\\
T_{\rm adaptive} &=
\begin{cases}
O+qU & h=0,\\
O+q(U+3n+4) & 0<h=n,\\
T_{\rm paired}+q(3h+5) & 0<h<n.
\end{cases}
\end{aligned}
$$

[`Segment.paired_budget`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseHaltClock.lean)
and [`Segment.adaptive_budget`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAdaptiveClock.lean)
state that the corresponding TM2 output proposition holds exactly
when the fuel reaches this threshold and the word encodes the count.
The inputs to these formulas contain no trace, fuel bound, cuts or
subtotals. The proofs use existing correctness results to identify
the final stores. On proper cores `Segment.outside_eq` separately
identifies $O$ with the sum of distances from the automatic replay,
including the last distance to halt. Arithmetic evaluation can still
be prohibitively expensive.

* `b3aae9fa5` charges the two [unary seeks and table query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreOracle.lean)
  at their actual addresses. `ad8ba95e0` carries an exact run and its
  prior upper bound together through the nested [cover scans](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoverFlow.lean).
  The intermediate-label test stops its second query when the first
  answer is false. The cost of marking an edge uses the current counts.
* `710e0ec1a` times the three [census passes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusFlow.lean).
  An overwrite discards its previous hit. The backward pass reverses
  the word and swaps the query arguments. The increment uses the
  unary prefix of the partial tally for the preceding labels.
* `786ac1572` and `0278250f7` give an [order sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderClock.lean).
  It includes setup, loop exits, every pair comparison, the drain of
  every violation, each decrement including wraparound, and cleanup.
  `Loop.ordersTicks_add` isolates any additional price on accepted
  trials. It keeps all work on rejected trials in the base sum.
* `4bf8ce5d7` combines the surrounding $9n^2+9n+27$ transitions with
  the order sum. The [factorial and addition charge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWeightClock.lean)
  depends only on $n,h$. The loop is affine in each population and
  the populations sum to $n$. This remains true for different return
  words and incoming accumulators. `039d22580` attaches the arithmetic
  prices for nonempty cores and includes both adaptive shortcuts.
* `7e54376b2` and `d0193013b` extend the original program's formula
  to $h=0$. The [two-slot computation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyClock.lean)
  pays for assembly, division with the actual signs, and moving the
  word at each retained point. The adaptive program tests for an
  empty core first, including at $n=0$.
* `7bee1688f` specializes to [one edge with any positive number of isolated labels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeClock.lean).
  In the proposed proof the selected labels are $[0,1]$ and the only
  successful trial is index 1. The unknown numerical term in each
  original time is then $P_1$, with an extra 11 steps for the adaptive
  machine. The general reduction does not evaluate that term.

### Independent checks on xanthe

`6e3b4b0b3` introduces the [Python arithmetic calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_outside_clock.py).
It uses label comparisons, counts, digits and partial tallies to price
each segment. The separate interpreter parses the Flow programs.
For proper cores the interpreter replaces each interpolation with a
convolution return. This compares the outside transitions only.
`41d182783` makes the four one-edge comparisons directly printable.

| Labels | To first call | Return to halt | Paired outside | Adaptive outside |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2,154 | 2,656 | 4,810 | 4,821 |
| 4 | 3,426 | 5,897 | 9,323 | 9,334 |
| 5 | 5,424 | 12,650 | 18,074 | 18,085 |
| 6 | 8,463 | 25,561 | 34,024 | 34,035 |

The first two distances are for the paired controller. The adaptive
probe precedes the call. The comparison covered all 24 strict labelled
posets through three labels and eight larger inputs. Across 24 proper
cores it matched each trial entry, all 36 interpolation boundaries per
controller and the final distances. On eight other inputs it checked
the output stacks at literal adaptive halt and failure one tick short.

The following checks passed from the report directory.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check_flow.py
python3 -B check_segments.py
python3 -B check_outside_clock.py
python3 -B check_successor_clock.py --absolute
git diff --check
```

All 33 simulated driver tests passed. The [absolute calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
now substitutes the independent outside sum after comparing it to the
observed distances. It reproduced all four grid and eight halt predictions
using the saved grid correction. This pass did not recompute the large
grid correction. The [concrete numerical obligations](#tranche-49-arithmetic-timing-for-repeated-types)
for grid packing, signs and the complete totals remain open. The
proper-core lower bound exceeds $2^{2422}$ transitions. No literal
interpolation was run through halt.

### Pending coordinator verification for tranche 50

The static plan covers 384 report modules and both drivers, with 2,906
distinct axiom requests including 914 public sample proofs. Static
screening found no forbidden proof tokens. There is no new elaboration,
kernel replay or axiom result. The [executable driver](lean/HasseCoverChecks.lean)
now compares the outside sum with the seven existing segmented schedules,
the four one-edge totals above and the adaptive shortcut times with
literal halts.

On bakkie use pinned dependencies, one build per worktree, and a private
work directory with no existing `objects` child. From the repository
root run the full check once. `5700668d5` sets `-M49152` for Lean in
both the scoped and full paths and checks the full command in the
simulated driver.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep both snapshots of the 419 inputs and all logs. Require a fresh
build of the 263 modules behind the six typed headline statements and
the remaining 121 modules, zero forbidden tokens or proof holes, the
combined audit, axiom reports using at most `propext`, `Classical.choice`
and `Quot.sound`, all 24 kernel replay batches and the executable checks
with their 347-module closure. Do not extend the tranche 47 receipt
to any of these changes.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`f11c254a5` has SHA-256
`b023688cf4c89d47037389618beab31c2933cb79ac76bf44ef258998721066b0`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
The coordinator rebuild and layout check are pending.

## Tranche 49 arithmetic timing for repeated types

**PARTIAL, UNVERIFIED.** On xanthe the clean PR worktree started at
`69e9ae658319`. Fetch and fast-forward left that revision unchanged.
No Lean command, build, installation or PDF rendering ran on xanthe.
The [tranche 47 receipt](#scope-of-the-tranche-47-receipt) covers
neither this pass nor tranche 48.

### Time inside an interpolation call

[`Segment.rootFlow_arithmetic`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseArithmeticClock.lean)
proposes an exact trace for each retained point of a valid nonempty
order with arbitrary pending samples and prior records. The duration
takes the core size $h$, label count $n$, point $t$ and ordered census.
[`Segment.arithmetic_times`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseArithmeticClock.lean)
lifts it to both proper-core halt times. If $0<h<n$, there are $q$
compatible orders, and $O$ counts the outside transitions in the
[automatic schedule](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAutomaticReplay.lean), the proposed times are

$$
\begin{aligned}
T_{\rm paired}
 &= O + \sum_{d}\sum_{t\ {\rm retained}} R(h,n,t,c_d)
      + q\bigl(g(h,n)+F(h,n)+J(h,n)\bigr),\\
T_{\rm adaptive} &= T_{\rm paired}+q(3h+5).
\end{aligned}
$$

Here $c_d$ is the census of order $d$. The shared costs are the grid,
record handling outside recursion and reconstruction, respectively.
For a census with no entry above one, the inner sum uses one duration
multiplied by the retained count. The arithmetic clock can still be
expensive. In particular, its ordinary determinant uses the full
tuple expansion. The clock does not change the production algorithm.

* `9b861f124` counts the [paired traversal](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedBuild.lean),
  [offset rank](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetRank.lean), replacement marker and
  [writes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordBuild.lean) including both live suffixes.
  `2d1639062` counts address decoding, digit comparisons, old-bank
  reads and dot products at shifted offsets. `6ee77437b` gives
  [ordinary](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrdinaryRow.lean) and [scaled](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScaledRow.lean)
  costs for both equation branches. At width $W$ increasing the
  level by one adds $9W+11$ for a convolution right side and zero
  for a population right side.
* `3437c34a3` assembles [`SystemTables.writer_exact`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWriterClock.lean).
  For order $u$, let $f(j,i)$ charge the record at column $u-1-j$
  and row $u-1-i$. Measure the order once and then add
  $2u+2+\operatorname{visitTicks}(u,u,f)+u+1$.
  Each record includes both ordinary address reads and the ordinary
  word. The [dispatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmitPair.lean) computes a scaled right
  side only in the replacement column. No record charge depends on
  the returned word, the sample or the values in the prior bank.
* At a positive sample, every entry is strictly positive. The
  [support proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCellSupport.lean) uses nonnegativity
  of the other terms and induction on the total population in a
  distinguished replica. The cell at inactive offset $a$ and target
  $P$ is nonzero exactly when $a_j\le P_j$ for every inactive $j$.
  The test applies at every level, including zero.
* `123d4dae0` uses [`Clock.finish_arithmetic`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseArithmeticCell.lean)
  to remove the writer observation and the solved values from the
  frame duration. It preserves the simultaneous reindexing of the
  ordinary matrix, since changing just one enumeration can flip the
  determinant sign. For a negative ordinary determinant the division
  surcharge is $2(W+1)(u+s)$ per level, where $s$ counts feasible cells.
  `7802a7609` shares the [recursion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePriceRecurrence.lean)
  between the unit and general laws for closing a positive frame.

### Numerical reductions and their hypotheses

* `713ec0bc4` replaces padded [grid inspections](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridPairs.lean)
  by counts on integer magnitudes in `Segment.gridTicks_compact`.
  A zero costs two steps. An opposite pair of magnitude $x>0$ costs
  $b+2-v_2(x)$ at width $b+1$, including the endpoint $x=2^b$.
* `9df6bc837` gives [`Packing.inspections_eq`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridPacking.lean).
  For a block of $B$ consecutive positive values, expand the polynomial
  on the packed powers $\sum_{i<B}2^{wi}i^j$. The first field starts
  at bit zero. Disjoint $w$-bit fields preserve the sum of bit counts.
  After each block the difference of order $j$ increases by the old
  difference of order $j+1$, with the highest order fixed. The
  statement uses exact integers and assumes the normalized values
  fit their fields and the scaled values fit the inspection bound.
* `a204678a3` uses [forward differences](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDifferences.lean)
  again for [`SystemTables.baseDet_sign`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSignClock.lean).
  In matrix order $u$, every diagonal product has $u$ affine factors.
  Thus $\Delta^{u+1}D=0$ for the ordinary determinant $D$. If
  $\sigma D(t_0)>0$ and $\sigma\Delta^jD(t_0)\ge0$ for $0\le j\le u$,
  the sign stays fixed for $t\ge t_0$. The whole finish time is then
  constant for fixed frame inputs. The initial inequalities are
  hypotheses of the Lean statement.

The concrete grid still needs a proof of polynomial generation and
multiplicities, exceptional prefixes, field sizes, the valuation sums
and the aggregation of the 10,002 jobs. The integer identities do not
validate the Python or GMP implementation. The concrete determinant
certificate, the optimized numerical sums and the final decimal
predictions remain outside the Lean results. This pass reused the
saved correction from [tranche 48](#absolute-grid-calculation).

### Static and Python checks on xanthe

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), the following checks passed.

```bash
bash -n check.sh
python3 -B check-machine.py
python3 -B check_verify_phases.py
python3 -B check-time-bounds.py
python3 -B check-system-records.py
python3 -B check_row_clock.py
python3 -B check_writer_clock.py
python3 -B check_successor_replay.py
python3 -B check_recursive_clock.py
python3 -B check_grid_pairs.py
python3 -B check_grid_absolute.py
python3 -B check_sign_clock.py
python3 -B check_successor_clock.py --absolute
```

* The [row checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_row_clock.py) matched 698 ordinary
  entries and 234 right sides at widths one and five. The
  [writer checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_writer_clock.py) matched 1,262 digit
  comparisons, 2,412 paired records and 36 whole producers, checking
  times and final stacks. The record counts were 152 convolution
  hits, 1,162 convolution misses, 114 population hits and 984
  population misses. The cases include rejected tuples, no inactive
  letters, live suffixes and wrapped arithmetic.
* Six positive frames and eleven recursive runs matched the Python
  clocks. The interpreter uses separate arithmetic primitives and
  formulas for determinant and division time. The system checks
  covered 4,474 labelled posets through five labels. The time check
  analyzed 229 definitions and 50 polynomial differences.
* The [grid checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_pairs.py) matched 131,070 signed
  words, 2,500 packed batches and 52,472 visits at endpoint samples.
  They compared all 82 normalized jobs for $h=1$ and all 10,002 for
  $h=2$ over the final 17 points at $n=3$. The default packed check
  also matched 45,073 values for each degree from one to six.
* `0c7c6a323` adds a [sign comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_sign_clock.py)
  for the one-edge example. At $t_0=5$ the 168-column system gave
  169 differences with highest nonzero order 112. Extrapolation
  matched rational elimination at $2,3,4,5,174$ and the four grid
  endpoints for $n=3,4,5,6$. Direct coefficient calculations satisfied
  all three successor systems per point, with 3,888 zero and 648
  positive quotients in total. Using the saved correction reproduced
  all four grid predictions and all eight halt predictions.

### Pending coordinator verification for tranche 49

The static plan covers 376 report modules and both drivers, with
2,854 distinct axiom requests including 892 public sample proofs.
All 33 simulated driver tests passed. Neither step elaborates Lean.
The [executable driver](lean/HasseCoverChecks.lean) adds comparisons
for a whole writer, three finishes, eight recursive calls, a small
determinant difference row and six packed polynomial degrees.

On bakkie use pinned dependencies and a private work directory with
no existing `objects` child. Run from the repository root.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Retain both snapshots of 410 inputs and all logs. Require a fresh
build of the 262 modules behind the six typed headline statements
and the remaining 114 modules, zero forbidden tokens or proof holes,
the combined audit, axiom reports using at most `propext`,
`Classical.choice` and `Quot.sound`, all 24 kernel replay batches
and the executable checks with their 339-module closure. The default
40-module receipt cannot establish these results.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`e6c96da71` has SHA-256
`f28b9798af36b255e1f84578c1d6fb7f77d7b22b408e29b2514d053791842566`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged at
`fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
A coordinator rebuild is pending.

## Tranche 48 arithmetic grid and root clocks

**PARTIAL, UNVERIFIED.** On xanthe the clean worktree at
`be2717bac94b` was fetched and fast-forwarded to the coordinator's
PDF commit `ebce651159b1`. No Lean command, build, installation or PDF
rendering ran on xanthe. All new Lean statements await verification.

### Scope of the tranche 47 receipt

On 2026-12-26 the coordinator reported **VERIFIED PARTIAL** at
`be2717bac94b` on bakkie. The summary of `verify-20261226s/187.log`
gives exit code 0, 207 `#print axioms` lines, zero `sorryAx` and
zero errors for the default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh).
That receipt covers 40 modules. It excludes the full machine audit
and all tranche 48 changes.

### Which charges still need measurements

The proposed [Segment.mixed_times](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitClock.lean)
gives both durations through halt for every input with $0<h<n$.
The schedule and transitions outside interpolation still come from
the automatic observer. Each surviving order pays for the grid, the
fixed point-call charges, the recursive solves and reconstruction.
The adaptive machine adds $3h+5$ per surviving order.

* `2ffaf6da6`, `2f9ee1dde` and `b3e3110ab` give exact
  [multiplicity reads](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotRead.lean),
  [acceptance and power table costs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridLayout.lean)
  and a [closing dot product](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotLoop.lean) summed over
  the slots. Its inputs are the width, core size, column and current
  multiplicities. It needs no sample values.
* `efe3a623d` and `4d3df0a7d` price every tuple, including its
  [comparisons and failure pushes](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderFilter.lean),
  the borrow chain and the final wrap. Of the $m^m$ tuples, only
  permutations pay for the [product and sign](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDeterminant.lean).
  Their sum depends only on the order and width. At a grid point,
  [selection and cleanup](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorSweep.lean) run on every
  binary mask. Equal row and column counts trigger the
  [raw and augmented tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorBuild.lean).
* `14b74b652` uses the [written tables](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTableClock.lean)
  to price the two determinants, level multiplication and signed
  quotient. Reading a record as unsigned and encoding it again gives
  the original bits. Unique final stores then identify the two
  operand words even when some matrix entries wrapped. For a successor
  cell the [cutoff trial](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecursiveTrial.lean) now observes
  only `SystemTables.produce SystemTables.pairedFlow`.
* If the census entries are at most one, every positive frame closes
  its initial bank. The proposed `Clock.visit_unit` removes the store,
  sample matrix and observation limit. The observer may compute a
  single root duration for the order and multiply by the retained
  count. The machine still makes all its calls.

### Absolute grid calculation

At `079be524a` the proposed [grid formula](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFormula.lean)
splits the time as $g(h,n)=F(h,n)+I(h,n)$. The fixed charge $F$
counts size preparation, the two tables, the copy and final drain,
and a common cost per point. That cost counts all masks, table reads,
determinant runs and fixed parts of the zero tests. In $I$ each visit
contributes the number of set bits in its determinant word, plus two
for a zero word. One of these two steps pushes the failure flag and
the other drains it.

The proposed `gridTicks_succ` lifts the [sign extension result](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridDrains.lean)
to the full duration. At fixed $h$, increasing $n$ by one changes
the fixed part, adds $R=h+(h+1)^2$ set bits per negative visit at old
points, and adds the inspections at the single new point. The identity
uses addition on both sides to avoid truncated natural subtraction.

For $h=2,n=3$ there are 60,555,268 points and 26,025 determinant visits
per point. Five zero tests reject point 1. The other 60,555,267 points
pass. The [earlier interval](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid.py) already counts
opposite signs together. Its lower endpoint charges one bit for
each unpaired positive value on a nonconstant tail.

The [packed computation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_absolute.py) at
`8595a9b98` and `8d0a36849` removes common powers of two, combines
equal tasks and stores up to 4,096 successive values in disjoint
fields of a large integer. Past the leading-coefficient threshold
every derivative through the degree is positive. Forward differences
of the block stride are therefore nonnegative. The $j$th difference
at $t$ is bounded by the value $j$ blocks ahead, since the shift
operator is one plus the difference operator. The field width allows
for that lookahead. Each job compares its final block to direct
evaluation. The optional GMP path also checks for carry out of the
packed array.

The four-process run used the installed 64-bit system GMP library.
It completed **10,002 jobs** covering 605,673,787,482 distinct
polynomial and point pairs. With multiplicities the tails contributed
37,334,808,225,442 set bits on 615,665,406,702 visits. The correction
to the grid lower endpoint is **36,719,142,818,740**. Reading back
the checkpoint validated all records, their count bounds and the
digest of the records in index order. That digest is
`3661f6e6f3f23d169dc16ab64857e33aad1d1d86fff577b46f32047a8a607ede`.

The [decimal results](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json) concern the sole
comparison $0<1$ on labels $0,\ldots,n-1$. The last two columns show
the final 18 digits of the predicted halt times. All digits are in
the results file.

| Labels | Grid transitions | Halt digits | Paired suffix | Adaptive suffix |
|---:|---:|---:|---:|---:|
| 3 | 710,165,170,465,262,000,532,056,530,098,754 | 745 | `002917839846716792` | `002917839846716803` |
| 4 | 710,165,205,647,893,852,300,841,982,062,874 | 1,044 | `819263695787775723` | `819263695787775734` |
| 5 | 710,165,240,830,526,866,069,319,012,620,044 | 1,045 | `513590830789744308` | `513590830789744319` |
| 6 | 710,165,276,013,161,041,837,506,810,872,637 | 1,046 | `241995537956505976` | `241995537956505987` |

The [repeated-target model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py) uses the
same correction at the four sizes because it already incorporates
the grid increments. The [unit model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py)
also checks the first pair using $5688W^2+206049W+839536$ per root
at the original **pair** width $W$. The grid has a separate width
of 666,108,796 bits for $n=3$. All eight times are Python predictions.
A full run of the unmodified interpolation has not been observed.
The numerical reductions still need a formal connection to the
Lean sums, and analytic timing of the general system table writer
remains open.

### Reproduction and checks

From the [report directory](research/reports/2026-11-29-hasse-vertex-cover-fpt/), use a fresh private checkpoint
path or resume an existing one from the same job list. The default
arithmetic uses Python integers. The full calculation below also
uses the installed Linux `libgmp.so.10`. Omit `--gmp` for pure Python.
Only the `--full` command computes the large sum independently of the
recorded correction. A completed checkpoint rechecks the records
without recomputing the jobs.

```bash
set -e
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
python3 -B check-system-records.py
python3 -B check_grid_setup.py
python3 -B check_grid_det.py
python3 -B check_grid_minors.py
python3 -B check_grid.py
python3 -B check_grid_growth.py
python3 -B check_grid_absolute.py --gmp --full "$work/grid.txt" --processes 4
python3 -B check_dot_clock.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_successor_replay.py
python3 -B check_successor_clock.py --absolute
python3 -B check_bank_profile.py
python3 -B check_recursive_clock.py
```

Python checks passed for 20 table builds, 64 determinant simulations,
24 comparisons of grouped costs with explicit tuple sums, all 65,536
selection masks, 28 minor sweeps and 434 dot products. The packed
calculation agreed with direct counts over all 51,204 points at
$h=1,n=3$, both endpoint windows at $h=2,n=3$, and 45,073 points
for each degree from one through six. The short unit roots, six
positive frames and eleven recursive examples passed. The larger
frame examples use formulas for determinant and division time.
The polynomial scan checked 229 definitions and 50 differences.
The 33 verification-driver tests used simulated logs and processes.

### Pending coordinator verification for tranche 48

The static scan covered 367 report modules and both drivers. It
found 2,697 distinct axiom requests, including 759 public sample
proofs. On bakkie, use pinned dependencies and a private work directory
with no existing `objects` child. From the repository root run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the logs and both snapshots of 397 inputs. Require a fresh build
of the 262 modules supporting the six typed headline statements and
the other 105 modules, zero forbidden tokens, the combined audit,
axiom reports using at most `propext`, `Classical.choice` and
`Quot.sound`, all 23 kernel batches and executable checks with
their 330-module closure. The default check alone cannot verify this
tranche.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`c6610968b` updates the scope note. Its SHA-256 is
`db1d1407696dad5c0a97efdae3b94c10225f99ecd4ae0594042326e684f21a44`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is unchanged
from the coordinator's four-page tranche 47 build at `ebce651159b1`,
SHA-256 `fb7c15f1e789199f2fdf30e7313cf0f41df630d388d12274e65b7ac2b421798a`.
The tranche 48 PDF is pending a coordinator build.

## Tranche 47 recursive timing through the root

**PARTIAL, UNVERIFIED.** The clean worktree at `1e6abf2699d4` was
fast-forwarded to the coordinator's PDF commit `2bee7967e85e` after
fetching. No Lean command, build, installation or PDF rendering ran
on xanthe. All new Lean results below are proposed statements.

### Scope of the tranche 46 receipt

On 2026-12-26 the coordinator reported **VERIFIED PARTIAL** for the
default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh) at `1e6abf2699d4` on bakkie.
The summary of `verify-20261226r/187.log` gives exit code 0, 207
`#print axioms` lines, zero `sorryAx` and zero errors. These are the
coordinator's figures for 40 modules. The scope excludes the full
machine audit and all tranche 47 changes.

### What a recursive call costs

[Segment.rootFlow_exact](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootRecurrence.lean) starts
with the packed census and unit multiplicities, before any descent.
It specifies the numerator on `total`, restoration of the other
stacks and an exact transition count for every retained point of
every valid nonempty order. It allows arbitrary pending samples
and earlier output records. The formula requires no timings as
inputs. Write $W=w+1$ for the signed width and $M$ for the number
of slots.

* `4bbf794fa` counts [unary transfers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnaryFlow.lean),
  [slot saves and restores](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotFrames.lean) and
  [deposits](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScalarReturn.lean). Seeking past $i$
  entries of a list $m$ costs $2\sum_{j<i}m_j+5i+2$.
  The [return prefix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseExactLoop.lean) charges a child
  through its deposit and leaves the next handler to its caller.
* `aa565476f` distinguishes [the two loops](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDescentClock.lean).
  Let $V$ exclude entry and exit, and let $g$ be one for a root
  search and two for a suspended child. The empty alphabet costs
  $g+1+(3w+7)$. Every nonempty visit pays
  $g+(4w+10)+\mathrm{activeTicks}(w,x)+(4w+9)$, including restoration
  of its active coordinate $x$. For $x<0$ add $3W+2$. For $x=0$
  continue in the same mode on the smaller alphabet. For $x>0$
  add two scalar tag pushes, the scalar child, the initial bank
  and the positive finish. Only a root adds a final return-loop test.
  After its two pushes a child costs $V_{\rm child}+1+3+(4w+7)$.
  The [slot sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotClock.lean) includes the actual
  multiplicity prefix, each child, its restore and the last dispatch.
* `6494e68e3` charges [each offset](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseResumeOffsets.lean)
  the degree test, a rejection test and the decrement. Accepted
  offsets also pay a block and a wrap test. The
  [block](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFillClock.lean) shifts and restores the target,
  parks and recalls the tuple and visits all slots. The prefix sum
  telescopes across rejected offsets and includes the final zero
  tuple even when there are no inactive coordinates.
* `825fa9ecf` assembles [Clock.visit](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecursiveClock.lean)
  by induction on the number of types. If the active target is
  $\ell+1$, the scalar child has multiplicities $m$ and inactive
  target $A$. At each accepted offset $a$, slot $i$ calls
  $(m+e_i,A-a)$. Every such child has one fewer type. After
  initialization [pairedFinish_exact](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinishClock.lean)
  handles $\ell$ successor levels and the close. The total root
  charge is $16W+14+(1+V_{\rm root}+2)$. The wrapper moves the
  active word four times and changes the dimension twice.
  `oneRoot_recursive` compares this sum with the isolated run.
  `recursive_times` substitutes it into the paired and adaptive
  halt formulas on $0<h<n$.
* `76d1245f8` uses [ordinary signed functions](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseShiftSweep.lean)
  for shifted targets and relates them to finitely supported
  populations. The executable recurrence reconstructs old banks
  and partial outputs using the rational point and level evaluators.
  Only the assembler including both determinant flows at each
  successor cell and the dot product at each positive close are
  simulated locally. For a positive target of one the dot product
  remains and no successor assembly is charged.

### A trial with no supplied bound

The [cutoff argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseClockCutoff.lean) in `4bb1fc50f`
relates two natural numbers at limit $b$ when they are equal or
both exceed $b$. Addition and finite sums preserve this relation.
An unfinished local run contributes $b+1$ and the true charge
exceeds $b$. A completed run uses its actual duration and any
following sign charge. Induction only needs the bound on cells
that are reached, including inside nested shifted calls.

In `d9696e028`, [recursiveTrial_cutoff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecursiveTrial.lean)
states that a trial returns the exact duration $T$ of the original
standalone root if $T\le b$, and returns no result otherwise.
The trial rebuilds the target from the census and the perturbed
matrix from the sample entry formula. The large operand bound is
used in the proof only. The proposed `timedRoot_spec` identifies the
first successful budget among $1,2,4,\ldots$ and the result at that
budget. Each observation has its own limit. The observer's work,
including retries and reconstructing stores, is outside the machine
time being measured.

The proposed `timed_times` uses the sum of these results for every
surviving order. The paired duration is the outside time plus the
recursive sums and one shared charge per order. The adaptive
duration adds $3h+5$ per order. This is an executable decomposition.
It still requires the grid term and expensive local measurements.
It does not establish the observation-free formulas used for the
large Python predictions in tranche 46.

### Checks for tranche 47

The [new Python comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_recursive_clock.py) starts
before any child has run. It compares the time from the
[recurrence](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py) with the parsed stack
control, compares the answer with convolution and checks all final
nonempty stacks including suspended records. As in the
[positive frame interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_replay.py),
rational elimination supplies determinant values and formulas supply
the determinant and division times. These examples are small frames,
not complete runs on poset inputs. Targets are active coordinate first.

| Entry | $h$ | $W$ | Multiplicities | Point | Target | Answer | Steps |
|---|---:|---:|---|---:|---|---:|---:|
| Route | 1 | 12 | 2 | 2 | empty | 1 | 45 |
| Route | 1 | 12 | 2 | 2 | −1, 1 | 0 | 252 |
| Route | 1 | 12 | 2 | 2 | 0, 1 | 4 | 5,135 |
| Route | 1 | 12 | 2 | 2 | 2, 0 | 12 | 59,878 |
| Route | 1 | 12 | 2 | 2 | 1, 1, 1 | 192 | 64,833 |
| Route | 1 | 12 | 2 | 2 | 3, 1 | 320 | 120,495 |
| Route | 1 | 12 | 2 | 2 | 1, −1 | 0 | 8,804 |
| Route | 1 | 12 | 2 | 2 | 2, 2 | 480 | 92,767 |
| Wrapped root | 1 | 16 | 2 | 2 | 0, 2, 2 | 480 | 134,538 |
| Wrapped root | 1 | 20 | 1, 2 | 3 | 2, 1 | 15,750 | 589,710,508 |
| Wrapped root | 2 | 24 | 1, 2 | 2 | 1, 1, 2 | 176,496 | 2,412,717 |

All eleven comparisons agreed. For the first eight the
[Lean driver](lean/HasseCoverChecks.lean) requests direct execution,
checks answer and stacks, then compares the trial at zero, one step
short and the exact duration. These Lean checks are pending.

The system-record checks, 42 control comparisons, nine short roots,
six positive frames and 135 small recursion trees passed in Python.
The repeated-target predictions for three through six labels were
reproduced. The polynomial check covered 229 definitions and 50
differences with 11,316 nonzero coefficients. The 33 driver tests used
simulated processes and logs. Shell syntax and the static source scan
passed. Reproduce from the report directory with

```bash
set -e
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
python3 -B check-system-records.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_successor_replay.py
python3 -B check_successor_clock.py
python3 -B check_bank_profile.py
python3 -B check_recursive_clock.py
```

### Pending coordinator verification for tranche 47

The [static driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) counted 364 report
modules and both drivers, with 2,595 distinct axiom requests including
723 public sample proofs. These are source counts only. On bakkie
with pinned dependencies and a private work directory `work` without
an existing `objects` child, run from the repository root

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the logs and both snapshots of 391 inputs. Require a fresh
build of the 262 modules supporting the six typed headline statements
and the other 102 modules. Require zero forbidden tokens, the
[combined audit](lean/HasseCoverAudit.lean), axiom reports using at
most `propext`, `Classical.choice` and `Quot.sound`, all 23 kernel
batches and the executable checks with their 327-module closure.
The default check alone cannot verify this tranche.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `78a593c04` explains initialization on page two and the local
observations in the scope note. Its SHA-256 is
`df459fabcd8d02ab1ac8994d00793c456fc57325f1e25b46f4e530b7506d25cf`.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the
coordinator's four-page tranche 46 build at `2bee7967e85e` with SHA-256
`156a02de001370327b4f5eceadb49c3edd0c135cc00d5dd80f4edd0208bf9fed`.
A tranche 47 PDF rebuild is pending.

## Tranche 46 repeated targets and signed division

**PARTIAL, UNVERIFIED.** The clean worktree at `368337e3865b` was
fast-forwarded to the coordinator's PDF commit `ad56307140ba`.
No Lean command, build, installation or rendering ran on xanthe.
The conclusions below separate proposed Lean equalities, Python
calculations and the earlier verification receipt.

### Scope of the tranche 45 receipt

On 2026-12-26 the coordinator reported **VERIFIED PARTIAL** for
the default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh) on bakkie at `368337e3865b`.
The summary for `verify-20261226o/187.log` gives exit code 0,
207 `#print axioms` lines, zero `sorryAx` and zero errors.
Those 40 modules do not include the entire stack machine or the
new proofs. The coordinator's summary is the source of these figures.

### From the initial bank to the answer

The proposed [pairedFinish_exact](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFinishClock.lean)
in `263b4aa2b` applies to every reachable positive frame at a retained
sample of a valid nonempty order. The active target is $\ell+1$ and
the word width is $W=w+1$. At entry the scalar and all the initial
bank records have already been computed. At exit the answer is on
`total` and older banks survive. The statement imposes no unit
census restriction or additional timing hypothesis.

* `3d176ca7e` counts the [borrowed digits](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOdometer.lean)
  and [degree comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetSweep.lean).
  In base $M+1$ with $z$ low zero digits the decrement takes
  $(2M+6)z+3$ transitions plus one for wrap. This includes $r=0$.
  A tuple of degree $d$ and length $r$ takes
  $2(d+r)+2+3\min(d,M)+3+d+1$ for its degree test.
* `ee11c9835` sums the [actual body times](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBankSweep.lean)
  only at accepted offsets. A rejected candidate still pays the
  test, guard, decrement and loop control. The
  [discard traversal](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDiscardBank.lean) uses the same
  filter to skip exactly one bank, without a cost for the caller's suffix.
* `0f4bdbbea` tracks [descending slots](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSuccessorBlock.lean),
  [partial banks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSuccessorBank.lean) and
  [successive levels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLevelLoop.lean). The cell time
  depends on the current level, remaining counter, candidate index
  and slot. Write $u=M\binom{M+r}{r}$. For each accepted block
  there are $2M+2$ steps to copy the counter, $M+1$ slot tests
  and $4W+3$ steps to transfer each new word. Each level also pays
  $3uW+2$ for replacement, one increment and one successful test.
  The entire loop has one further exit test. Uniformly bounding
  the local times recovers the earlier upper bounds.
* `8de196c8f` and `d113df226` give the
  [signed quotient timing](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDivide.lean).
  For level $i+1$ and ordinary determinant $d$, the divisor is
  $(i+1)d$. The numerator is that divisor times the nonnegative
  cell value. Each negative operand adds $2(W+1)$ steps.
  Thus for $s$ nonzero cells in one ordered system the extra
  division charge is $2(W+1)(u+s)$ if $d<0$ and zero otherwise.
  `sum_cramerTicks` sums this rule. In the [final division](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActiveDivide.lean)
  both operands always use the nonnegative branch.

The new clock reconstructs each visit from the mathematical level
values, the initial store and the four indices. It runs the original
assembler including the two determinant flows in isolation at each
visit. It also runs the final dot product in isolation. The private
halt is excluded, and the operand budget supplies fuel. The proof
uses [the cutoff theorem](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowReplay.lean) to exclude
timeouts. The snapshot represents all 538 stacks. Even the stacks
containing suspended records are preserved. For $\ell=0$ the formula
reduces to the dot duration plus $32w+66$, the nonnegative closing
quotient and the [release](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCloseLevel.lean).

This decomposition still observes expensive local computations.
The general equality between the Python recurrence and the whole
recursive run, including descent and filling the initial bank, is open.

### One edge with repeated isolated labels

In `397f9f3d8` the [recursive model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py)
keeps the actual multiplicities and the [successor calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_clock.py)
charges every level. The latter prices rank computation from the
remaining odometer visits, includes the shorter final comparison in
unary division and distinguishes row and column strides. It charges
the ordinary records for every replacement. Only the selected column
uses the right sides. In a system of order $u$, each replacement
builds $u^2$ ordinary entries, recomputes $u$ right sides and runs
two determinants. Caching a subtotal does not reduce its multiplicity.

The census is $(1,1,n-2,0,\ldots,0)$ with eight trailing zeros.
Only the frame with two inactive coordinates can enter the successor
loop. Its $n-3$ levels have six slots and 28 accepted offsets.
At a positive sample every matrix coefficient in the product defining
$G$ is positive. A replicated coefficient is positive exactly when
both inactive offsets are at most one, by the zero convention and
the positive series expansion. This gives four blocks of six nonzero
values. With $u=168$ and $s=24$, the difference between the two
possible recursive times is $384(W+1)(n-3)$.

The sign depends on the row and column order. The model constructs
the matrix in the two compressed odometer orders. It evaluates the
ordinary determinant exactly at $t=2,3,4$, obtaining signs $+,-,+$.
To cover the rest, each entry is affine in $t$, so the determinant
has degree at most 168. From 169 exact rational determinants at
$t=5,\ldots,173$ the script computes the initial differences for
all orders $0,\ldots,168$. The zeroth is negative and every higher
one is nonpositive. In the Newton expansion each multiplier
$\binom{t-5}{i}$ is nonnegative at integers $t\ge5$, proving the
sign there in this calculation. The grid excludes only 1. The sum
over retained points is therefore $2m_++(G-3)m_-$ for grid size
$G$ and the two recursive charges $m_+,m_-$. The $n=3$ charges agree.

The following are **conditional Python predictions**. The grid
interval at three labels is translated using the
[grid increments](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_growth.py). Offsets 0 and 11
give the paired and adaptive times respectively.

| Labels | Successor levels per point | Grid size | Leading digits shared by both endpoints of each interval |
|---:|---:|---:|---:|
| 3 | 0 | 60,555,268 | 730 of 745 |
| 4 | 1 | 60,555,269 | 1,029 of 1,044 |
| 5 | 2 | 60,555,270 | 1,030 of 1,045 |
| 6 | 3 | 60,555,271 | 1,030 of 1,046 |

The intervals at three and four labels are contained in the earlier
[profile bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_bank_profile.py).
Their widths are both 76,259,757,020,644 transitions.
The only unresolved additive term in these predictions is the same
absolute grid time at three labels. It cancels in successive
differences. The script prints the full predicted changes and checks
that subtracting either pair of corresponding endpoints gives the
same value. A full-width measurement and a Lean proof of the predicted
halt times remain open.

### Checks for tranche 46

The [Python interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_successor_replay.py) reads the
Lean flow definitions for table construction, level control and
release. It computes the determinant values by rational elimination
and uses separate time formulas for determinant runs and division.
The remaining control runs on Boolean stacks. The following six
comparisons agreed on time, answer and final stacks including caller
suffixes. The two-slot examples exercise a negative ordinary
determinant and a two-coordinate traversal respectively.

| Slots | Inactive coordinates | Levels advanced | Width | Point | Ordinary determinant | Answer | Frame transitions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 12 | 2 | 4 | 24 | 4,851 |
| 1 | 1 | 1 | 12 | 2 | 4 | 96 | 55,759 |
| 1 | 1 | 2 | 12 | 2 | 4 | 320 | 107,143 |
| 1 | 0 | 2 | 16 | 2 | 1 | 32 | 34,524 |
| 2 | 1 | 1 | 20 | 3 | −108 | 15,750 | 589,651,241 |
| 2 | 2 | 1 | 40 | 2 | 12,288 | 145,440 | 1,088,194,349,591,670,970 |

The [Lean driver](lean/HasseCoverChecks.lean) in `5ffd8a0e2` and
`397f9f3d8` requires the first three times to agree with direct
execution and the proposed clock. It also tests sixteen variable
offset sweeps and six signed quotient cases. These Lean checks are
pending. The Python unit recurrence still matched 42 control cases
and nine short root runs. The system-record regressions passed.
The polynomial check covered 229 source definitions and 50
differences. The 33 driver tests passed using simulated processes
and logs. Shell syntax and the static forbidden-token scan passed.

Reproduce the non-build checks from the report directory with

```bash
set -e
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
python3 -B check-system-records.py
python3 -B check_unit_clock.py
python3 -B check_unit_replay.py
python3 -B check_successor_replay.py
python3 -B check_successor_clock.py
```

### Pending coordinator verification for tranche 46

The [static driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
found 356 report modules and both drivers, with 2,548 distinct axiom
requests including 679 public sample proofs. These are source
counts. On bakkie with pinned dependencies and a private work
directory `work` with no existing `objects` child, run from the root

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the logs and both snapshots of 382 inputs. The six typed
headline statements have a closure of 262 modules. Compile those
and the other 94 afresh. Require zero forbidden tokens,
the [combined audit](lean/HasseCoverAudit.lean), all axiom reports
using at most `propext`, `Classical.choice` and `Quot.sound`, all
23 kernel batches and the executable checks with their 318-module
closure. The default scoped check omits the new modules.
A full pass would still leave absolute grid timing, a proof of the
general analytic recursive clock and observation of the original
interpolation through halt as distinct tasks.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `3e2228555` records the unit-target case on page two and the
sign charge in the scope note. Its SHA-256 is
`17fa6321d6b118440a69dacfeb0ee5511413cc180cc9faacd437db0126079076`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
at `ad56307140ba` is the coordinator's tranche 45 build with SHA-256
`b2c2adbf1d352ee6913722bd55d5dfc4f9d8cb90d4e5e47459477da4b5d7139b`.
The tranche 46 PDF awaits a coordinator rebuild.

## Tranche 45 grid growth and unit censuses

**PARTIAL, UNVERIFIED.** The clean worktree at `bb1c748c6ebc` was
fast-forwarded to the coordinator's PDF commit `751f1172a01f`.
The source changes through `4d6e6dd85` await a fresh check on bakkie.
No Lean command, build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 44 receipt

The coordinator reports **VERIFIED PARTIAL** for the default
[check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
on bakkie at `bb1c748c6ebc` on 2026-12-26. The summary of
`verify-20261226m/187.log` gives exit code 0, 207 `#print axioms`
lines, zero `sorryAx` and zero errors. There are 209 source requests
in those 40 modules. The summary does not distinguish their response
forms. This receipt leaves the full machine statement and the recent
timing proofs pending.

### From isolated minor sweeps to a grid time

Use $R=h+(h+1)^2$, $C=R-1$, $M=2h+2$ and $G$ points. The grid
word has $b$ bits including the sign. The pair word has $W$ bits.
For each point $t$, write $m_t$ for the duration of the minor sweep
and $f_t$ for the length of its failure stack. These refer to the
actual encoded table, even on a small test that wraps around.

* `e068828cb` replaces the common upper bound on the cost of each
  unary doubling by the cost at its own length. The proposed
  [`sizes_exact`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean)
  counts all the size flows. Increasing $n$ by one at fixed $h$
  adds one point, $R$ bits and $2R+5$ size transitions. At $h=2,n=3$
  this predicts a change from 1,652,296,408 to 1,652,296,435 steps.
* `8ac3034ff` extracts a run for each point from the original
  [filter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean).
  `mark_exact` charges two steps for either mask bit. The drain costs
  $f_t+1$. The original upper bounds follow from the proposed
  `gridRound_exact` and `filter_exact`.
* `d491f5223` uses [`Runs.onStacks`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowSupport.lean)
  to change all registers outside a flow's support while preserving
  its time and all outputs on the support. The
  [`minorStats` observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridVisits.lean)
  starts with just $M,C,b$ and the point table. It uses neither a
  prior mask nor the power table. The time limit comes from the run
  extracted above, so the timeout alternative is excluded in the
  proposed equality. `gridTicks_split` and `gridDuration_split` give
  the same time from a fresh grid entry and in the original call.
  With $U$ for the size charge and $V$ for one table construction,
  the sum simplifies to

$$
g(h,n)= U+V+4CMb+6+
   \sum_{t=1}^{G}\bigl(CM(25b+23)+m_t+f_t+7\bigr).
$$

The observer can run the sweeps separately. It still needs $V$ and
the individual $m_t,f_t$. A closed expression for those runs at full
width remains a further obligation.

### The change in the grid time

Let $H_b(z)$ count the set bits of the signed $b$-bit word. After
including the drain, each determinant inspection contributes the
variable charge $H_b(z)+2[z=0]$ when the word represents $z$ exactly.
In `34b8b303d` and `4d6e6dd85`,
[`gridInspections_succ`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridDrains.lean)
uses `width_ok` and `det_range` at the old dimensions, including
the augmented rows and every repeated visit. Sign extension adds
$R$ one bits to each negative word and preserves zero tests. Thus
the change in **inspection charges** equals $R$ times the old
negative count plus the inspections at the single new point.
Identifying the rest of the sweep with the grouped formula of
[tranche 44](#where-the-grid-interval-comes-from) is still conditional.

The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_growth.py)
in `74ab29ab3` uses $G=60\,555\,265+n$ and $b=11(G+77)+1$ at $h=2$.
There are 7,926 opposite pairs and 10,173 single visits per point.
The largest of the polynomial sign thresholds is 131. Past it all
unpaired values are positive and each pair has one negative word.
In the initial range 1,077 unpaired visits are negative, and two
pairs vanish. The total number of old negative visits is
$7926G+1075$. At $n=3$ this is 479,961,055,243. The only rejected
point is 1, with five zero words.

Write $B_n$ for `setup_ticks` plus `filter_base`, omitting inspections.
For the new point let $z=p(G+1)>0$ for each sorted polynomial,
including the constant ones. Let $a_p,u_p$ be its pair and single
multiplicities. The predicted **whole grid** difference is

$$
\begin{aligned}
g(2,n+1)-g(2,n)={}&B_{n+1}-B_n+11(7926G+1075)\\
 &+7926(b+11+1)+\sum_p\bigl(u_p H_{b+11}(z)-a_p v_2(z)\bigr).
\end{aligned}
$$

The old unpaired bit counts cancel. The last sum is $O_h(\log(G+1))$
since each positive polynomial has fixed degree and coefficients.
The following are exact differences **in that model**. The new point
column includes the last sum.

| $n$ to $n+1$ | Fixed change | Old sign extension | New point | Grid increase |
| --- | ---: | ---: | ---: | ---: |
| 3 to 4 | `35182631851758226301313953` | `5279571607673` | `5279579042494` | `35182631851768785451964120` |
| 4 to 5 | `35182633013757917879753381` | `5279571694859` | `5279579108930` | `35182633013768477030557170` |
| 5 to 6 | `35182634175757628647252721` | `5279571782045` | `5279579217827` | `35182634175768187798252593` |

Adding the change in $D+aF+S$ gives the change in record production
excluding recursion. Absolute times still need one starting value.
The [grid interval at three labels](#one-edge-with-one-isolated-label)
has width 76,259,757,020,644. Translating both endpoints preserves
that uncertainty at larger $n$.

### Which successor systems actually run

A unit census means that every type count is zero or one.
In `344cec667`, [`BankReach.target_le`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitTargets.lean)
propagates an upper bound through projection, the scalar child and
every nonnegative offset subtraction. A positive active target at a
reachable unit-census frame must therefore be one. This does not
skip constructing the initial bank. After it has been filled,
`pairedFinish_unit` reduces the remaining duration to $25W+28$
plus an actual run of `closeLevel`, including the dot product,
division and release. The
[level decoder](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLevelCount.lean)
takes $25W+27+\ell(11W+13)$ for an active target $\ell+1$.
When $\ell=0$ the preparation restores the store and one exit test
suffices. These are proposed Lean equalities.

In `310b229ba` the
[signed route](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseActiveRoute.lean)
and [coordinate traversal](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDimensionRoute.lean)
give $12W+13$ steps on a negative coordinate and $18W+19$ on
a nonnegative one before charging the selected branch. Rewinding
one coordinate costs $4W+5$. Search and return tests are separate.

[`check_bank_profile.py`](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_bank_profile.py)
in `03590f6b1` counts visits by remaining dimension and active value.
For each ancestor offset keep its remaining degree allowance $c$.
With $r$ digits unread there are $\prod_c\binom{c+r}{r}$ completions,
including choices the machine never inspects when the next coordinate
is negative. Subtract the nonnegative branches from the total to
count those stops. A positive branch has one scalar child and $M$
slot choices with a fresh allowance $M$. Keeping multiplicities
retains the cost of revisiting identical subproblems.

For one edge and $z=1$ or $2$ isolated labels the census is
$(1,1,z,0,\ldots,0)$ with eight trailing zeros. Direct enumeration
and this count agree at 2,538 visits per retained sample in both
cases. The 1,830 negative stops, 134 zero descents and 475 empty
alphabets leave 99 positive visits, 55 at $r=0$, 43 at $r=1$ and
one at $r=2$. The active value at this last visit is $z$.

* Every positive visit closes with $M(r+4)$ multiplications and one
  division. This gives 2,646 multiplication kernels and 99 division
  kernels in total. At $z=1$ there are no successor cells.
* At $z=2$ the one successor level has $6\binom{8}{2}=168$ cells.
  Each calls both determinant flows, giving 336 determinants of order
  168 per point. The model uses the grouped
  [determinant charge](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_det.py)
  at the original width. It counts all $168^{168}$ tuples and the
  permutation terms by frequencies.
* For a conditional interval, `residual_cap` bounds the remaining
  work after removing these determinant calls and the closing
  arithmetic kernels. At $r=0,1,2$ it iterates the maximum of the
  previous bound and `frameCharge` with slot mass at most nine.
  After removing the multiplications it uses the dot bound at index
  two. At the one successor it also budgets table preparation and
  cleanup at order 168, and keeps the successor divisions. Only
  the final division is removed from `operandCap`. The initial
  zero coordinates, call and return are included. Justifying these
  deductions from the specific runs in Lean remains open.

For $n=4$ the predicted recursive interval per sample has 290
common leading digits out of 1,036. Adding the grid budget,
ordinary time 9,323, record charges and reconstruction gives
290 common leading digits out of 1,044 for the paired duration,
beginning `51199585813568709352`. This estimate depends on both
the determinant formula and the residual bound.

### A predicted recursive duration for one edge and one isolated label

The [recurrence](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_clock.py)
in `7e8c3a976` prices the whole recursive entry on a unit census.
It keeps the slot multiplicities along the path. An empty alphabet
returns one, a negative target returns zero and the positive case
sums nonnegative terms and divides by one. At a positive sample
with sufficient width this selects the same division branches at
all retained points. The point itself is already encoded on entry.

1. Charge the outer $16W+14$, markers, search, signed routing and
   rewind, allowing for the different tag and return tests of child
   calls. At a positive target with $r$ coordinates left, charge
   the scalar child and enumerate the $(M+1)^r$ candidate offsets.
2. Each admissible offset shifts the targets and visits all $M$
   slots with the selected multiplicity increased by one. Charge
   both shifts, the saved tuple, slot lookups and all restores.
   Transferring a prefix $v$ costs $2\sum v_i+5|v|+2$. The initial
   traversal and discard traversal test the wrap flag at different
   times. Rejected candidates still incur traversal work.
3. Charge the level decoder and exit, the dot product using actual
   slot indices and multiplicities, the division and bank release.
   In this example all terms other than the closing multiplication
   and division kernels are affine in $W$. The predicted time is

$$
\begin{aligned}
m(W)&=2646(2W^2+7W+5)+99(4W^2+5W+1)+187032W+826207\\
    &=5688W^2+206049W+839536.
\end{aligned}
$$

At $W=8(4d_2)^3$ the recurrence evaluates to the same 732-digit
integer as this polynomial. The check uses integer arithmetic on
the lengths without allocating the words. With $a=60\,555\,267$,
the [record notation](#tranche-43-record-production) gives the
following predicted times through halt, including the one call
and the 4,810 ordinary steps.

$$
\begin{aligned}
T_{\rm paired}&=4810+g(2,3)+D+aF+S+a\,m(W)+J,\\
T_{\rm adaptive}&=T_{\rm paired}+11.
\end{aligned}
$$

Within this model the only unresolved summand is the absolute
grid duration. The endpoints share **730 of 745 leading digits**
for each program, beginning `11399966171132592085`. These are
conditional predictions. The full recursive charge has yet to be
proved from the stack runs, even for this example, and neither
machine has been observed through unmodified interpolation to halt.

### Local evidence for tranche 45

The [stack interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_replay.py)
reads the flow definitions, specializes the scalar and cell handlers,
and fails if the successor loop runs. It checks nonnegative division
by one and substitutes the signed divider charge for that operation.
Each trial compared its duration with the recurrence, its word with
the independent polynomial value and all remaining stacks with the
input. The two-label example forces the recursive entry directly.
The adaptive controller would skip it on that full core.

| Labels | Bits | Points in order | Numerators in order | Transitions per root |
| ---: | ---: | --- | --- | ---: |
| 2 | 24 | 2, 3, 4 | 9661, 21547, 38137 | 536578 |
| 3 | 32 | 2 | 13427681 | 13257616 |
| 3 | 36 | 3 | 44924100 | 15628948 |
| 3 | 40 | 2, 3, 4, 5 | 13427681, 44924100, 106020799, 206526698 | 18182296 |

All nine predictions matched in Python. For the separate shortened
Lean interpolation the predicted recursive subtotal is 72,729,184,
the point solves including setup take 72,752,850 and the prefix
before Lagrange takes 72,762,328. The
[verification driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
requires the recursive subtotal to match the recurrence as well as
the two subtractions. A negative test changes all three readings by
one and checks rejection.

* The static scan passed for 355 report modules and both drivers,
  including the forbidden-token checks. It found 2,516 distinct
  axiom requests including 655 public sample proofs. These are
  source counts. Shell syntax and all 33
  [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. The build processes and log responses in those tests are
  simulated.
* The interpreter in `9d5761975` reassembled ten filter times and
  masks from 321 isolated sweeps. The growth check compared signs,
  failures and widening with separate orientations at 154 points
  over $h=0,1,2$, including the far endpoints. Direct intervals for
  $n=4,5,6$ translated back to $n=3$ had a common intersection with
  its own interval. The determinant checks covered 66 examples
  through order six and the sweep checks covered 28 small cases
  and all 65,536 binary masks at $h=2$.
* The call counts matched 135 explicitly expanded small trees and
  both isolated-label trees. The unit recurrence also matched 42
  Boolean offset sweeps and slot histories. The other regressions
  covered 94 size bindings, 229 source definitions, 50 polynomial
  comparisons, 68 unary runs, 153 finishing charges, 508 mask
  sweeps, 480 root setups and releases, 1,560 Lagrange clocks and
  19 resumed prefixes per controller. The setup and sweep tests
  supply return words. These comparisons do not execute Lean.

From the report directory the local checks can be repeated with

```bash
set -e
bash -n check.sh
python3 -B check-machine.py
python3 -B check-time-bounds.py
python3 -B check_verify_phases.py
python3 -B check_grid_setup.py
python3 -B check_grid_det.py --large
python3 -B check_grid_minors.py
python3 -B check_grid.py
python3 -B check_bank_profile.py
python3 -B check_unit_clock.py
python3 -B check_root.py
python3 -B check_width.py
python3 -B check_production.py
python3 -B check_lagrange.py
python3 -B check_segments.py
python3 -B check_grid_growth.py
python3 -B check_unit_replay.py
```

### Coordinator verification for tranche 45

On bakkie with pinned dependencies, let `work` name a private work
directory with no existing `objects` child. From the repository root run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the build logs and both snapshots of the 379 inputs. The default
40-module check omits the new proofs. The full driver first attempts
the 262 dependencies and roots for the six
[typed headline statements](#pending-coordinator-checks-on-bakkie),
then the other 93 modules. Require fresh compilation, zero forbidden
proof tokens, the [combined declaration audit](lean/HasseCoverAudit.lean),
all axiom reports using at most `propext`, `Classical.choice` and
`Quot.sound`, all 23 kernel batches and the
[executable checks](lean/HasseCoverChecks.lean). The executable
driver imports a closure of 316 modules. It now checks the isolated
sweeps, constant inspections on six empty-core grids, signed widening
at all representable values for $b=1,\ldots,7$, ten size comparisons,
signed routing and rewind, and 31 level counts. The shortened
interpolation supplies its mask and width. Even a successful
comparison would leave the unmodified proper-core run unobserved.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex)
at `5c116868e` adds sign extension and the unit-target consequence
of (P) to the scope note. Its SHA-256 is
`93e85dbaa1ce95aff7bf85e9c52640b49748c8134acd2076dbc9271a5f5fac28`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
is the coordinator's tranche 44 rebuild at `751f1172a01f` with SHA-256
`3a7a62a192d6a4c2b9b33b412b048b9aaea56c95a8f6f44a7809df41fb3b82c0`.
The new PDF awaits the coordinator's build.

## Tranche 44 grid and recursive clocks

**PARTIAL, UNVERIFIED.** The clean worktree at `6fc974950344` was
fast-forwarded to the coordinator's PDF rebuild `256b85099912`.
The source changes through `0c4a110a2` await bakkie. No Lean command,
build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 43 receipt

The coordinator reports that the default `check.sh` on bakkie at
`6fc974950344` exited 0 on 2026-12-26. The summary for
`verify-20261226l/187.log` gives 207 `#print axioms` lines, zero
`sorryAx` and zero errors. This is **VERIFIED PARTIAL** for the
40 modules named by that script. They contain 209 source requests.
The summary does not break down the response forms. This receipt
leaves the machine headline and the tranche 43 production clocks
unverified.

### Inputs to a timing observation

Assume the greedy core has size $0<h<n$. Write $q$ for the number of
compatible orders, $c_i$ for the list of type counts in order $i$
and $u_c$ for the number of orders with list $c$. Let $s$ be the
ordinary time outside interpolation. Keep the
[record charges](#tranche-43-record-production) $D,a,F,S$ and the
[reconstruction charge](#tranche-42-reconstruction-time) $J$.
The proposed times are

$$
\begin{aligned}
T_{\rm paired}&=s+q\bigl(g(h,n)+D+aF+S+J\bigr)
             +\sum_c u_c\sum_{t\ {\rm retained}} r(h,n,c,t),\\
T_{\rm adaptive}&=T_{\rm paired}+q(3h+5).
\end{aligned}
$$

* [HasseFlowSupport](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowSupport.lean)
  checks all branches, including the empty and both nonempty cases
  of a read, all entry labels of each routine and every continuation.
  `Flow.avoids_of_onStacks` supplies the premise of `Runs.frame` for
  each excluded register.
* [HasseGridClock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridClock.lean)
  starts the original layout with just two unary stacks. The observer
  doubles fuel until the first success and discounts the private halt.
  `gridDuration_eq` restores the accumulator, core list, tuple, bound,
  input table, output width and census without changing time. This
  yields one $g(h,n)$ even across different inputs of these dimensions.
* [HasseIndependentRoots](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndependentRoots.lean)
  removes the completed table, pending list and sample count from a
  recursive entry. `measureRoot_eq` preserves both the time and the
  numerator word. The independent trial keeps the production width,
  the packed census, unit slot multiplicities and both encodings of
  $t$. The reachability proof is erased. No preceding point has to
  run before this observation.
* [HasseCensusClock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusClock.lean)
  compares observations at equal dimensions and equal censuses.
  `perOrder_congr` extends this comparison across the whole retained
  list. `cachedRoots_eq` and `census_times` implement the multiplicities
  by adding the cached sum at every hit. The observer can save work.
  Both controllers still run every call, and neither time charges
  observer retries or cache operations.

The [seven schedules](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py)
give the following Python counts. The last column lists the sizes of
the distinct census classes in each input. The executable check also
compares the multiplicity at each position in the original order.

| Input | Calls | Distinct censuses | Class sizes |
| --- | ---: | ---: | --- |
| One edge, one isolated label | 1 | 1 | 1 |
| Reversed edge, one isolated label | 1 | 1 | 1 |
| Three-label chain | 1 | 1 | 1 |
| One edge, two isolated labels | 1 | 1 | 1 |
| Divisibility on 1 through 5 | 3 | 1 | 3 |
| Chains of lengths 3 and 2 | 6 | 3 | 3, 2, 1 |
| Chains of lengths 3 and 3 | 6 | 2 | 2, 4 |

### Where the grid interval comes from

Let $b$ be the grid word width including the sign bit, distinct from
the pair width $W$. Let $H_b(z)$ count the one bits of $z$ modulo
$2^b$. Given the run of the determinant routine on a matrix of order
$j$, with time $m$ and result $z$, the proposed
[`Minor.check_exact`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMinorBuild.lean)
exhibits that run and the full check at time

$$
m+(b+1)+1+1+(j^2b+1)+(j+1)+H_b(z)+[H_b(z)=0].
$$

The scan reads every bit. Each set bit leaves a cell to drain.
An empty count pushes a failure, which the grid later drains at
one additional tick. `checkTicks_le` recovers the former budget.
The Lean source still bounds $m$ by `Det.detCost`. The calculations
below, including the value of $m$, are Python predictions.

1. [Setup](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_setup.py)
   executes the size builder by stack lengths and charges the table
   entries at their actual indices. The acceptance table includes
   comparison lengths, failed tests and the final emission branch.
2. [Determinant time](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_det.py)
   sums digit and digit-pair frequencies over the $j^j$ tuples and
   then just the $j!$ permutations for products and sign corrections.
   The record read charge is affine in the address. Each permutation
   uses the same sum of addresses. The resulting prediction for $m$
   depends only on $j,b$.
3. [Mask sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid_minors.py)
   groups subsets by their two cardinalities. At fixed sizes the
   remaining index charges are affine in the sums of selected rows
   and columns. Reflection pairs complementary sums. The mean of the
   first and last selections therefore suffices. Let $K$ denote this
   sweep time with all the $H_b$ terms and failure pushes removed.
4. [Grid time](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_grid.py)
   adds setup to the following filter charge. Here $M=2h+2$,
   $C=h(h+3)$ counts inactive columns, $G$ is the number of points
   and $z$ ranges over every actual determinant visit with repetitions.

$$
4CMb+6+G\bigl(CM(25b+23)+2+K+2+1+2\bigr)
+\sum_z\bigl(H_b(z)+2[H_b(z)=0]\bigr).
$$

The [polynomial generator](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py)
sorts rows and puts the constant column first. An augmented minor
of order $j$ occurs once for each choice of appended row. Moving
row $i$ (zero-based) and the constant column to the end gives net
sign $(-1)^i$. Thus there are $\lfloor j/2\rfloor$ opposite pairs
and $j\bmod 2$ remaining positive orientations. Ordinary determinants
occur once. The empty selection also tests $M$ constants equal to one.

For each sorted polynomial $p$ of degree $d>0$ the script checks
$p_d>0$ and that the bit length $B$ of $\sum_i |p_i|G^i$ is at
most $b-1$. It evaluates every point through
$\lfloor\sum_{i<d}|p_i|/p_d\rfloor$ individually. Beyond this
threshold $z=p(t)>0$. Incrementing $z-1$ flips its trailing ones
and the following bit. Consequently

$$
H_b(z)+H_b(-z)=b+1-v_2(z),\qquad
1\le H_b(z)\le B-v_2(z).
$$

To sum the valuations, remove the common power of two from the
coefficients and split into $t=2u$ and $t=2u+1$. A branch with odd
constant coefficient contributes zero after substitution. In the
other branches the interval shrinks and all coefficients are even.
This sums the paired terms exactly. The only interval in the model
comes from the unpaired positive tails.

### One edge with one isolated label

For $h=2,n=3$, the parameters are $M=6$, $C=10$, $G=60\,555\,268$
and $b=666\,108\,796$. The 12,369 sorted nonconstant polynomials
give, with the constant tests and all orientations, 7,926 pairs and
10,173 single visits per point. Two sorted polynomials vanish at
$t=1$, for five zero words. No other positive point fails.

| Python prediction | Transitions |
| --- | ---: |
| Size and table setup | `292842617609074022152` |
| Fixed minor sweep $K$ per point | `11727553917597870213418663` |
| Filter before bit and failure corrections | `710165170464649451598016596426446` |
| Lower endpoint for the whole grid | `710165170465262000495337387280014` |
| Upper endpoint for the whole grid | `710165170465262000571597144300658` |

The endpoints differ by `76259757020644` and agree in 18 leading
digits out of 33. Adding $D+aF+S$ gives 366 common leading digits
out of 381, compared with 336 using only the earlier grid budget.
This says nothing about the size of the recursive subtotal. A proof
of the compressed clocks and exact evaluation of the remaining bit
counts are open. Neither endpoint records a literal run.

### Local evidence for tranche 44

* The [static scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  passed for 352 report modules and both drivers, including the
  forbidden-token checks. It found 2,476 distinct axiom requests,
  including 639 public sample proofs. Only Lean can establish the
  requested axiom dependencies. Shell syntax and all 30
  [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. Process and log responses in the driver tests are simulated.
* The Python stack interpreter matched 20 table builds, 66 determinant
  checks through order six and 28 complete small minor sweeps.
  The grouped charge agreed with enumeration of all 65,536 masks at
  $h=2$. At 78 points across $h=0,1,2$, the compressed sign calculation
  agreed with expansion using each appended row separately. This
  includes the first seven and last three points of the example.
* Six complete empty-core grids and four small filters matched the
  interpreter, including masks and scratch restoration. For $n=0$
  through $5$ the predicted grid times are 758147, 798411, 840075,
  883163, 927699 and 973707. The four filter predictions as
  (time, mask) are (29551, 11), (22173, 7), (187874, 1) and (18641, 0).
  The first bit of each output stack is the low bit of the mask.
* The prior regressions passed for 94 size bindings, 219 source
  definitions, 50 polynomial comparisons, 68 unary runs, 153 finishing
  charges, 508 mask sweeps and 480 root setups and releases. The latter
  two supply return words. Other comparisons included 1,560 Lagrange
  clocks, 502 subgrids, 19 resumed prefixes per controller and 13,120
  subtotals. These Python checks do not execute Lean or certify TM2 time.

To reproduce the new arithmetic and stack comparisons in the report
directory, run

```bash
python3 -B check_grid_setup.py
python3 -B check_grid_det.py --large
python3 -B check_grid_minors.py
python3 -B check_grid.py
python3 -B check_segments.py
```

### Coordinator verification for tranche 44

On bakkie, use the pinned dependencies and a fresh output directory
under a private work directory. From the repository root run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the logs and both snapshots of the 372 source inputs. The default
invocation covers only the earlier 40 modules. The full driver first
attempts the 262 modules needed by the four headline roots and the six
[typed statements](#pending-coordinator-checks-on-bakkie), then the
remaining 90 modules. Require fresh compilation, no forbidden proof
tokens, the [declaration audit](lean/HasseCoverAudit.lean) and all
axiom responses using at most `propext`, `Classical.choice` and
`Quot.sound`, 22 kernel batches and the
[executable checks](lean/HasseCoverChecks.lean). Partial passes
cannot certify the whole implementation.

The executable driver needs 308 modules. It now compares the ten
grid rows above using the original layout for $h=0$ and the original
filter on four supplied small tables. The points test includes the
mask port at index 290. For three points of the short chain example,
compare the clocks, numerator words and restored registers of the
full and isolated recursive entries. These use width 24. The earlier
short proper-core interpolation still uses width 40 and a supplied
mask. Success on these checks would leave the unmodified proper-core
grid and recursive times, and interpolation through halt, unobserved.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`1ce6b31e8` describes the shared times in the final scope note.
Its SHA-256 is
`7db285f0a107a622ed4b97597255723c2939011478837ecf89bafb06d099a379`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is
the coordinator's tranche 43 rebuild at `256b85099912` with SHA-256
`9dee669acf103b57c2bac826b60390651f5f8f11d0417c360def6ec7e0b4ec84`.
The new PDF is pending a coordinator build.

## Tranche 43 record production

**PARTIAL, UNVERIFIED.** The clean worktree at `62576c2d65eb` was
fast-forwarded to `cc704eadd9da`, the coordinator's PDF rebuild.
The proof and test changes through `17512871c` await bakkie. No Lean
command, build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 42 receipt

The coordinator reports a successful default `check.sh` on bakkie at
`62576c2d65eb` around 14:56 PST on 2026-12-26. The receipt for
`~/projects/math/verify-20261226j/187.log` gives exit code 0, 207
`#print axioms` lines, zero `sorryAx` and zero errors. This is
**VERIFIED PARTIAL** for the 40 listed modules. Their source contains
209 requests. The summary gives no breakdown of the response forms.
It supplies no full machine verification or verification of the new
production clocks.

### What a record costs

Write $x=n+1$, $h$ for the greedy core size and $R=h+(h+1)^2$.
The grid has size $G$ and retains $a$ distinct positive nodes with
sum $S$. The pair width is $W=8(d_hx)^3$, with $d_h$ given by
[`Reader.scale`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean).
Use the [previous notation](#what-remains-of-the-literal-clock) for
the record time $p_i$, shared reconstruction time $J$ and ordinary
paired time $s$ outside the $q$ calls.

* The [reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointReader.lean)
  takes $3G+1+2S+4a$ steps. Reversing the unary list takes
  $2S+4a+1$. Add the tests, point conversion, two word writes per
  record and the final denominator. The [sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepTime.lean)
  outside the point calls takes
  $B=(9W+16)S+(11W+23)a+3G+3W+7$ steps.
* Add layout cleanup and the [width construction](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScale.lean)
  to $B$ to get `productionCharge`, denoted $D$. Each power loop
  now sums the charge at the power actually present before that pass.
  The previous upper bounds remain available to the degree proof.
* The [point observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePointClock.lean)
  measures each `pairedSample` in decreasing node order. Its input
  includes the current point in both encodings, remaining unary
  list and previous return words. Each measured numerator contributes
  to the next store. Let $m_{it}$ be this time and $g_i$ the time
  of the original grid. The [proposed identity](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductionTime.lean)
  is $p_i=g_i+D+\sum_t m_{it}$. The grid time lies between zero and
  `Layout.gridOfCost h n`.
* For $h>0$ a [second observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootClock.lean)
  enters `withActive (routed pairedRecursive)` with the actual packed
  census, unit slot multiplicities and inactive dimension. Its time
  $r_{it}$ includes routing and all recursive work. The setup and
  release charge is $F+t$, where
  $F=(9n+10R)W+20n+27R+20h+36$. The extra $t$ drains the unary point.
  `point_split` compares both time and return word. `solveLog_add`
  propagates that equality through the subsequent stores.

For $0<h<n$, `record_roots` and `root_times` propose

$$
\begin{aligned}
p_i &= g_i + \sum_t r_{it} + D + aF + S,\\
T_{\rm paired} &= s + \sum_i\bigl(g_i+\sum_t r_{it}\bigr)
                      + q(D+aF+S+J),\\
T_{\rm adaptive} &= T_{\rm paired} + q(3h+5).
\end{aligned}
$$

The observers use doubling. These identities charge the underlying
programs once and exclude the overhead of repeated trials.

### Two leading coefficients

The [extremal sums](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepGrowth.lean)
satisfy $a(a+1)\le 2S\le G(G+1)$. Since $x\le a\le G=x+O_k(1)$,
we have $2S=x^2+O_k(x)$. The grid, cleanup and width builder each
cost $O_k(x^3)$. In $B$, the term $9WS$ contributes
$36d_h^3x^5$. Repacking the census at every node contributes
$9Wna=72d_h^3x^5+O_k(x^4)$.

The proposed [`production_bounds` and `root_bounds`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductionGrowth.lean)
bound each of the following differences between zero and a
primitive-recursive function of $k$ times $x^4$.

$$
p_i-\sum_t m_{it}-36d_h^3x^5,\qquad
p_i-\sum_t r_{it}-108d_h^3x^5\quad(h>0).
$$

For $0<h<n$ the matching gives $h\ge2$, hence $d_h\ge2^{400}$ and
$x\ge4$. The two main terms exceed $2^{1215}$ and $2^{1216}$
respectively. `production_timeout` rules out reaching the end of the
record flow through fuel $2^{1216}$. The growth estimates leave the
degree of the complete record time with recursion open.

### One edge and an isolated label

For $h=2,n=3$ the Python minor enumeration rejects only point one.
Thus $G=60\,555\,268$, $a=60\,555\,267$,
$S=1\,833\,470\,271\,553\,545$ and $F=137W+433$. The
[calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_production.py)
evaluates the entire grid budget as an integer,
`68870223655996457889316265224255939930461322`. Adding any number
of transitions up to that budget gives the following intervals.

| Part of $p_1$ | Decimal digits | Common leading digits | First 20 digits |
| --- | ---: | ---: | --- |
| $D+g_1$ | 381 | 337 | `14547258537529058455` |
| $D+aF+S+g_1$ | 381 | 336 | `14547265851230846703` |

These are arithmetic predictions. The actual $g_1$ and $r_{1t}$ are
unmeasured. In particular the 745-digit reconstruction time $J$ alone
does not determine either halt time.

### Local evidence for tranche 43

* The [static scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  passed for 348 modules and both drivers. It found 2,454 distinct
  axiom requests including 622 public sample proofs. The source scan
  excludes forbidden proof tokens. Axiom dependencies still require Lean.
* [Width checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_width.py)
  matched 68 step-by-step unary executions and 153 finishing charges.
  The [sweep checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_production.py)
  covered all masks of lengths zero through six at four word widths,
  508 runs in total. The [root checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_root.py)
  covered 480 setups and releases. The last two checks supplied the
  return words and compared the remaining stacks and charges.
* The polynomial checks passed four new growth inequalities, 94 size
  bindings, 219 source definitions and 50 earlier polynomial comparisons.
  Independent regressions passed 1,560 reconstruction clocks, 502
  subgrids, 12,369 minor polynomials at $h=2$, 19 resumed call
  prefixes per controller, 13,120 subtotals and 31 literal count cases.
* `bash -n check.sh` and all 28 [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. Driver tests simulate processes and log responses.

### Coordinator verification for tranche 43

On bakkie, from the repository root with the pinned dependencies and
a new output directory under a private work directory, run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep `logs/` and both snapshots of the 364 source inputs.
The [driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
now visits the 262 modules needed by the four headline roots first.
At that checkpoint it attempts the [typed checks](#pending-coordinator-checks-on-bakkie)
for each root whose imports and source compiled, six checks in all.
It then continues compiling the other 86 modules. A partial pass
cannot count as full success. The full gate requires fresh compilation,
the [declaration audit](lean/HasseCoverAudit.lean), every axiom response
using at most `propext`, `Classical.choice` and `Quot.sound`, all 22
kernel batches and the [executable checks](lean/HasseCoverChecks.lean).
The executable driver can run once its own 308 dependencies compile.

Compare all decimal digits of ten production and ten reconstruction
rows. The six $h=0$ rows use the original integer masks. The four
$h=2$ rows take the missing point from the Python enumeration and
test the formulas only. Two three-record examples compare the complete
sweep with six separately timed point calls. The chain also checks
three recursive calls from packed stores. In the shortened proper-core
run, the predicted prefix before reconstruction includes 9,478 steps
outside the four point calls and another 23,666 for setup and release.
The two reported subtotals come from subtraction. This run supplies
a five-point mask and width 40. It cannot establish literal execution
through halt of the unmodified program.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`12b6e58cf` explains the shortcuts on page 1 and the leading term
outside recursion in the final scope note. Its SHA-256 is
`58518114d5d74116d9e8663e6560097d027925ddd998f56e53d9355fc3332656`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains
the coordinator's tranche 42 build at `cc704eadd9da` with SHA-256
`72e734920981e95882b9995001e6968274607c7b6f5a32a5ab49b6972cb7d9d6`.
The coordinator rebuild is pending.

## Tranche 42 reconstruction time

**PARTIAL, UNVERIFIED.** The clean worktree at `27d4a7f3cb75` was
fast-forwarded to the coordinator's PDF rebuild `bfa929be448b`.
The new proof and check sources through `776574707` await bakkie.
No Lean command, build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 41 receipt

The coordinator reports that the default `check.sh` returned 0 on
bakkie at `27d4a7f3cb75` around 14:11 PST on 2026-12-26.
The receipt for `~/projects/math/verify-20261226i/187.log` reports
207 axiom lines, zero `sorryAx` and zero errors. This is **VERIFIED
PARTIAL** for the 40 listed modules. They include the target definition
and omit the proposed machine proofs. The source has 209 scoped
requests. The receipt does not break down the responses by whether
the declaration depends on any axioms.

### A shared time for all compatible orders

For a proper nonempty core let $h$ be its size, $n$ the number of
labels and $q$ the number of surviving orders. Split call $i$ just
before the first Lagrange instruction. The [evaluation proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEvaluation.lean)
now exposes the intermediate store and the exact duration of the
remaining flow. Three observations give the proposed duration $J$.

1. A [compatible list](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderVisits.lean) extends to a full
   linear extension preserving its projection. Insert each missing
   vertex immediately before its first successor or append it. A later
   predecessor would already contradict the order by transitivity.
   Thus every surviving order contributes at least one. Its
   [coefficient](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderPositive.lean) is positive because
   multiplying it by the census factorials gives that contribution.
   In particular $q$ is at most the total number of extensions.
2. The original samples have denominator one. Appending node $t_k$
   multiplies the accumulated denominator by
   $(-1)^k\prod_{j<k}(t_j-t_k)^2$. The nodes are distinct.
   With $a$ nodes let $\varepsilon=(a(a-1)/2)\bmod 2$.
   [Both operands](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrangeSigns.lean) of the final division
   have negative sign exactly when $\varepsilon=1$. No sorting
   or assumption on the signs of the individual samples is needed.
3. [Adding a row and column](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrangeFormula.lean) pairs
   the two orientations of each off-diagonal charge. Their sum is
   affine in the old index. Include the diagonal, setup, division
   and cleanup. For pair width $W$ and output width $w=n^2+2$
   the proposed polynomial is

$$
\begin{aligned}
2J={}&(6W+7)a^3+(8W^2+108W+121)a^2\\
    &+(12W^2+116W+112)a+8W^2\\
    &+(86+8\varepsilon)W+10w+92+8\varepsilon.
\end{aligned}
$$

[`Reader.tableNodes`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReconstructionTime.lean) uses the
original integer minor tests to compute the retained list from $h,n$.
`reconstruction_eq` identifies the actual reconstruction duration
with `reconstructionTicks h n`. Evaluating the polynomial takes a
fixed number of arithmetic operations given $a,W,w$. Finding $a$
by scanning the entire grid can still be prohibitive.

### What remains of the literal clock

The [standalone observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordClock.lean) doubles the
budget on the original grid and mounted recursive solver until all
records are ready. Write $p_i$ for this prefix time and $s$ for the
ordinary paired transitions through halt outside the calls. The
proposed `literalCost_split` and `record_times` give

$$
c_i=p_i+J,\qquad
T_{\rm paired}=s+\sum_{i=1}^q p_i+qJ,\qquad
T_{\rm adaptive}=T_{\rm paired}+q(3h+5).
$$

[`resume_records`](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordResume.lean) puts that intermediate
store at the first reconstruction instruction in either controller.
`records_jump` compares paying $J$ transitions there with restarting
from the return word computed by convolution. It compares the next
label, all stacks and unused fuel for every additional budget.
If $b$ is the distance from the final return through halt, the proposed
`final_records` says that at the last reconstruction entry both programs
halt with output $y$ and surplus $z$ on fuel $f$ exactly when
$f=J+b+z$ and $y$ is the encoded count.

For one edge and an isolated label, Python gives $h=2$, $n=3$, $q=1$,
$s=4810$ and $b=2656$. Only point one fails among $60\,555\,268$
points. The remaining $a=60\,555\,267$ give $\varepsilon=1$.
The integer $W$ has 1,210 bits and $J$ has 2,472 bits, or 745 decimal
digits beginning `1139969847565977`. The predicted complete times
are $4810+p_1+J$ and $4821+p_1+J$. The calculation neither measures
$p_1$ nor executes the reconstruction on this grid.

### Local evidence for tranche 42

* The [static scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) passed for 341 modules and
  both drivers. It found 2,400 distinct axiom requests, including 581
  public sample proofs, and no forbidden proof tokens. Only elaboration
  and the subsequent audit can establish the actual dependencies.
* The [polynomial checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py) compared the Lean
  expression with an independent symbolic sum of the instruction
  charges for zero and positive table sizes. They matched 1,560
  nested clocks and tested signs on 1,746 unreduced pairs with
  permuted nodes, including zero-result controls.
* The [record enumeration](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) checked
  projection, positivity and 13,120 subtotals across 4,474 labelled
  posets through five labels. [Schedule checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py)
  covered seven examples and all 19 visit prefixes per controller.
  The [flow model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py) matched nine shortcut runs
  and 12 checkpoints up to local step 47,835. Returns reconstructed
  by convolution leave the intervening interpolation unobserved.
* [Interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py) covered 502 subgrids
  and 12,369 minor polynomials at $h=2$. The [time checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
  matched 94 size bindings, 212 definitions and 50 polynomial differences.
  The [reference algorithm](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py) passed 26
  coefficient comparisons and 31 literal extension counts.
* Shell syntax and all 23 [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. These use simulated processes and receipts.

### Coordinator verification for tranche 42

On bakkie, from the repository root, use the pinned dependencies and
a new output directory under an existing private work directory.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep the `logs/` directory including both input snapshots. The
[driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) tracks 354 source inputs. A full pass
requires 341 fresh module compilations, the six [typed headline checks](#pending-coordinator-checks-on-bakkie),
the [declaration audit](lean/HasseCoverAudit.lean) and all named responses
with only `propext`, `Classical.choice` and `Quot.sound` allowed, 22
kernel batches covering every module and the [executable checks](lean/HasseCoverChecks.lean).
Execution can still run if all 306 of its dependencies compiled.
Failure of any required phase prevents an overall pass.

In addition to the previous execution checks, compare every digit of
ten reconstruction clocks. For $h=0$, $n=0,\ldots,5$ the driver
requires the actual integer mask and the original nested clock. For
$h=2$, $n=2,\ldots,5$ it uses $a=G-1$ for grid size $G$ based on the
Python minor enumeration. Those four rows test the arithmetic only.
The shortened proper-core check uses four records, $W=40$, $w=11$
and a predicted reconstruction time of 201,957. The return store
should already be present one step early. The final empty-stack test
must move control outside the flow. This check replaces the grid and
width builders. Literal unmodified interpolation through halt remains
open even if all these checks pass.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) at
`cf6232d29` explains extension on page 1 and the sign count in
the scope note on page 4. Its SHA-256 is
`9076427402e6101cf619c13e8b71b32bd2e1c24c69d7f0d7d39dba8d749690a8`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains
at `bfa929be448b` with SHA-256
`da53d9003ee478093e5decdeda5e514870f10473d17b6ab7c91a23b6425f108e`.
The coordinator rebuild is pending.

## Tranche 41 resuming interpolation

**PARTIAL, UNVERIFIED.** The clean worktree at `507060339a89` was
fast-forwarded to the coordinator's PDF rebuild `27d3a08a6066`. The
sources through `a3c4890ed` await bakkie. No Lean command, build,
installation or PDF rendering ran on xanthe.

### Scope of the tranche 40 receipt

The coordinator reports that the default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
returned 0 on bakkie at `507060339a89` around 13:20 PST on 2026-12-26.
The receipt for `~/projects/math/verify-20261226h/187.log` reports 207
axiom lines, zero `sorryAx` and zero errors. This is **VERIFIED PARTIAL**
for the 40 listed modules. They include the original target definition
and omit its proposed machine proofs. The sources contain 209 named
requests. The receipt alone does not say how many responses reported
no axioms. The new default check matches the names in each module's log
and counts responses with and without dependencies separately.

### Checkpoints on the unmodified programs

The [flow proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowCheckpoint.lean) distinguishes the
standalone exit from the private halt instruction that follows it.
Internal labels map to the controller's addresses. The exit maps to the
caller's next instruction. Running one step beyond the exit loses the
live label and invalidates the checkpoint. The proposed `Replay.resume_eq`
compares the next label, all stacks and surplus fuel after **any** further
budget. Sparse lists representing the same store may differ in ordering.

The [observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCallCheckpoint.lean) selects a visit by its
zero-based index in the automatic schedule. It constructs the nine entry
stacks and runs just that call up to the chosen elapsed time. It can
therefore inspect a later call without running earlier interpolations.
The proposed `resume_available` says that for a local time at most
$2^{2422}$ the observer succeeds exactly when $0<h<n$ and the index is
below the number of compatible orders. For arbitrary local times,
`resume_both` compares both restarts with execution from the header
and rejects times past the call's return. These statements apply to the
checkpoints generated by the observer.

Number visits from one through $q$ in the following formula. Let
$d_i$ be the ordinary distance from the preceding return or the header
to visit $i$, $c_i$ its literal duration and $b$ the ordinary distance
from the last return to halt. At local time $0\le u\le c_i$, the proposed
[remaining times](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseResumeHalt.lean) are

$$
R_i = c_i-u+\sum_{j>i}(d_j+c_j)+b,\qquad
R_i^{\rm adaptive}=R_i+(q-i)(3h+5).
$$

The adaptive controller has paid for the first $i$ dispatches. For
either time $R$, the proposed `resume_halt` says that a budget $f$
leaves a halted store with output $y$ and $z$ unused steps exactly when
$R+z=f$ and $y$ is the encoded count. At the exact return,
`resume_return` permits an independently constructed store with the
coefficient supplied by convolution. The proposed `adjacent_returns`
identifies the next entry and all its continuations. At the last return
`last_return` reduces both thresholds to $b$.

### Evidence on xanthe

* The [static scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) passed for 335 modules and
  both drivers, with 2,363 distinct axiom requests including 569 public
  sample proofs. The scan found no forbidden proof tokens. It does not
  determine the axiom dependencies of elaborated declarations.
* The [Python flow model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py) matched the nine
  shortcut clocks. For one edge and an isolated label it checked
  12 resumptions from entry through local step 47,835. The last
  comparison was at controller times 49,989 and 50,000. A smaller
  unary power flow reached its exit at 59 and took the caller's
  instruction at 60. The recursive interpreter and explicit jump
  tables share the single-instruction evaluator.
* The [schedule checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py) matched the seven
  schedules, including all 19 visits in each controller. Each resumed
  at local step 255 and ran 769 more instructions. Control and every
  stack matched standalone execution at 1,024. From fresh reconstructed
  returns, 12 paths reached the next entry and seven reached halt.
  Each was checked one step short, exactly and with seven steps spare.
  On the divisibility input the third visit used tuple index 99 and
  incoming subtotal 8. On one edge and an isolated label $b=2656$.
* The [record checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) repeated the
  restart tests on all 136 proper cores through four labels. The
  enumeration through five labels matched 13,120 subtotals and fibre
  sizes across 4,474 labelled posets. The [time bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
  matched 94 size bindings, 212 definitions and 50 polynomial differences.
  The [interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py) and [Lagrange](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py)
  checks covered 502 subgrids, 12,369 minor polynomials at $h=2$ and
  1,560 nested clocks. The [reference implementation](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py)
  passed 26 coefficient comparisons and 31 literal extension counts.
* Shell syntax and 22 [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. The tests use simulated processes and receipts. Their
  synthetic axiom counts cannot resolve the previous log's breakdown.

### Pending coordinator checks on bakkie

Run the full check from the repository root with the pinned dependencies
and a fresh output path under an existing private work directory.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep `logs/` under the output directory. It contains both input snapshots,
the generated `HasseCoverHeadline.lean` and the summary, compile, headline,
audit, kernel and execution logs. The [full driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
tracks 348 source inputs. Its new focused check assigns the following
proofs to their exact target types and checks each axiom report.

| Import | Modules including dependencies | Declarations and required types |
| --- | ---: | --- |
| HassePairedEntry | 253 | `countingFPT : HasseCoverCountingFPT` |
| HassePairedRun | 254 | `countingTime_four : BooleanTime 4`, `finiteCountingFPT : FiniteAlphabetFPT` |
| HassePairedTime | 257 | `pairedCountingTime : BooleanTime 4` |
| HasseDispatchTime | 262 | `adaptiveCountingTime : BooleanTime 4`, `adaptiveCountingFPT : HasseCoverCountingFPT` |

After a module fails compilation with exit code 1, the driver keeps
eligible focused checks and runs the [executable checks](lean/HasseCoverChecks.lean)
if all 302 of their dependencies compiled. Any failure still prevents an
overall pass. A full pass requires all 335 fresh compilations, the
[declaration audit](lean/HasseCoverAudit.lean) with only `propext`,
`Classical.choice` and `Quot.sound` allowed, all named reports, 21
kernel batches with complete module coverage and the executable checks.
The execution log must include 33 fixed messages, 16 automatic budgets,
seven schedules and seven clock rows alongside the shortcut, convolution
and shortened reconstruction checks. Even a full pass leaves the literal
proper-core run through interpolation and halt outstanding.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) updates
the scope note on page 4. Its SHA-256 is
`1b15ca1afc3f10ea52f927bcb2c22cc6ff0ba71135e3f90567a12cba32ffd6ce`.
The four-page [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains
at `27d3a08a6066` with SHA-256
`48f889a119b484b8eefb90a55643e0960bb1e9ad95b30f141dee4d0d474c4ccd`.
The coordinator rebuild is pending.

## Tranche 40 search cutoffs and literal clocks

**PARTIAL, UNVERIFIED.** The clean worktree at `1085b2929a52` was
fast-forwarded to `ca857cbb3485`, the coordinator's PDF rebuild. The
new proof and verification sources through `e1b15bb16` await bakkie.
No Lean command, build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 39 receipt

The coordinator reports that [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh) returned 0
on bakkie around 12:44 PST on 2026-12-26 at `1085b2929a52`. The log
at `~/projects/math/verify-20261226e/187c.log` recorded 207
`#print axioms` lines and zero `sorryAx`. This is **VERIFIED PARTIAL**
for the default 40-module check. The default command omits the machine
drivers. The static inventory in the tranche 39 notes below
describes a larger source set.

### Search from the input

Suppose the greedy core has $0<h<n$ and $q$ compatible orders. The
[previous existence argument](#tranche-39-canonical-replay-schedules)
gave a unique schedule accepted by the canonical checker. It left open
whether the search would find that schedule. The new
[search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentSearch.lean) checks the next entry against
the tuple and its predicted subtotal, using all stacks as well as the
label. It records the observed distance and reads the actual accumulator.
On a mismatch it continues by one ordinary instruction. Only a successful
match allows a convolution value to replace the interpolation result.

An early match would lead back to the same configuration after a positive
number of steps. Appending the known suffix to halt gives two different
durations for a deterministic terminating run. The proposed
[one-call proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentSeek.lean) uses this contradiction to
locate the first match, including when it occurs at zero remaining fuel.
The [whole-search proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSearchCutoff.lean) then inducts on
the cuts. Write $s$ for the sum of the original ordinary distances,
including the final segment through halt. The proposed `search_complete`
gives the following result at **every** budget.

| Search | Returns the unique schedule | Returns no schedule |
| --- | --- | --- |
| Original, followed by canonical validation | $b\ge s$ | $b<s$ |
| Adaptive | $b\ge s+q(3h+5)$ | $b<s+q(3h+5)$ |

The [automatic observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAutomaticReplay.lean) tries budgets
$1,2,4,\ldots$ by constructive minimization over exponents. It uses the
original search on proper nonempty cores and runs the adaptive program
without cuts otherwise. The proposed `automatic_spec` gives the binary
count, the first successful power of two and the exact number of cuts for
every input. The search budget counts ordinary transitions in one attempt.
It excludes retries, convolution and validation. There is no FPT claim for
the observer.

### Literal execution and the missing summand

The proposed [literal observers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayTimes.lean) apply
doubling directly to the two unmodified programs. Their records have
no cuts. Each final duration equals the least TM2 budget for the answer.
The proposed [standalone clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowReplay.lean) gives any
compiled flow a fresh exit containing one halt instruction. It runs with
one additional unit of fuel and discounts that instruction even for a
zero-step flow.

The [call observer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCallClock.lean) initializes nine stacks
from the input, tuple and accumulator and runs the original interpolation
with this exit. It takes no expected word or duration. The proposed
`literalCall_spec` identifies the entire returned store and time.
`literalCost_clock` supplies the earlier existential clock by an executable
function, zero off the valid indices. Let $c_i$ be its duration on cut $i$.
The proposed `literal_decomposition` requires only a proper nonempty core
and gives

$$
T_{\rm original}=s+\sum_i c_i,\qquad
T_{\rm adaptive}=T_{\rm original}+q(3h+5).
$$

These functions describe literal execution. No $c_i$ has been measured
to completion. The [proposed lower bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayBarrier.lean)
gives $c_i\ge2^{2422}$ here and both complete runs need more than
$2^{2422}$ transitions. The [executable driver](lean/HasseCoverChecks.lean)
requests a finite prefix on this branch. It never launches the unbounded
literal searches on proper cores.

### Evidence on xanthe

* The [static scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) passed for 332 report
  modules and both drivers, with 2,336 distinct axiom requests including
  561 public sample proofs. It found no forbidden proof placeholders,
  native decision calls or new axioms. The actual axiom union is pending.
* The [Python flows](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py) matched all nine uncut
  shortcut clocks and their first successful doubling budgets. On one
  edge and one isolated label the standalone interpolation store after
  47,835 transitions agreed with the original controller at 49,989 and
  the adaptive one at 50,000. All three were still running.
* The [segmented model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py) matched the seven
  [schedule predictions](#static-and-python-evidence-on-xanthe) from tranche 39.
  Each controller succeeded at its exact threshold and timed out one
  step below it. The first successful exponents in table order were
  13, 13, 13, 14, 19, 19 and 20. For the isolated case $s=4810$ and
  $s+q(3h+5)=4821$.
* The [record checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) repeated the
  exact, one-short and doubling checks on both segmented controllers for
  all 136 proper cores through four labels. The enumeration through five
  labels matched 13,120 subtotals and contributions on 4,474 posets.
* The [cost script](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py) passed 94 size bindings,
  212 definitions and 50 polynomial differences. The
  [interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py) and
  [Lagrange](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py) scripts passed 502 subgrids,
  12,369 minor polynomials at $h=2$ and 1,560 nested clocks. The
  [reference counter](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py) passed 26 coefficient
  comparisons and 31 literal counts.
* Shell syntax and 16 [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed. The tests use simulated processes and receipts. They include
  missing, repeated and unexpected kernel module names with exit code
  zero, partial compilation and failure during partial replay.

### Pending full verification on bakkie

From the repository root with pinned dependencies and an existing private
work directory, use a new output path for the full run.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

Keep `summary.log`, `compile.log`, `audit.log`, `kernel.log`,
`execution.log` and both `inputs-*.json` snapshots under
`$work/objects/logs/`. The driver snapshots 345 source inputs, compiles
with zero trust and warnings as errors, checks the combined declaration
audit and all named requests, and rejects any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. The 21 kernel batches require both a
zero exit and exactly one verbose replay line per requested module.
After ordinary compilation failures the driver keeps separate kernel
evidence for successfully compiled modules, skips the combined drivers
and exits unsuccessfully. A partial replay cannot produce a passing run.

The execution log must include 30 fixed success messages, 16 automatic
budget rows and the 14 schedule and clock rows, as well as the shortcut,
convolution and shortened reconstruction checks. Even a full pass would
leave the literal proper-core interpolation experiment outstanding.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) updates
the final scope note. SHA-256 is
`81ab7355b19bd5b1ba8735e318963ef71d4bdbbd9115e6cdc4267340c4909d99`.
The unchanged [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) at
`ca857cbb3485` has SHA-256
`102e56706771e3f443ec7e791989fdfd66da191027e39da0101165f5defdbab8`.
The coordinator rebuild is pending.

## Tranche 39 canonical replay schedules

**PARTIAL, UNVERIFIED.** The clean worktree at `aa6680b0a764` was
fast-forwarded to `07f2ac15339e`, the coordinator's PDF rebuild.
The proof and driver changes through `c3c5e1245` await bakkie. No Lean
command, build, installation or PDF rendering ran on xanthe.

### Scope of the tranche 38 receipt

The coordinator reports that the default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
returned 0 on bakkie at `aa6680b0a764` around 12:10 PST on 2026-12-26.
The logs at `~/projects/math/verify-20261226e/` recorded 207
`#print axioms` reports and zero `sorryAx`. This gives **VERIFIED PARTIAL**
for that subset. The 318-module inventory and 2,246 requests at that
revision were static counts. The default run omits the machine drivers.

### What a certificate fixes

Let $I$ have $n$ labels and a greedy core of size $0<h<n$. The proposed
[complete](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentComplete.lean) statement gives a common
list of cuts and a final duration passing both original Boolean checks
for the binary count. The proposed [previous comparison](#tranche-38-halt-times-and-the-quartic-exponent)
already gave the length of any accepted list as $q$, the number
of compatible orders. The new statement also constructs a list with
the following fields.

* The indices are exactly the valid trials among $0,\ldots,h^h-1$ in
  sweep order. Rejections still take ordinary transitions.
* The accumulator for trial $j$ is the natural sum of the contributions
  of all valid trials before $j$, including their census factorials.
* The first distance starts at the header. The others start at the
  compiled continuation of the preceding call. Each stops at the next
  interpolation entry. The adaptive program pays $3h+5$ additional
  transitions at each such distance. The final distance includes halt.

[Flow histories](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowHistory.lean) and the
[order sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderHistory.lean) carry the index list
backwards through the code. A [suffix](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentHistory.lean)
must work for every sparse representation of the same store.
Prepending an ordinary trace increases the distance to the next cut
or to halt. At an accepted trial the proof checks every incoming
stack, follows the adaptive dispatch to the common entry and prepends
a zero-distance cut. The checker writes only the interpolation word.
The actual factorial, addition, cleanup and readout code follows.

The [canonical test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentUnique.lean) checks both the
indices and the natural subtotals by sparse convolution. For any two
successes these determine the same incoming stores. Appending one
terminating suffix to both traces reaching the same store forces
equal durations by determinism. Induction fixes every distance and the
last segment. The proposed `canonical_existsUnique` covers the entire
record, including the output word.

[Accumulator values](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentValues.lean) explain why the
stronger test is necessary. The actual partial sum is at most the count
and fits in $w=n^2+2$ bits. Changing the first supplied subtotal by
$m2^w$ for any $m>0$ preserves its encoded word and both old checks.
The canonical check rejects that change. This is ambiguity in the
witness representation. It cannot change the accepted count.

The [search](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentSearch.lean) needs an input and fuel.
It reads the accumulator and observes the actual compiled entry labels
to obtain the distances, then validates the resulting schedule. Any
successful search gives the exact count and any two successes agree.
A proof that this particular search finds a schedule given sufficient
fuel remains open. Existence for the checker alone does not establish
that property of the search. The observer has no FPT time claim.

### How far literal replay can go

Let $L=n^2+n+1$. The [width factor](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean)
contains $2^{16(2h+1)^2}$. Hence the proposed [lower bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayBarrier.lean)
for each unmodified call is

$$
256\,\mathrm{scale}(h)^6 L^4\ge 2^{8+96(2h+1)^2}L^4.
$$

Every new matching edge contributes two fresh labels. Thus a proper
nonempty core has $h\ge2$, $n\ge3$ and $L^4\ge13^4>2^{14}$.
The proposed `proper_barrier` leaves both machines live at every fuel
through $2^{2422}$. The original always interpolates, even on the empty
poset, and `paired_barrier` leaves it live through $2^{104}$ on every
input. These statements concern the two specific implementations.

### Static and Python evidence on xanthe

* [check-machine.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) inventoried 326 modules
  and both drivers, including 2,293 distinct axiom requests and 534
  public sample proofs. The source scan found no proof placeholders,
  native decision calls or new axioms. The actual axiom union is pending.
* [check-system-records.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) compared
  13,120 subtotals and contributions with literal permutation fibres
  on all 4,474 labelled posets through five labels. The Python controller
  checks through four labels covered five empty cores, 102 nonempty
  full cores and 136 proper cores with algebraic interpolation.
* [check_segments.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py) predicted all seven
  schedules below. The two columns of ordinary steps omit the shared
  interpolation calls. The last column counts bits in the lower bound
  for the omitted steps. These numbers are Python results.

| Input | Calls | Count | Original ordinary steps | Adaptive ordinary steps | Floor bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| isolated | 1 | 3 | 4,810 | 4,821 | 2,423 |
| reverse | 1 | 3 | 4,837 | 4,848 | 2,423 |
| chain | 1 | 1 | 5,681 | 5,692 | 2,423 |
| twins | 1 | 12 | 9,323 | 9,334 | 2,426 |
| divisibility on 1 through 5 | 3 | 12 | 344,813 | 344,864 | 7,806 |
| three-two | 6 | 10 | 455,192 | 455,294 | 7,807 |
| three-three | 6 | 20 | 615,393 | 615,495 | 7,809 |

The divisibility example visits indices 27, 75 and 99 at subtotals
0, 4 and 8. The [Lean driver](lean/HasseCoverChecks.lean) now requests
independent searches on both controllers with one million ordinary
steps available to each. The seven positive searches receive no
expected schedule. Separate regressions use the isolated example to
check the final budget and one step less on both controllers and to
distinguish 0 from 2,048 at width eleven.

The [cost check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py) covered 94 bindings, 212
definitions and 50 polynomial differences. [check_flow.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py)
matched the nine shortcut clocks and two live prefixes. The
[interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py) and
[Lagrange](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py) models passed 502 subgrids,
12,369 minor polynomials at $h=2$ and 1,560 nested clocks. The
[reference counter](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py) passed 26
coefficient comparisons and 31 literal counts. All 12
[verification driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py) passed
using synthetic processes and receipts. Shell syntax passed `bash -n`.

### Outstanding bakkie verification

With the pinned dependencies available, use a fresh output directory
under an existing private `$work` directory on bakkie. From the root
of the checkout run

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

The default invocation covers 40 modules. The full driver compiles
all 326 modules with the repository pin, two workers, zero trust and
warnings as errors. It requests the [audit](lean/HasseCoverAudit.lean)
of all owned declarations with only `propext`, `Classical.choice` and
`Quot.sound` allowed, all 2,293 named reports, single-threaded kernel
replay in 21 batches, and the executable checks. The execution log must
include all 28 literal success messages, 14 ordered schedule and clock
rows, the shortcut and convolution rows, and the short reconstruction
and suffix. The short simulation has its own final evaluation command.

Preserve `summary.log`, `compile.log`, `audit.log`, `kernel.log`,
`execution.log` and both `inputs-*.json` snapshots in
`$work/objects/logs/`. The [driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
clears the ambient Lean path and records HEAD, SHA-256 hashes of
339 inputs and dependency observations. A mismatched checkout revision
blocks compilation. A change between the two snapshots invalidates
the run. Tracked package changes are logged. Libraries without a
resolvable checkout have unconfirmed pins. These observations alone
cannot certify the provenance of prebuilt libraries.

A successful segmented run would still leave literal execution through
unmodified interpolation and halt open. The full machine theorem and
this tranche remain **PARTIAL, UNVERIFIED** pending coordinator checks.

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) gives
the proposed width floor and replay scope on page four. SHA-256
`fedfe0149cceb67c64a5cc5e6c95dadbc751b3759e48c9af6e17c98e4cdd20bb`.
The [four-page PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) at
`07f2ac15339e` has SHA-256
`05389c3b9d7ffd41e8352fd696464c9d28698dfbc15e9ab0ab249c2c80de0186`.
The coordinator rebuild is pending.

## Tranche 38 halt times and the quartic exponent

**PARTIAL, UNVERIFIED.** This increment began at the clean PR head
`5aca082b36b0`. The checkpoint with the Lean sources and scripts is
`6abce49d1`. No Lean command, build, installation or rendering ran on
xanthe. All new proof statements below await compilation.

### What the previous build covered

The coordinator reports that the default [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
returned 0 on bakkie at `5aca082b36b0` on 2026-12-26 around 11:30 PST.
The log at `~/projects/math/verify-20261226d/` records zero errors,
207 `#print axioms` reports and zero `sorryAx`. This is **VERIFIED PARTIAL**
for those 40 modules. The preceding inventory of 311 modules and
2,208 distinct requests was static. Neither figure establishes
compilation of the controller or execution of the two drivers.

### Comparing the unmodified programs

Write $n$ for the number of labels, $L=n^2+n+1$ for the input length,
$h$ for the length of `Exec.core I`, $s$ for `Reader.scale h` and
$q$ for the cardinality of `Exec.candidates I`. Let $F=256s^6L^4$.
The new [proper_machines](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProperClock.lean)
statement for $0<h<n$ provides a common $t$ with

$$
qF<t,\qquad t_{\rm original}=t,\qquad
t_{\rm adaptive}=t+q(3h+5).
$$

For each program, every candidate word and every fuel supply, its TM2
output predicate holds exactly when the word is the canonical binary
count and the fuel reaches the indicated threshold. Both thresholds
include the header, cover selection, rejected trials, all grid and
solver calls, factorials, accumulation, cleanup and halt. Both have
quartic upper bounds for every valid cover bound $k$. The original
program alone has the strict lower bound on all inputs, including
the empty input (`paired_floor`).

* `fb23f1e62` counts the [successful visits](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderVisits.lean)
  by summing the validity indicator over the odometer. Insertion before
  the first strict successor gives a compatible permutation, so $q\ge1$
  even when $h=0$. A [comparison of runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowComparison.lean)
  tracks one actual duration, a lower bound per call, the number of
  calls and an additive difference per call. Giving a flow its own
  exit label followed by halt makes the ending store unique.
* `31e1b31e4` factors out the odometer and accumulator invariants. The
  [comparison of sweeps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderComparison.lean)
  uses the same tests and decrements in both runs. A rejected tuple
  contributes zero calls. Each valid tuple contributes one after the
  census has reached the same store in both runs.
* `4546bc7d0` and `22cdd1f7e` use the [exact size test](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreProbe.lean)
  in the [controller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseControllerComparison.lean).
  The empty test, size comparison and final branch add
  $1+(3h+3)+1$ steps before the same interpolation. The weighting
  and addition suffix starts from the same store, so its duration
  cancels. Reflection to TM2 excludes earlier outputs.
* Comparing these times to the [previous segment result](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentClock.lean)
  and cancelling $3h+5>0$ gives `Segment.calls_eq`. A successful paired
  witness has exactly $q$ cuts. This argument alone does not construct
  a witness or identify its tuple indices.
* `f36f31105` gives [stillRunning_iff](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLiveReplay.lean).
  Consuming all the fuel and retaining a control label is equivalent
  to being strictly below halt. `proper_live` shifts that boundary by
  $q(3h+5)$ for every fuel supply. Given successful segment checks,
  `Segment.outside_live` says that spending each entire ordinary budget
  on the corresponding uncut program leaves it live.

### Least exponent for the two fixed machines

In `b04730e5e`, [MachineTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineDegree.lean)
uses the target's alphabet maps and a primitive-recursive multiplier
$f(k)$ with a natural exponent $d$ on $L+1$. The proposed
`paired_degree` and `adaptive_degree` each characterize this predicate
by $4\le d$. The upper direction uses the existing transition bounds.
For the lower direction take one edge and $m+1$ isolated labels.
The cover number is one and $0<h\le2<m+3=n$. Since $q,s,L\ge1$,
both first accepting budgets exceed $qF\ge(L+1)^4$. Set $m=f(1)$.
Then $f(1)\le L+1$ and for $d\le3$ the proposed budget satisfies
$f(1)(L+1)^d\le(L+1)^4$, a contradiction. This direction even allows
an arbitrary multiplier and a choice between the two programs on
each input. It gives no lower bound on other algorithms.

### Evidence from xanthe

The following results come from static checks and Python models.

* [check-machine.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) found
  318 report modules, both drivers and 2,246 distinct axiom requests
  including 504 public sample proofs. The source scan found zero
  `sorry`, `admit` or `native_decide`. Actual axiom dependencies
  remain to be checked.
* `8eba495c0` extends [check_segments.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py)
  and [check-system-records.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py).
  Tuple ranks, permutations and projections of literal extensions
  agreed on all 4,474 labelled posets through five labels. For
  $q=1,2,3,4,5,6$ respectively the frequencies were
  1,395, 437, 1,298, 220, 667 and 457. The model checked all 136
  proper nonempty core cases through four labels.
* In the six examples below the two ordinary clocks omit the shared
  interpolation calls. Their difference equals $q(3h+5)$. The last
  column gives the bit length of the lower bound on the omitted
  transitions. At each ordinary budget the Python model of the
  uncut program was still in the first call.

| Input | $q$ | Count | Original ordinary steps | Adaptive ordinary steps | Bits in $qF$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| isolated | 1 | 3 | 4,810 | 4,821 | 2,423 |
| reverse | 1 | 3 | 4,837 | 4,848 | 2,423 |
| chain | 1 | 1 | 5,681 | 5,692 | 2,423 |
| twins | 1 | 12 | 9,323 | 9,334 | 2,426 |
| three-two | 6 | 10 | 455,192 | 455,294 | 7,807 |
| three-three | 6 | 20 | 615,393 | 615,495 | 7,809 |

* The [cost check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py) covered
  94 bindings, 212 definitions and 50 polynomial differences.
  [check_flow.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py) predicted nine shortcut
  clocks and compared proper-core prefixes at 50,000 and 49,989
  steps. [check_interpolation.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py)
  checked ten convolution rows, 502 subgrids and 12,369 minor polynomials.
  [check_lagrange.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py) checked 1,560 nested
  clocks. Its predicted reconstruction time is 201,957 for the
  shortened four-point case. On the unmodified three-label example
  the predicted reconstruction duration alone has 2,472 **bits**.
  The [counting model](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py) passed
  26 coefficient comparisons and 31 literal counts.
* `15a2eaa53`, `676ba6344` and `6abce49d1` add separate logs and stricter
  checks of the driver output. Eight [driver tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_verify_phases.py)
  passed with simulated commands and logs. They exercise independent
  phase failures, missing or duplicate messages and changes to clock
  rows. The audit test uses all 2,246 names and rejects inconsistent
  module totals, altered reports and forbidden axioms in synthetic
  output. `bash -n` passed on the shell wrapper.

### Pending verification on bakkie

From the repository root on the build host, with the pinned dependencies
available and `work` an existing private directory, use a **new**
object directory for this revision.

```bash
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
bash "$report/check.sh" --full "$work/objects"
```

The [full driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
records the Git revision and scoped status, toolchain
`leanprover/lean4:v4.35.0` and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. It compiles all 318
report modules in dependency order with `-j2 --trust=0 -DwarningAsError=true`.
A failed compilation blocks dependent modules and the three subsequent
phases. Once compilation succeeds, it attempts each of these phases
independently and requires all three to pass.

1. The [audit](lean/HasseCoverAudit.lean) must match all named requests
   exactly once. Its combined declaration audit may use only `propext`,
   `Classical.choice` and `Quot.sound`.
2. Single-threaded `leanchecker -v` replays the report modules in
   20 batches of at most 16 modules.
3. The [executable checks](lean/HasseCoverChecks.lean) must match
   all 27 literal success messages once, the 12 ordered segment and
   clock rows, the full shortcut clocks, convolution rows and the
   shortened reconstruction and suffix. The six schedules also check
   their tuple indices, the bit lengths above and uncut live prefixes.

Keep `summary.log`, `compile.log`, `audit.log`, `kernel.log` and
`execution.log` under `$work/objects/logs/`. The default 40-module
check remains available separately. Even a successful executable
driver run would leave literal execution through a complete unmodified
interpolation and halt open. Segment cuts, short runs and live prefixes
exercise different parts of the program. The full FPT formalization
remains **UNVERIFIED** pending the fresh build and audit.

The [TeX source](preprints/hasse-vertex-cover-fpt/paper.tex) now gives the
proposed difference and the one-edge family in its formal scope note.
Its SHA-256 is `89d1d8dd3f24ffb33de61c40d6ee9c20fe3485eaed86310355fe2c96ca553776`.
The unchanged [tranche 36 PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
has SHA-256 `e0ef401ed0e4f991593e527a149d910bf14067abd7c72f1510f2abbb5c032ab5`.
The coordinator rebuild is pending.

## Tranche 37 replay and transition counts

**PARTIAL, UNVERIFIED.** The worktree was clean at `f598718f711a`.
It fast-forwarded to the PDF-only commit `3693e1acb419` before this
increment. No Lean command, build, installation or rendering ran on
xanthe. All new Lean statements below await compilation.

### Scope of the bakkie receipt

The coordinator reports that [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh) succeeded
at `f598718f711a` on 2026-12-26, with exit code 0, 207 axiom reports,
zero `sorryAx` and a clean scoped search. The logs are on bakkie under
`~/projects/math/verify-20261226c/`. The script explicitly enumerates
40 modules. It omits the controller, sample solver, replay and full
machine audit. The tranche 36 result is **VERIFIED PARTIAL** within
that scope. The complete proof of the machine bound remains open.

### Which transitions are counted

* `41d98f44c` locates a [subflow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlowSite.lean) by
  following the compiler's sum tags. Its [two placements](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolationSite.lean)
  identify the original grid entry test and the continuation into the
  factorial loop. A witness supplies neither label.
* `11e768feb`, `b1a79a631` and `51bccf439` implement [segment replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentReplay.lean).
  Each cut gives an ordinary step count, tuple index and incoming
  accumulator. Replay starts at the header with the encoded word,
  spends exactly the stated steps and compares the live label and
  every stack with the reconstructed store. This includes the original
  comparison table, tuple, census, width, accumulator and all scratch
  stacks. A [sparse word count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSparseReplay.lean) uses
  only allowed letters of positive remaining population. Its cast to
  the rationals agrees with convolution at zero. Only the output stack
  changes at the cut. The last ordinary segment must consume all its
  fuel, halt and leave the expected output with every other stack empty.
* `d4a169ba3` replaces uniform loop charges by [sums of individual
  durations](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFilter.lean) for the [Lagrange flow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrange.lean).
  For $a$ retained points of width $W$, inner pass $(i,j)$ charges
  $3\min(i+1,j+1)+3$ for comparison. The diagonal drops the index.
  Every other pass reads record $j$ and multiplies the pair. The final
  division uses the two actual signs. `lagrangeFlow_exact` gives the
  duration and `lagrangeTicks_le` recovers the old budget.
* `3248bf466` carries the [multiplication count](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrangeTime.lean)
  through [evaluation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEvaluation.lean) and the
  [unmodified interpolation flow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolationReplay.lean).
  The $a(a-1)$ off-diagonal products plus one product per term give
  $a^2$ actual pair multiplications at $4W^2+26W+22$ steps each.
  With $s=\mathrm{Reader.scale}(h)$, $W=8(s(n+1))^3$, $a\ge n+1$
  and $L\le(n+1)^2$, every such call costs at least
  $4a^2W^2\ge256s^6L^4$. This strengthens the old lower bound on an
  allowance. It concerns this implementation only.
* `e8d3c0e39` [reflects compiled steps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineCutoff.lean)
  back to stack traces. A halted configuration has no successor.
  `Replay.machine_iff` therefore compares the Mathlib output predicate
  with the Boolean replay test for every budget and proposed output.
  Suppose the [two segment checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentClock.lean)
  succeed on the same $q$ cuts with word $y$. Write $B$ for the
  original program's ordinary steps including header and halt.
  `Segment.both_machines` gives $y=\mathrm{encodeCount}(\mathrm{count}(I))$
  and a single first accepting budget $t\ge B+q\cdot256s^6 L^4$.
  The adaptive budget is exactly $t+q(3h+5)$. The two clocks include
  the same unknown call durations. No upper estimate is substituted
  for one of these durations. The theorem assumes a successful check
  and does not assert that schedules have been produced for every input.

### Audit of labels and encoded bits

`23b1b81f2` extends the [polynomial checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py).
The previous check treated the local cost inside a level as an
independent allowance. This could hide a dependence on $n$ inside
a purported parameter factor. The new check follows the index, dot
product, row access, scaled entry, pair, record traversal and system
factors through their actual cost fields. The index and dimensions
depend on $h\le2k$. The active population can grow with $n$, and the
sum of the core label numbers is charged at $nh$. No label-count
variable survives in the resulting parameter factor.

The header supplies $n$. The width has degree three in $n+1$, local
entries and determinants degree six, levels and a recursive frame
degree seven, and the sample sweep and controller degree eight.
The cost outside the order loop is $9n^2+9n+27$. Only after composition
does the [size conversion](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInputClock.lean) use
$4L-3(n+1)^2=(n-1)^2$ and $8(L+1)-7(n+1)^2=(n-3)^2$.
The script passed 94 bindings and fields, 212 source definitions and
50 polynomial differences with 11,316 nonzero coefficients. It still
relies on the mathematical dimension bounds, monotonicity, determinant
estimate and reachability of the stated frames. It cannot establish
the Lean proofs or primitive recursiveness.

### Executed here with Python

`3d06e2051` adds [a second model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_segments.py) which
partitions literal permutations by the induced order on the greedy
core. It checks each incoming store, the sparse coefficient against
the sample polynomial at zero, and the factorial-weighted contribution
against the size of its fibre. Both controllers passed on all 136
proper-core cases through four labels. Across all sizes the [record
checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) covered 4,474 labelled posets.
The following clocks **exclude interpolation**. They count ordinary
transitions in the Python model.

| Input | Calls | Original | Adaptive | Answer |
| --- | ---: | ---: | ---: | ---: |
| Edge and one isolated label | 1 | 4,810 | 4,821 | 3 |
| Reversed edge and one isolated label | 1 | 4,837 | 4,848 | 3 |
| Three-label chain | 1 | 5,681 | 5,692 | 1 |
| Edge and two isolated labels | 1 | 9,323 | 9,334 | 12 |
| Disjoint chains of lengths 3 and 2 | 6 | 455,192 | 455,294 | 10 |
| Disjoint chains of lengths 3 and 3 | 6 | 615,393 | 615,495 | 20 |

`eb17839ca` checks the [closed Lagrange clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_lagrange.py)
against 1,560 nested sums, with both signs varied and both bounds checked.
The sum of $\min(i+1,j+1)$ over the square is $\sum_{u=1}^a u^2$.
Each record is read once outside and $a-1$ times inside. The calculation
reproduced the two previously reported timings of 28,576 and 147,857.
It predicts 201,957 steps for the four 40-bit records on the short grid.
For the original edge with one isolated label, point 1 alone fails
among 60,555,268 candidates. The **number of cells** in a word has
1,210 bits. With 60,555,267 retained records the predicted Lagrange
duration has 2,472 bits (745 decimal digits beginning 1139969847565977).
This is arithmetic on lengths. It excludes the grid, solver and controller.

The existing checks also passed nine shortcut clocks, the prefix
comparison, ten convolution rows, 502 subgrids, 26 reference coefficient
comparisons and 31 literal counts. Two synthetic fixtures tested the
log parser. It rejected 69 altered replay logs and five altered audit
logs. No synthetic result counts as Lean evidence.

### Reproduce and complete the verification

From the repository root, these commands need Python only.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
for script in check-machine check-time-bounds check_flow check_interpolation check_segments check_lagrange le-vertex-cover-fpt check-system-records
do
  python3 -B "$report/$script.py" || exit 1
done
```

The static check covered 311 modules and both drivers, 2,208 distinct
axiom requests and 484 public sample proofs. A literal search of the
313 Lean files found zero `sorry`, `admit` or `native_decide` occurrences.
These are source counts. The [combined audit](lean/HasseCoverAudit.lean)
has yet to produce an axiom union for this revision.

On bakkie use a clean checkout with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `work` to fresh
private scratch outside the checkout. From the repository root in Bash run

```sh
set -o pipefail
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

Require fresh objects at `-j2 --trust=0 -DwarningAsError=true`, the
two drivers, all named reports and a combined axiom union contained
in `propext`, `Classical.choice` and `Quot.sound`, followed by
single-threaded `leanchecker -v`. The [execution driver](lean/HasseCoverChecks.lean)
now also requires all six schedules, rejection of nine altered
witnesses, the four emitted records on the shortened path and its
exact Lagrange clock, return store and 2,656-step suffix. The 500,000,000
cutoff is simulator fuel. Neither the accelerated schedules nor the
shortened grid execute unmodified interpolation through halt. That
experiment and full verification of the FPT theorem remain open.

The coordinator built the [tranche 36 PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
with two successful pdfTeX passes. SHA-256 is
`e0ef401ed0e4f991593e527a149d910bf14067abd7c72f1510f2abbb5c032ab5`.
The four pages, title, subject and page 4 text were checked without
rendering. The updated [TeX](preprints/hasse-vertex-cover-fpt/paper.tex)
gives the unreduced bit bound and the implementation-specific cost of
reconstruction. A coordinator rebuild and layout check are pending.

## Tranche 36 interpolation and input length

**VERIFIED PARTIAL for the 40-module check.** See the
[coordinator receipt](#scope-of-the-bakkie-receipt) above. The following
historical record describes the state before that receipt and the PDF
rebuild. The tranche began at `d8ad332c3287` and included the PDF-only
change `bcfdb8c26`.

### Proposed comparison from samples to output

* `3d805949a` and `6dc45f46e` add [direct convolution](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConvolutionReplay.lean).
  For a list of slots, end the first slot or consume one available
  letter and stay there. Either step decreases the sum of the slot
  count and remaining population by one. With no slots, only the
  zero population succeeds. Equation (C) identifies this computation
  with the coefficient for the indicated subset of slots.
* `sample_point` compares the result with `Exec.point` at each retained
  node. At a rejected node only the convolution is used. Its value is
  polynomial in the perturbation of degree at most the population mass.
  Thus `recover_on` can use any larger set of distinct rational nodes.
  For the recursive evaluator `recover_subset` requires that the set
  also lie inside the retained grid. Taking the entire retained set
  compares the production value with interpolation by convolution on
  $1,\ldots,n+1$. After weighting by census factorials and summing over
  compatible orders, `bits_eq` specifies the binary result directly on
  the encoded input. This independent check can take exponential time.
* `1f106e854` generalizes the [sweep contract](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepBound.lean)
  to accept any proved numerator function. The [application](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInterpolationReplay.lean)
  uses the convolution to specify the numerator with pending points
  and older records, then the complete record stack in Lagrange order
  and the returned word. The production flow still builds its grid
  and unary width. No short-grid assumption enters its time bound.
* The [halt comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplayCutoff.lean)
  runs two purported traces with the same total fuel, the sum of their
  lengths. Unused fuel determines the halt time and equality of stores
  gives the same output. For each program and input,
  `pairedReplayBound` and `adaptiveReplayBound` propose one $t$ such that
  replay accepts a word at fuel $u$ exactly when $t\le u$ and the word
  is the independently computed answer. The same $t$ works for every
  valid cover bound. Computing a check word costs no machine transitions
  because the observer runs separately.

### Which size is charged

The [input clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseInputClock.lean)
uses the decoded header $n$ in the eighth power and the entire Boolean
list length $L$ in the fourth power. Write $x=n+1$. The exact slack is

$$4L-3x^2=(n-1)^2,\qquad 8(L+1)-7x^2=(n-3)^2.$$

Both ratios attain equality, including the second at the three-label
proper-core example below. Taking fourth powers gives
$81t\le256 C(k)L^4$ and $2401t\le4096 C(k)(L+1)^4$. The existing
integer multipliers 4 and 2 therefore still suffice. This conversion
uses no inequality between $n$ and $k$. The full-core shortcut can
charge $n^n$ to the parameter because $n=h\le2k$ on that branch only.

There is also a lower bound **on the interpolation allowance**. With
$a$ retained points and pair width $W=8(sx)^3$ at $s=\mathrm{scale}(h)$,
the two multiplication charges at each of the $a^2$ passes give

$$\mathrm{lagrangeCost}(a,W,n^2+2)\ge4a^2W^2\ge256s^6 x^8\ge256s^6 L^4.$$

Here $a\ge n+1$ comes from the nonzero exceptional polynomial and
$L\le x^2$. This explains the fourth power in the present budget.
The budget even allows multiplications on skipped diagonal passes.
It provides no lower bound on observed runtime or other algorithms.

### Exact Python checks

`00e6901e1` extends the [flow interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py)
with a separate [algebraic calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_interpolation.py)
for `pairedInterpolation`. The calculation reads the unary grid and
width builders by stack length. At $h=2$ the ten inactive columns
contain every smaller restricted alphabet. Cofactor expansion gives
12,369 nonconstant ordinary and augmented minor polynomials. Only
$t=1$ fails, for two minors. For a polynomial with leading coefficient
$b$, a positive root is at most the sum of absolute lower coefficients
divided by $|b|$, by leading-term dominance. This exhausts the positive
integer roots without scanning $G=n+60{,}555{,}265$ nodes. At $h=0$
all $G=n+49$ nodes pass.

The model forms the sample polynomial $P$ over the integers. On
$1,\ldots,G$ the weight at zero is $(-1)^{t-1}\binom Gt$. If $E$ is
the set of omitted nodes, multiply $P(t)$ by $\prod_{e\in E}(e-t)/e$.
This cancels the unwanted factors on retained terms and zeros all
omitted terms. The new degree is below $G$. In the Newton basis at 1
the weights sum by

$$\sum_{t=1}^G(-1)^{t-1}\binom Gt(1+z)^{t-1}
    =\frac{1-(-z)^G}{1+z}.$$

The coefficient of $z^j$ is $(-1)^j$ for $j<G$, so the alternating
sum of forward differences computes the full interpolation. Literal
rational sums agreed on all 502 nonempty subgrids for $1\le G\le8$.
The model also checked direct series values at small points, the middle
and the far endpoint for $h=2$, and at every node for $h=0$.

The [record checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py)
passed on 4,474 labelled posets through five labels. For the 243 through
four labels there are 5 empty, 102 positive full and 136 proper cores.
For all 136 proper cases, both parsed controllers resumed after the
algebraic call, applied factorials, accumulated, cleaned up and halted
with the subset count as their only stack content. There were 20 distinct
censuses. The adaptive outer clock was 11 transitions longer in each
case. **This excludes the interpolation call.** The algebraic summary
does not execute the unary stacks, recursive bank or divider.

`9a62a090c` also compares the [recursive rational solver](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py)
with the polynomial at every short retained node and at $G$ in two
proper-core examples, 11 samples in all. The second case needs a
successor solve of order $6\binom82=168$.

| Input | $G$ | Bit length of $W$ | Short nodes | Unreduced pair | Final count |
| --- | ---: | ---: | --- | ---: | ---: |
| Edge and one isolated label | 60,555,268 | 1,210 | 2–5 | 432 / 144 | 3 |
| Edge and two isolated labels | 60,555,269 | 1,210 | 2–6 | 497,664 / 82,944 | 12 |

In the first case $P(t)=3+1039t+86760t^2+1634820t^3$. In the second,
the coefficient is six and the two isolated labels contribute $2!$.
The table reports the bit length of the **number** of unary width
cells. Even the smaller of these allocations cannot be materialized
in the test. No unmodified proper-core stack execution through halt
has been observed.

### Reproduction and pending checks

From the repository root, the following commands run without Lean.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
for script in check-machine check-time-bounds check_flow check_interpolation check-system-records le-vertex-cover-fpt
do
  python3 -B "$report/$script.py" || exit 1
done
```

* The [static checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  accepted the dependency order of 305 modules and both drivers, with
  2,177 distinct axiom requests including 474 public sample proofs.
  A literal scan of the 307 files found zero occurrences of `sorry`,
  `admit` or `native_decide`. Axiom output remains pending.
* The [cost checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
  passed on 47 size bindings and fields, 202 definitions and 45 polynomial
  differences with 2,778 nonzero coefficients. The size and interpolation
  checks rejected eight in-memory changes to widths, exponents or ports.
  The original reference tests passed 26 coefficient comparisons and
  31 literal extension counts.
* `60a07b9e1` extends the [execution driver](lean/HasseCoverChecks.lean)
  and log checker. In addition to the nine predicted clocks and both
  prefixes from tranche 35, require ten convolution rows with grid size,
  bit length of $W$, last sample, coefficient and final answer. Also
  require a shortened proper-core run from the header through halt with
  all other stacks empty. This substitutes $G=5$, mask $0,1,1,1,1$ and
  $W=40$ in the three-label case, keeping the dispatch, sample solver,
  Lagrange flow and controller. The 500,000,000 transition cutoff is
  simulator fuel only. A synthetic log passed and 52 altered versions
  failed. These fixtures supply no Lean timings.

For tranches 29–36 use a clean checkout on bakkie, Lean 4.35.0 and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `work` to a fresh
private scratch directory outside the checkout. From the root in Bash run

```sh
set -o pipefail
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

Require the clean revision, all 305 fresh objects at
`-j2 --trust=0 -DwarningAsError=true`, both drivers, matching axiom
reports, a declaration union contained in `propext`, `Classical.choice`
and `Quot.sound`, the executable checks and single-threaded
`leanchecker -v` replay. Until then the complete machine proof and FPT
bound remain open.

`00d9973ba` updates the [page 4 note](preprints/hasse-vertex-cover-fpt/paper.tex)
and selects the metadata command by TeX engine. The four-page
[PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) at `bcfdb8c26` was built
by pdfTeX and still has the tranche 35 note. Text extraction reports
an unknown `docinfo` operator. The coordinator's [rebuild](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
should check title and subject, clean text extraction and four-page layout.

## Tranche 35 full core dispatch and clocks

**PARTIAL, UNVERIFIED.** This pass began at clean PR head `cac69843adeb`.
The latest Lean edits are at `2192fda33`. The [tranche 28 receipt](#scope-of-the-previous-receipt)
covers 40 modules at `df15de0fee4e`. No Lean command, installation, build
or PDF rendering ran on xanthe. The following results separate proposed
proofs, Python checks and outstanding verification.

### A nonempty core that needs no interpolation

* `f00b4ff6b` and `2192fda33` give the [order calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullOrder.lean).
  If $h=n$, a valid tuple lists every label exactly once. Restriction
  to that list fixes every extension. Each surviving order therefore
  has a singleton fibre. The order term is the product of the word
  coefficient and the census factorials. Both are natural numbers,
  so a term of one forces the coefficient to be one. `fullCore_count`
  identifies the answer with the number of compatible core permutations.
* `a60a3034a` adds a [unary comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreProbe.lean) to
  [adaptiveMachine](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean). The machine tests
  $h=0$ first, including when $n=0$. Otherwise it compares `loop .size`
  ($h$) with `loop .width` ($n$), restores both counters and pops the
  result. This costs $3\min(h,n)+4$ after the initial test. If $h=n>0$
  it writes the word for one in $n^2+2$ bits. If $0<h<n$ it enters the
  original paired interpolation with every stack restored. The census,
  factorials, accumulation, cleanup and readout remain common.
* `ea7e9aacc` proposes [fullBudget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullTime.lean) and
  [adaptiveReplay_full](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseControllerReplay.lean). Substitute
  $h=n$ and bound the sum of the label indices by $n^2$. The budget is
  $P(n)+n^n Q(n)$, charging all trials, including rejected tuples.

$$P(n)=42n^5+75n^4+116n^3+91n^2+56n+51,$$

$$Q(n)=2n^6+28n^5+64n^4+258n^3+343n^2+419n+238.$$

Coefficient comparison gives $P(n)\le 51L^3$ and $Q(n)\le 238L^3$.
Only for $h=n$ do we use $n=h\le 2k$ to replace $n^n$ by $(2k)^{2k}$.
With $0^0=1$, the budget at $n=0$ is 289. The first test selects
the tighter empty-core budget of 285 there.

### Audit of the uniform bound

Put $N=n+1$. The empty and positive full branches charge $3n^2+11$
and $3n^2+3n+15$ respectively for the tests and the word. Each fits
$11N^2$ on its own domain. The positivity condition matters at zero.
The proper core adds $3h+5\le 3n+5$ before interpolation. Thus the
[uniform argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean) still adds 11 to
the paired round multiplier before `Ctrl.ordFactor` and 27 for the
outer work. It proposes `adaptiveCountingTime : BooleanTime 4` and
`adaptiveCountingFPT` for the [original target](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

`bb10e2713` extends the [cost checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
from the [stack assignments](#checking-label-count-against-input-length)
through the entire sum. It keeps $n$ independent of the parameter
factors. Let $G=cN$ bound the grid size plus one and $W=8s^3N^3$
bound the pair width. Here $c,s$ and the setup, depth, level and grid
multipliers $a,d,b,g$ depend only on the cover bound.

| Stage | Expression checked before converting units |
| --- | --- |
| Preparation | $a+12W$ |
| Recursive solver with wrappers | $T=d(W+bN^7+1)+3+4\cdot4096W^2N+1$ |
| Sweep rounds | $128G^2W+GT$ |
| Cleanup and grid construction | $10(c^2N)^3+gN^3$ |
| Lagrange sum | $2^{12}G^2(W+G)^2$ |
| Order loop and halt | Add the branch allowance, factorials, order tests and cover scan, then $9n^2+9n+27$ outside the loop |

The summed polynomial has degree eight in $n$ and the resulting
multiplier has no $n$ variable. Only at the end does the checker use
$L=n^2+n+1$, testing both $4C(k)L^4$ and $2C(k)(L+1)^4$ against the
total. I found no use of the full bit length as the label count.
The check assumes the projections, monotonicity and bounds on core size,
depth, levels, width and grid size. Degree checks leave parameter powers,
finite sums and division symbolic. Lean must still establish those
assumptions and the machine trace.

### Local checks and predicted clocks

Run from the repository root with Python assertions enabled.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-time-bounds.py"
python3 -B "$report/check_flow.py"
python3 -B "$report/check-system-records.py"
python3 -B "$report/le-vertex-cover-fpt.py"
```

* The [static audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) matched 301 report modules
  and both drivers. The [audit driver](lean/HasseCoverAudit.lean) requests
  2,140 distinct axiom reports including 461 public sample proofs. A literal
  scan of all 303 files found zero occurrences of `sorry`, `admit` or
  `native_decide`. No axiom output is available from this pass.
* The cost checker examined 46 size bindings and fields, 202 definitions
  and 42 polynomial differences with 2,743 nonzero coefficients. It
  rejected 21 in-memory changes to the costs, sizes or wiring.
* `6bc0f5b29` adds a [Python interpreter](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_flow.py) for
  97 selected definitions. It reads the flow expressions and unary
  instruction trees, with separate models of register maps, matrix
  queries and arithmetic. It checks the answer, the absence of other
  stack contents, the tuple count and the cutoff one step before halt.
  **All clocks below are Python predictions. No Lean execution took place.**

| Input | Count | Predicted transitions | Budget |
| --- | ---: | ---: | ---: |
| Antichain 0 | 1 | 168 | 285 |
| Antichain 1 | 1 | 388 | 872 |
| Antichain 2 | 2 | 994 | 5,087 |
| Antichain 3 | 6 | 2,577 | 23,256 |
| Antichain 4 | 24 | 6,268 | 78,161 |
| Antichain 5 | 120 | 13,978 | 210,320 |
| $0<1$ | 1 | 2,627 | 30,239 |
| $1<0$ | 1 | 2,629 | 30,239 |
| $0<1$ and $2<3$ | 6 | 306,373 | 19,824,835 |

`31c28c9a8` extends the [record tests](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py).
On the 243 labelled posets through four labels the interpreter reached
halt on 5 empty cores and 102 nonempty full cores. All answers agreed
with subset counting. On the other 136 inputs it found the same stacks
as the original controller at the first grid call, 11 transitions later.
Here $h=2$ and there is one compatible core order. The fuel used to reach
that call makes no claim about the remaining runtime.

For the 20 distinct censuses at those calls, direct series multiplication
at zero agreed with interpolation from $n+1$ points $2,\ldots,n+2$.
Each point passed the minor checks on the ten inactive columns.
Multiplying by the census factorials reproduced every subset count.
This calculation bypasses the recursive stack solver. Further regressions
passed on 4,474 labelled posets through five labels, 715 samples across
13 full empty-core grids, 115,532 paired entries and 16,900 conversions.
The [original replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py) passed 26 coefficient
comparisons and 31 literal counts.

### Pending bakkie verification

The [Lean driver](lean/HasseCoverChecks.lean) requests all nine runs
from the header, including the 256 trials and six successes for the
two disjoint chains. Each case checks the full store, rejects a wrong
word and a dirty scratch stack, then tests the last transition separately.
The log checker compares all nine rows with the Python predictions.
It rejected 23 altered synthetic logs. Two additional checks are prefixes.

* For an edge and an isolated label, compare every stack at 50,000
  adaptive transitions and 49,989 original transitions. The Python model
  matched in the grid power builder with eleven types and six slots.
* For the empty poset, run the original controller for 1,700,000
  transitions and check the 49-point grid, mask, scale 66,283 and
  intermediate unary square.

A complete run with $0<h<n$ through the original grid, recursive
solver, interpolation and halt remains untested. The two prefixes
cannot establish that result. The full FPT proof remains unverified.

For tranches 29–35 use a clean checkout on bakkie with Lean 4.35.0 and
Mathlib `56a00585`. Set `work` to a fresh private scratch directory
outside the checkout. From the repository root in Bash run

```sh
set -o pipefail
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

Keep the revision, clean scan and log. Require 301 fresh compilations
with `-j2 --trust=0 -DwarningAsError=true` and both drivers, all 2,140
matching axiom reports and a declaration audit using only `propext`,
`Classical.choice` and `Quot.sound`. Require the nine measured clocks,
both prefixes and single-threaded `leanchecker -v` replay.

`21959b0eb` updates the [page 4 TeX note](preprints/hasse-vertex-cover-fpt/paper.tex),
both READMEs and the catalogue. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
still carries the tranche 24 note pending the coordinator's
[cached rebuild](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
and layout check.

## Tranche 34 empty core dispatch and replay

**PARTIAL, UNVERIFIED.** Work began at the clean PR head `3feab96bda4d`.
All Lean changes through `001465b9d` await bakkie. The [tranche 28 receipt](#scope-of-the-previous-receipt)
covered 40 modules at `df15de0fee4e`. No Lean command, build, installation
or PDF rendering ran on xanthe.

### How the program selects a branch

The [original pair width](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean)
on an antichain is $8(66283(n+1))^3$. Even at $n=0$ the width stack
alone would require 2,329,680,994,297,496 unary cells. This explains
why the previous end-to-end simulations substitute small builders.

* `52128476b` gives the [empty-core calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyOrder.lean).
  If the greedy core is empty, any strict comparison would give a Hasse
  edge missed by the cover. Every permutation is therefore an extension.
  The one order has census $[n]$. Its contribution is $n!$, so division
  by the census factorial gives coefficient one, including at $n=0$.
* `e20040df3` adds [adaptiveMachine](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean).
  It inspects the computed core length before grid construction. The
  empty branch writes one at width $n^2+2$. The nonempty branch executes
  the original paired interpolation. Both paths use the same census,
  factorials, accumulation, cleanup and binary output code. The only
  input is the encoded poset. The original `pairedMachine` remains available.
* `93e021d64` gives [candidate transition bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchTime.lean).
  Let $N=n+1$ and $L=n^2+n+1$. On the empty branch the test and word
  builder cost $3n^2+11\le 11N^2$. The other branch adds one transition.
  Increasing the round multiplier by 11 before applying `Ctrl.ordFactor`
  gives a primitive-recursive factor $C(k)$ including the outer allowance
  of $27N^2$. The proposed budget through halt fits $C(k)N^8$, hence
  both $4C(k)L^4$ and $2C(k)(L+1)^4$ for every valid cover bound $k$.
  `adaptiveCountingTime` and `adaptiveCountingFPT` target `BooleanTime 4`
  and the unchanged [original proposition](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean).

For cover number zero, set $h=0$, the index sum to zero and $0^0=1$.
The total budget then simplifies to the polynomial below. Actual
transition counts may be smaller.

$$44n^5+79n^4+147n^3+160n^2+157n+285 \le 285(n+1)L^2.$$

### Checking label count against input length

I found no substitution of the encoded length for the label count
in the [quartic argument](#audit-of-the-quartic-exponent). The names
on the stack bus require care. The [header](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePorts.lean)
copies only true header bits. The false delimiter leaves the $n^2$
table bits on `source`. The [loop and layout](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepMount.lean)
use the following assignments.

| Value | Controller stack | Loop | Grid |
| --- | --- | --- | --- |
| Label count $n$ | `Port.size` | `width` | `Nv` |
| Core length $h$ | `slot core` | `size` | `H` |
| Table of $n^2$ bits | `Port.source` | `table` | Read by the order and census stages |

The grid adds $n+1$ to a core-dependent allowance. The pair width
builder multiplies the core scale by $n+1$ before cubing. Recursion
depth uses the number of types, a function of $h$ alone. The level
budget uses $n$. The count of retained samples uses the cardinality
of `Vertex I`, which equals $n$. The output and factorial words use
$n^2+2$ bits. Only after summing all stages does the proof use the
length of `encodeInput I` to convert the exponent.

### Checks run on xanthe

Run from the repository root with assertions enabled.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-time-bounds.py"
python3 -B "$report/check-system-records.py"
python3 -B "$report/le-vertex-cover-fpt.py"
```

* [Static audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) matched 298 standalone
  modules and both drivers. The [audit file](lean/HasseCoverAudit.lean)
  requests 2,123 distinct axiom reports including 450 public sample
  proofs. A literal scan of both report trees and both drivers found
  zero occurrences of `sorry`, `admit` or `native_decide`. There is no
  axiom output for this revision.
* `12d28ca9d`, `db5b3d500` and `001465b9d` extend the [cost checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
  to 25 size bindings and fields, 188 definitions and 27 polynomial
  differences with 936 positive nonzero coefficients. The empty-core
  grid has $n+49$ points. Separate checks on the branch and outer
  allowances prevent surplus in the previous round bound from hiding
  an undercharge. Eighteen in-memory edits to the sizes, wiring and
  costs were rejected. These lexical and arithmetic checks assume
  the stated projections, monotonicity and core bounds. They leave
  parameter-only powers, finite sums and division symbolic in degree
  checks. They cannot establish reachability or the Lean inequalities.
* `cf750813b` extends the [record model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py).
  For all 4,474 labelled posets on zero through five labels the greedy
  cover was empty exactly when subset counting returned $n!$. On
  antichains of sizes zero through twelve, all 715 samples across the
  thirteen full grids passed the minor tests. The recurrence, direct
  multiplication and two-slot sum agreed at every sample. Exact
  interpolation at zero gave one on each grid. Other checks passed
  for 115,532 paired entries, 1,516 replacements, 320 positive frames,
  2,000 cost pairs and 16,900 size conversions. The [original replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py)
  passed 26 coefficient comparisons and 31 literal counts.

### Machine checks awaiting bakkie

`ac9fee13d` adds [sparse stack replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStackReplay.lean).
The proposed `replay_iff` relates acceptance to a halted trace within
the fuel limit. `replay_outputs` transfers the consumed fuel to TM2.
`1ae432156` connects [both controllers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseControllerReplay.lean)
to that observer. `9bfb8de64` makes the stack updates and halt check
explicit. The [executable driver](lean/HasseCoverChecks.lean) specifies
the following checks. **None has run on this revision.**

| Input | Program and expected observation |
| --- | --- |
| Antichains, $0\le n\le5$ | Run `adaptiveCode` from the header through halt with its polynomial budget and no substituted builders. Check the entire store, replay one transition short, then consume the last transition. Reject a wrong output and a write to `work 511`. |
| Two-label chain | Compare every stack after 50,000 adaptive transitions and 49,999 original transitions. Both should be in grid construction with eleven types, six slots and the same census. |
| One-bit empty poset | Run the original `pairedCode` for 1,700,000 transitions. Check its 49-point grid and mask, scale 66,283 and the stacks used in the unary square, before pair width allocation. |

The prefix windows use the earlier isolated grid measurement of
758,147 transitions and the flow contracts. They predict where to
look. Neither prefix covers a full run through interpolation and halt.
The older short-grid cases remain separate. The log parser rejected
eight synthetic errors, including missing clocks, a wrong count, a
budget overrun and missing prefix messages. No synthetic clock counts
as evidence of execution.

For tranches 29–34 use a clean checkout on bakkie with Lean 4.35.0
and Mathlib `56a00585`. In Bash, set `work` to a fresh private scratch
directory outside the checkout. From the repository root run

```sh
set -o pipefail
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

Keep the revision, clean scan and build log. Require all 298 fresh
compilations with `-j2 --trust=0 -DwarningAsError=true`, both drivers,
2,123 matching axiom reports, the union of all axiom dependencies
contained in `propext`, `Classical.choice` and `Quot.sound`, six actual
halt clocks within budget, both prefix checks and single-threaded
`leanchecker -v` replay. Resolve failures before changing the status.

`a3bdfd39d` updates the [page 4 TeX note](preprints/hasse-vertex-cover-fpt/paper.tex)
and both READMEs. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
still shows tranche 24 pending the coordinator's [cached rebuild](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
and layout check.

## Tranche 33 full machine trace

**PARTIAL, UNVERIFIED.** The worktree and PR branch started clean at
`e10a23397e1a`. The [tranche 28 receipt](#scope-of-the-previous-receipt)
covers 40 modules at `df15de0fee4e`. No Lean command, installation,
build or PDF rendering ran on xanthe. All new proof statements and
execution checks below await the combined bakkie run.

### One program and one time bound

* `57521f850` adds [Flow.wrap_word and Trace.outputs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFramedTime.lean).
  The header costs $n+1$ including its delimiter. On a returned word
  of width $w$, trimming the padding and copying the remaining bits
  together consume $w$ transitions. The empty-stack test that halts
  costs one more. The same trace supplies the TM2 step count.
* `30d89700c` extracts constructors for [interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePoints.lean),
  [factorial weighting](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStage.lean) and [accumulation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConsumer.lean)
  from the existing existence proofs. The old and new arguments share
  the [stack disjointness proofs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean).
* `4db386ab4` fixes the executable [pairedMachine](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedController.lean)
  and its entry label. The candidate `pairedBody_eq` identifies the
  concrete program with the one obtained from the stage contracts.
  `pairedTrace` starts at the first input bit and ends with just the
  canonical count on the output stack. It takes no cover, program,
  parameter or precomputed table as input.
* `f9d1e96c3` adds [pairedTrace_bounds](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTime.lean).
  It chooses **one** transition count before quantifying over all
  valid cover bounds $k$. The argument keeps the controller in label
  count throughout. It shares the sample estimates with [tranche 32](#tranche-32-transition-bounds)
  and does not use its conversion back from the encoded length.

### Audit of the quartic exponent

Write $N=n+1$, $L=n^2+n+1$ and $h$ for the size of the greedy core.
I found no hidden use of $L$ in place of $n$ in the proposed derivation.
The following bounds allow a different primitive-recursive factor in $k$
at each stage.

| Quantity | Dependence on $N$ | Reason |
| --- | ---: | --- |
| Core size and order trials | Constant | $h\le 2k$. The controller tries $h^h$ tuples, including one when $h=0$. |
| Core index sum and matrix length | Linear and quadratic | The sum of the numeric label indices is at most $nh$, and the matrix uses $n^2$ bits. Both costs enter the [order budget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseController.lean). |
| Grid size, grid work and pair width | 1, 3 and 3 | The grid and pair width use the unary label count. The minor orders and the offset box depend only on the core. |
| Paired entries and determinants | 6 | The index decoding allowance depends only on the core. Quadratic word work uses the cubic pair width. |
| Sample, including recursive calls | 7 | The level count is at most linear. The frame cost is jointly affine in width, child cost and local continuation. Depth and branching are parameter bounded. The empty-core branch also pays for the levels. |
| Sweep and interpolation | 8 | At most linearly many samples cost degree seven each. For $a$ samples of width $W$, interpolation costs at most $2^{12}(a+1)^2(W+1)(W+a+1)$. |
| Cover search, factorials and addition | 5, 5 and 2 | The cover scan costs at most $2^{16}N^5$. The factorial and accumulator words have width $w=n^2+2\le 2N^2$. |

The [controller calculation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedTime.lean) gives
$4(2k+1)^2\cdot82N^5$ for the factorials and $24N^2$ for addition
per round. The order budget is affine in the round cost, with a
parameter-bounded coefficient. The remaining budget expands as follows.

| Work outside `Loop.ordersCost` | Transitions budgeted |
| --- | ---: |
| Header | $n+1$ |
| Construct the output width and initialize the accumulator | $2n^2+7n+7+3w+2$ |
| Clear the width and drain the matrix and unary stacks | $(w+1)+(n^2+1)+(n+1)$ |
| Reverse the accumulator, trim, copy and halt | $2(w+1)$ |
| Total | $9n^2+9n+27\le 27N^2$ |

This is an identity between **budgets**. The actual run may finish
earlier. With $C(k)$ given by `pairedFactor`, the total fits $C(k)N^8$.
Only now use the input length. Both $4L^4-N^8$ and $2(L+1)^4-N^8$
have nonnegative coefficients in $n$. The integer multipliers in these
two conversions are sharp. At $n=1$, $256>3\cdot3^4$, and at $n=2$,
$6561>8^4$. The empty input matrix still has a one-bit header.
The candidates `pairedMachine_raw` and `pairedCountingTime : BooleanTime 4`
use these respective conversions. [VertexCoverFPTTarget](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean)
is unchanged.

### Checks completed on xanthe

Run from the repository root with Python assertions enabled.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-time-bounds.py"
python3 -B "$report/check-system-records.py"
python3 -B "$report/le-vertex-cover-fpt.py"
```

* At `a229b01fa` the [static driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py) matched
  293 report modules, both drivers and 2,072 distinct [axiom requests](lean/HasseCoverAudit.lean),
  including 426 public sample proofs. A literal scan of both trees and
  both drivers found zero occurrences of `sorry`, `admit` or `native_decide`.
  There is no axiom output for this revision.
* The [arithmetic check](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py)
  now reads 173 source definitions. All 568 nonzero coefficients across
  21 polynomial differences were positive. In addition to the degree
  checks and exact outer budget at `936d1b878`, it now compares the
  round, order and full controller costs with the three multipliers
  in the Lean source. After applying $h\le 2k$ and $h^h\le(2k)^{2k}$,
  the check keeps $(2k)^{2k}$ and the grid and point factors as separate
  symbols. It substitutes $gN^3+pN^8$ for the interpolation stage with
  grid factor $g$ and point factor $p$. The projected lengths, bounds
  on the core and monotonicity assumptions still need Lean verification.
* The degree checks treat parameter-only powers and division symbolically
  and separate minor order zero from positive orders. Seven in-memory
  changes to the size substitutions or loop costs were rejected, including
  an extra factor of $n$ on the consumer cost. The multiplier check also
  rejected four changes to the round, order and controller factors and
  the number of trials. These checks cannot establish reachability or
  certify a machine trace.
* The [record model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) passed 115,532 paired
  entries, 1,516 replacements, 320 positive frame comparisons, six
  recursive calls, four masks through interpolation, 2,000 cost pairs
  and 16,900 size conversions. The [original replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py)
  passed 26 coefficient comparisons and 31 literal extension counts.

### Pending verification on bakkie

`a229b01fa` adds [Lean simulations](lean/HasseCoverChecks.lean) of the
production entry through accumulator setup on three inputs and the
production output scan through halt for all 127 words of widths zero
through six. Two more cases start with encoded antichains of sizes
zero and three and expect outputs one and six. They substitute a short
all-pass mask and 24-bit pair width for the grid and width builders,
then run the mounted sample solver, interpolation, weighting, accumulation
and cleanup. These cases exercise the controller through halt with the
substitutions. A full production run is outside their coverage.
**None of these Lean simulations has run.**

Use a clean checkout with Lean 4.35.0 and Mathlib `56a00585`. From the
repository root in Bash, set `work` to a fresh private scratch directory
outside the checkout and keep the build log.

```sh
set -o pipefail
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

Check all 293 fresh compilations with `-j2 --trust=0 -DwarningAsError=true`,
both drivers including tranches 29–33, all 2,072 matching axiom reports,
the declaration union contained in `propext`, `Classical.choice` and
`Quot.sound`, and single-threaded `leanchecker -v` replay. Retain the
revision, clean scan and log. Resolve any failures before updating the
status. The [page 4 TeX note](preprints/hasse-vertex-cover-fpt/paper.tex)
gives the proposed raw-length bound. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
still shows tranche 24 pending the coordinator's [cached Tectonic rebuild](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
and layout check.

## Tranche 32 transition bounds

**PARTIAL, UNVERIFIED.** The worktree started clean at `44c93d46181d`.
No Lean command, installation, build or PDF rendering ran on xanthe.
The [earlier subset receipt](#scope-of-the-previous-receipt) covers 40 modules.
The combined machine proof still needs a fresh check of both trees, including
the repaired modules and all changes in tranches 29–32.

### Audit of the two size variables

I found no hidden substitution of encoded length for label count in the
[degree-five derivation](#tranche-31-label-and-input-bounds) on source review.
Its powers nine and ten in label count can be reduced. The two savings
come from counting the iterations of the empty-core recurrence and separating
record scans from word multiplication in interpolation.

Write $N=n+1$ for the unary header length and $X=L+1=n^2+n+2$ for one
more than the full input length. Each $C(k)$ below is a primitive-recursive
bound in the cover parameter, allowed to vary by stage.

* With $h$ chosen core labels, $h\le 2k$. [Reader.width_labels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean)
  gives $W=8(\mathrm{scale}(h)N)^3\le C(k)N^3$. For $a$ retained
  samples from a grid of size $G$, [limit_bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepBound.lean)
  gives $a+1\le G+1\le C(k)N$. These estimates start from the label
  count. The weaker estimate `Reader.width_bound` in $X$ serves the
  generic evaluation interface. The direct proof `programTime` does
  not use that interface's [common exponent for interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEvaluation.lean).
* A pair of entries costs at most $C(k)N^6$. In [operandCap](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandTime.lean)
  the level count is at most $n$. Both the base and the exponent of
  $(M+1)^r$ are bounded in terms of $h$ alone. [frameCharge](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBankClock.lean)
  is jointly affine in word width, child cost and continuation cost.
  The recursion multiplies the base budget by a power of `branchFactor`
  with depth bounded by the number of types. This preserves degree seven.
* `672d2b426` bounds the [empty-core branch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmptyTime.lean)
  by $4096W^2N$. Only $n$ steps repeat the quadratic operations. This
  allowance also covers each separate charge for census packing, slot
  initialization, routing and root cleanup. Both branches therefore fit
  $C(k)N^7$. With sample budget $B$, the reader and sweep cost at most
  $128(G+1)^2W+GB$, giving degree eight.
* `54cc47e61` separates the scan of $a$ records from the arithmetic in
  an inner [Lagrange pass](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLagrangeTime.lean).
  The proposed bound $2^{12}(a+1)^2(W+1)(W+a+1)$ has degree at most
  $2+3+3=8$ in $N$. Only the scan pays a third factor of $a$.
* `42af52cc2` adds both costs in [pointCost_labels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean).
  For sample degree $d$, the power of $N$ is $\max(8,d+1)$. With
  $e=\max(4,\lfloor(d+2)/2\rfloor)$ this is at most $2e$. Since
  $2X-N^2=n^2+3$, the factor $2^e$ suffices to change to $X^e$.
  In particular $d=7$ gives $e=4$. Assuming $N^2\le X$ would fail
  already at $n=2$.
* [labels_odd_le](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiniteTarget.lean)
  uses $N\le X$ and $X^2-N^3=n^4+n^3+2n^2+n+3$.
  Thus $N^5\le X^4$ for the [order scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseController.lean)
  and [factorial products](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStage.lean).
  The grid costs at most $C(k)N^3$. The [controller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePoints.lean)
  and [binary protocol](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUniform.lean)
  preserve the fourth power. In the reverse direction $2N^2-X=n^2+3n$.

In [HassePairedRun](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRun.lean),
`countingTime_four : BooleanTime 4` is the candidate for a single TM2
machine with binary alphabets, including the header, canonical output
and halt. `countingTime` retains degree five by monotonicity.
`countingTime_labels` gives degree eight in $N$. The [original target](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean)
is unchanged. The input supplies no program, cover, grid or parameter.

### Execution boundary and checks

`e901c96b9` exposes `pairedInterpolation_runs` from a valid controller
round with the census and output width already staged, empty scratch
and a blank output. The flow builds the grid and pair width, evaluates
the retained points, interpolates and restores the staged store except
for the output word. This is the coefficient before factorial weighting.

* `7d01efcdc` adds [check-time-bounds.py](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-time-bounds.py).
  It expanded 51 arithmetic definitions from source and checked seven
  polynomial differences with 53 nonzero coefficients, all positive.
  It found degrees seven for levels, recursion and the empty branch,
  and eight for the sweep and interpolation. It treats the offset box
  as a parameter, assumes a cubic width and a degree-six operand budget,
  and checks joint affine dependence in the recursive step. This arithmetic
  check cannot establish reachability or machine traces.
* `b98670ed4` adds two [mounted simulations](lean/HasseCoverChecks.lean).
  They use short all-pass masks for zero and three labels, preload a
  24-bit width, run layout cleanup and pass the emitted stacks directly
  to interpolation. They check the combined transition budget and compare
  the observed stacks including two controller sentinels. They omit the
  grid and width builders and the outer protocol. **These Lean tests have
  not run.**
* The [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py)
  passed four masks, including the new numerator lists $(1)$ and
  $(40,203,580,1261)$. The signed unreduced pairs gave quotient one,
  and the factorial-weighted counts matched enumeration. The run also
  covered six recursive calls, 115,532 paired entries, 320 frame cases,
  2,000 cost pairs and 16,900 degree conversions. The [original replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/le-vertex-cover-fpt.py)
  passed 26 exact coefficient and 31 linear-extension comparisons.
* At `73f523d5c` the [static driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py)
  matched 290 report modules and both drivers. The [audit](lean/HasseCoverAudit.lean)
  contains 2,035 distinct axiom requests including 408 named public
  sample proofs. A literal scan of both trees and both drivers found
  zero occurrences of `sorry`, `admit` or `native_decide`, including
  comments. No axiom output has been collected for this revision.

From the repository root, the source and arithmetic checks are

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-time-bounds.py"
python3 -B "$report/check-system-records.py"
python3 -B "$report/le-vertex-cover-fpt.py"
```

### Coordinator verification on bakkie

Use a clean revision with Lean 4.35.0 and Mathlib `56a00585`. In Bash,
set `work` to a new private scratch directory outside the checkout and
use the same `report` variable. The objects directory must be fresh.

```sh
set -o pipefail
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

The build mode still needs a real run. Retain the clean revision and
log of all 290 fresh compilations with `-j2 --trust=0 -DwarningAsError=true`,
both drivers, 2,035 matching reports, the declaration axiom union contained
in `propext`, `Classical.choice` and `Quot.sound`, and single-threaded
`leanchecker -v` replay. Resolve any failures before changing the status.
The page 4 [TeX note](preprints/hasse-vertex-cover-fpt/paper.tex) describes the candidate.
The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) still shows tranche 24 pending the
coordinator's [Tectonic rebuild](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
and layout check.

## Tranche 31 label and input bounds

**PARTIAL, UNVERIFIED.** The clean worktree and PR branch started at
`fe62741fcdf3`. No Lean command, installation, build or PDF rendering ran
on xanthe. The [previous receipt](#scope-of-the-previous-receipt) covers
40 modules. The full chain since the [tranche 24 audit](#tranche-24-verification)
still needs checking, including the [compiler repairs](#tranche-28-compiler-repairs)
and the proposed paired writer and machine proofs of tranches 29–31.

### Candidate bounds in the source

* `cb6913deb` keeps the label count $n$ through the [width estimate](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameWidth.lean),
  [local budgets](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBankClock.lean),
  recursion and [sample sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepBound.lean).
  With primitive-recursive factors in $k$, the proposed powers of $n+1$
  are six per pair, seven to finish a positive frame from its initial bank,
  nine for one sample and ten for the sweep. The interpolation estimate
  $2^{12}(R+1)^3(W+1)^2$ has degree nine for a linear number $R$ of records
  and a cubic width $W$.
* [HasseSweepStage](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean)
  converts once at the evaluation interface. For sample degree $d$, put
  $e=\max(5,\lfloor(d+2)/2\rfloor)$. Then $\max(9,d+1)\le 2e$ and
  $(n+1)^{2e}\le 2^e(L+1)^e$. The multiplier absorbs $2^e$.
  [The controller](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePoints.lean)
  allows degree $\max(5,e)$. Thus $d=9$ gives `countingTime : BooleanTime 5`.
* `207429e9e` exposes [pairedRecursive, pairedSample and pairedSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRun.lean).
  The proposed `pairedSample_eq` identifies the executable sample flow with
  the solver in the proof. The contracts `pairedSample_runs` and
  `pairedSweep_runs` start before recursive bank construction and at the
  supplied grid mask, respectively. The latter ends with the ordered
  records and denominator. The same file states `countingTime_labels` for
  the whole machine, using $L+1\le 2(n+1)^2$ to return to degree ten in
  $n+1$. The original [target](research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean)
  is unchanged. No program, cover or samples are extra machine inputs.

### Checks run on xanthe

* `a0aa257d4` adds nine missing individual requests and strengthens the
  [full driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py).
  The final static pass matched 290 modules to the [combined audit](lean/HasseCoverAudit.lean)
  and found 2,022 distinct axiom requests including 401 public named
  sample proofs. Both drivers and both trees passed the source scan for
  `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `sorryAx` and
  `implemented_by` outside comments and strings. The two literal `admit`
  occurrences in `HasseEvaluation.lean` are English prose in comments.
  These counts record requests only. Synthetic Python tests rejected missing,
  duplicate and inconsistent reports. Simulating the three earlier failures
  blocked 60 dependent modules and left 227 independent successes.
* `5ff8fd829` adds six recursive cases and two short masks to the
  [arithmetic model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py).
  The recurrence matched direct coefficients. Full minor tests retained
  $(1,2,3)$ for the two-label antichain and $(2,3,4)$ for the chain in the
  chosen grid prefixes. The numerators were $(13,39,79)$ and
  $(9661,21547,38137)$. Both interpolants gave one at zero. The census
  factorials then gave the brute-force counts two and one. The model
  passed 16,900 degree conversions, 115,532 paired entries, 2,000 cost
  cases and 320 frame comparisons. The original model passed 26 exact
  coefficient and 31 linear-extension comparisons.

Run the source and arithmetic checks from the repository root.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-system-records.py"
python3 -B "$report/le-vertex-cover-fpt.py"
```

### Pending coordinator checks on bakkie

The new [Lean simulations](lean/HasseCoverChecks.lean) **have not run**.
They check recursive calls with older stack suffixes and pass the actual
four stacks produced by each sweep into interpolation. They use supplied
masks, a small width and fixed simulator fuel. They omit grid construction,
width preparation and the outer protocol.

Use a clean copy of this revision with Lean 4.35.0 and Mathlib `56a00585`.
In Bash, set `work` to a fresh private scratch directory outside the checkout.
Use the `report` variable above and keep the complete log.

```sh
set -o pipefail
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

The build path itself awaits a real run. It compiles all modules from
source with `-j2 --trust=0 -DwarningAsError=true`. On exit code one it
collects independent failures and skips dependants and the combined steps.
Require all modules to compile, both drivers to pass, all 2,022 reports
to match, the declaration axiom union to be contained in `propext`,
`Classical.choice`, `Quot.sound`, and single-threaded `leanchecker -v`
replay to succeed. Resolve any failures and record the clean revision
and build log before promoting the claim. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf)
retains the tranche 24 note pending the [cached Tectonic build](preprints/hasse-vertex-cover-fpt/README.md#reproduction)
and a page 4 layout check.

## Tranche 30 binary machine bound

**PARTIAL, UNVERIFIED.** Started clean at `764213ede572`. No Lean command,
build, installation or PDF rendering ran on xanthe. All statements below
about the new Lean code describe the source. No build log for this increment
is available here.

### Scope of the previous receipt

The coordinator reported a successful bakkie run of [check.sh](research/reports/2026-11-29-hasse-vertex-cover-fpt/check.sh)
at `df15de0fee4e` on 2026-12-25 around 19:55 PST. It exited zero, with
209 standard-only axiom lines and a grep hit for `admit` in a comment.
The script lists 40 report modules. It omits the [three repaired modules](#tranche-28-compiler-repairs),
the paired writer, both combined drivers and the new machine proofs.
[Tranche 24](#tranche-24-verification) is the last recorded combined
machine audit. Earlier sections describe their respective source revisions.

### Proposed transition bounds

Let $L=n+1+n^2$ and let $k$ be any upper bound on the minimum cover size.
The following exponents are powers of $L+1$ with primitive-recursive
multipliers in $k$. The bounds concern transitions, including stack access.

| Stage | Exponent | Source of the bound |
| --- | ---: | --- |
| Write one pair of entries | 6 | Decode both indices, compute the required words, mark the column and preserve both partial tables. |
| Finish one positive frame from its initial bank | 7 | Traversal and determinant sizes depend on the parameter. The level loop adds at most one power. |
| Prepare and solve a single sample | 9 | The maximum includes the other branches, preparation and recursive calls. |
| Interpolate the resulting records | 9 | For $R$ samples of width $W$, the cost is at most $2^{12}(R+1)^3(W+1)^2$. The separate exponents are one and three, giving $3+2\cdot3=9$. |
| Sweep the samples and finish the TM2 protocol | 10 | At most linearly many solves, followed by interpolation and the remaining controller work. |

* `8587bf13a` connects [pairedFlow_runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedRun.lean) to
  `pairedRecords.entry`. It recovers the integer columns from the sample on
  every reachable positive frame. The record bound includes arbitrary live
  suffixes. The executable checks use the same flow.
* `6a21076d4` keeps the degree in the [operand bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandTime.lean)
  and specializes the positive, recursive and evaluation budgets.
* `a8b7bd375` carries the exponent and binary alphabets from the
  [framing protocol](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUniform.lean) through the controller, consumer
  and points stage. [BooleanTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiniteTarget.lean) fixes the exponent
  and projects to both earlier specifications. The original target is unchanged.
* `499404067` separates the sample and width estimates in
  [lag_bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean). In the namespace
  `HasseCounting.Stack.SampleSweep`, `countingTime : BooleanTime 10` and
  `finiteCountingFPT : FiniteAlphabetFPT` strengthen the earlier
  [countingFPT](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEntry.lean) candidate. None takes a program,
  a cover, a sample list or a matrix as an additional input.
* `4987e303e` adds the [standalone audit driver](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-machine.py).
  `d906f4269` exposes [LevelPlan.trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLevelSolver.lean) before
  rejoining the recursive dispatcher. The resulting `pairedFinish_runs`
  goes from the level-zero bank to the answer, including the final division
  and restoration of both older banks. `e99b9273d` splits the shift scan
  into hit and miss cases and makes the target read's index bounds explicit.

### Evidence and fresh verification

The [independent arithmetic model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) passed the
[tranche 29 cases](#tranche-29-checks-and-coordinator-handoff), including
115,532 pairs and 2,000 cost cases. It also compared 320 positive frame
quotients and successor banks against direct multiplication of truncated
series. For multiplicity two, columns $(2,2)$ and inactive target one, the
initial bank $[6,1]$ advances to $[48,6]$ and then $[240,24]$. The answers
after zero and two iterations are 24 and 320. The new [Lean simulations](lean/HasseCoverChecks.lean)
check these answers and the complete observed store including suspended
suffixes. They have **not run**.

The static driver matched the [audit](lean/HasseCoverAudit.lean) to the
import closure and all 290 report modules across both trees. It found
1,997 distinct `#print axioms` requests. These are requests only.
The scan found no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`,
`sorryAx` or `implemented_by` outside comments and strings in either
report tree or driver. Reproduce the non-build checks from the repository root.

```sh
report=research/reports/2026-11-29-hasse-vertex-cover-fpt
python3 -B "$report/check-machine.py" --order
python3 -B "$report/check-system-records.py"
```

On bakkie use the pinned Lean 4.35.0 and Mathlib `56a00585` environment.
Set `work` to a new private scratch directory outside the checkout.
With the same `report` variable, run the following in Bash.

```sh
set -o pipefail
python3 -B "$report/check-machine.py" --build "${work:?}/objects" 2>&1 | tee "$work/build.log"
```

The build mode itself is untested. It requires a new objects directory,
compiles the entire import graph with `-j2 --trust=0 -DwarningAsError=true`,
runs the combined audit and executable checks and requests single-threaded
`leanchecker -v` replay. Early dependencies changed, so the incremental
orders in older notes no longer suffice. Confirm the clean revision,
all requested results, successful replay and an axiom union contained in
`propext`, `Classical.choice` and `Quot.sound` in the log before changing
the status. The page 4 [scope note](preprints/hasse-vertex-cover-fpt/paper.tex)
also awaits a coordinator Tectonic rebuild and layout check. The
[PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) still shows tranche 24.

## Tranche 29 paired entry program

**PARTIAL, UNVERIFIED.** The worktree was clean at `df15de0fee4e`. The proposed proof through `251902c8e` adds 13 report modules and generalizes three existing traces. Tranches 25–29 still require verification. No Lean invocation, installation, build or PDF rendering ran on xanthe.

### Proposed witnesses

[HassePairedEntry](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedEntry.lean) defines `indexedPrograms` with fixed flows for both fields of [IndexedPrograms](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedSolver.lean). The candidate `pairedEntry_runs` supplies [IndexedAtCell](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedCell.lean) on each reachable successor visit. Its frame includes the parked outer tuple, the previous bank with its older suffix, and both partially written tables. Each flow consumes its decoded inputs and returns one word on `a`. The previous solver reductions then give `pairedRecords`, `pairedEvaluation` and the following candidate in `HasseCounting.Stack.SampleSweep`.

```lean
theorem countingFPT : HasseCoverCountingFPT :=
  headline_of_indexed indexedPrograms
```

* [Row dispatch](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowBranch.lean) compares the tag on 55 with the slot count $M$ before borrowing stack 10. For a population row it subtracts $M$ to get the coordinate, including when the coordinate itself is at least $M$.
* [ordinaryWord](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrdinaryRow.lean) tests the slot for a convolution row. A different slot gives zero. At the same slot the diagonal gives one. Otherwise the [scan](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseConvolutionScan.lean) tries the inactive coordinates in descending order, starting with zero and writing $-d_{k,j}$ on a shifted match. The population row tests just the given shift and writes $m_k d_{k,j}$ or zero. The [comparisons](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetMatch.lean) use disposable copies on 61 and 62 and consume their flag above the earlier contents of 52.
* [scaledWord](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScaledRow.lean) saves the supplied sum $U(a)$ on 60. For a convolution row it [ranks the row offset](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCellOperand.lean) in the full bank of degree at most $M$, reads $x_{k,a}$ and adds $(i+1)z_k x_{k,a}$ to the sum. For a population row it reads digit $j$ and [target word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePopulationWord.lean) $r-1-j$, then returns $U(a)(N_j-a_j)$. The target words occur in reverse coordinate order.
* For word length $w+1$ and core length $h$, put $T=4h+2+\mathrm{types}(2h)$. The [ordinary budget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrdinaryTime.lean) is $2^{14}(T+2)^6(w+2)^2$. The [right-side budget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScaledTime.lean) adds `extraCost T T 1 * (w+2)^2` for the old cell read. The exponential rank bound $(T+1)^T$ is confined to the parameter factor. The proposed local budgets each have input exponent six. This exponent concerns these calls alone.

### Tranche 29 checks and coordinator handoff

The independent [Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) passed with `python3 -B check-system-records.py` in the report directory. It compared 3,969 bit-string pairs and 115,532 paired entries against integer rows, including 1,516 replacements. There were 296 negative population differences. It checked both new cost estimates in the 2,000 parameter and width cases. The earlier checks also passed for 36 offset domains, 11,700 word sums, 984 shifted sums, 31 systems, 249 Cramer cells in each order, 3,698 decoded addresses, 606,483 column tests with 1,849 matches and 2,312 word pairs.

The static import walk matched all 289 modules in [HasseCoverAudit](lean/HasseCoverAudit.lean). The file requests 1,964 distinct individual axiom reports, including `countingFPT`. A source scan of all 69 report modules changed since tranche 24 plus [HasseCoverChecks](lean/HasseCoverChecks.lean) found no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `sorryAx` or `implemented_by`. The new Lean checks cover eight paired records, both tables for an empty inactive alphabet, and both tables and a complete successor quotient for a one-slot system. These checks and all axiom reports remain unrun.

1. On bakkie start with fresh output for both standalone trees, Lean 4.35.0 and Mathlib `56a00585`. Use `-j2 --trust=0 -DwarningAsError=true`. Recheck the [tranche 26 failures](#tranche-28-compiler-repairs) reported on 2026-12-25 at about 18:10 PST. The proposed fixes unfold the post-test store at `HasseReplaceBank:40`, select the negative branch at `HasseLevelCount:149` and compare natural powers before casting at `HasseSampleDet:24`. Rebuild all dependents.
2. After tranche 24 use the [first 42 modules](#checks-and-coordinator-handoff), then the [next 14](#tranche-28-checks-and-rebuild-order), with the **current** versions of `HasseDotTerm`, `HasseSystemOperands` and `HasseSparseEntry`. Append these 13 in dependency order.

```text
HasseRowBranch HassePopulationWord HasseCellOperand HasseConvolutionWord
HasseScaledRow HasseScaledTime HasseDigitMatch HasseOffsetMatch
HasseCoefficientWord HasseConvolutionScan HasseOrdinaryRow HasseOrdinaryTime
HassePairedEntry
```

3. Run the audit and executable checks, replay with `leanchecker -v` and retain the build log. Require a clean placeholder scan and an axiom union contained in `propext`, `Classical.choice` and `Quot.sound`. Record any failures before changing the status.
4. The page 4 scope note in [paper.tex](preprints/hasse-vertex-cover-fpt/paper.tex) describes the candidate. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the tranche 24 rendering pending a coordinator rebuild with Tectonic and a layout check.

## Tranche 28 compiler repairs

**PARTIAL, UNVERIFIED.** The coordinator reported a failed bakkie build of `7a8e6cef2e73` on 2026-12-25, with three primary locations and 13 affected modules out of 201. All three files were unchanged at the clean starting head `68ff61966e2e`. The following source repairs refer to line numbers in the failed revision. They leave the programs and theorem statements unchanged.

* [HasseReplaceBank.lean:40](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReplaceBank.lean) in `peelBank_runs` now unfolds the concrete post-test store `u` while reducing the take and push. This removes the extra store tactic after congruence on concrete registers.
* [HasseLevelCount.lean:149](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLevelCount.lean) in `countLevels_runs` now selects the negative branch with `if_pos (decide_eq_true neg)` and supplies the existing push trace directly.
* [HasseSampleDet.lean:24](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDet.lean) in `integer_det_bound` now compares powers in the naturals, multiplies the factorial and power bounds there, then casts the product inequality once. Both exponent products are specified explicitly.

Recheck these modules first on bakkie and rebuild their dependents even if the first three pass. No Lean invocation or build ran on xanthe. Tranches 25–28 remain unverified.

### From counters to a pair of entries

The repair checkpoint is `b2e0fc4e7`. The source through `420dd11d4313` adds 14 report modules and changes four earlier ones, including the three repairs. The following describes the proposed code.

* The [columns](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseColumnIndex.lean) use the same order as the bank. For an offset $b$ of degree at most $M$ and slot $k$, the address is $M\,\mathrm{rank}_M(b)+k$. Here the rank is the zero-based position in reverse order of accepted odometer visits. The [rows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowIndex.lean) use $(M+r)\,\mathrm{rank}_{M-1}(a)+t$ for $M>0$. Tags $t<M$ select convolution equations by slot. The other tags are $M+j$ with inactive coordinate $j$ numbered by `Exec.number r`. Both determinants use these same orders.
* [markColumn](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMarkColumn.lean) ranks the outer tuple on stack 3, restores it, adds the slot on 34 to the rank times $M$ and compares with the column on 40. [emitPair](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEmitPair.lean) first computes the ordinary word. It consumes the comparison bit on 52 and prepends that word to both tables on a miss. On a hit it writes the ordinary word to 41, then computes the right side for 42. Both old table suffixes and the earlier contents of 52 survive.
* The [column](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBlockDecode.lean) and [row](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowDecode.lean) decoders divide the unary counters on 40 and 44 by $M$ and $M+r$, respectively. [findBlock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFindBlock.lean) sweeps the accepted offsets, ranks each and retains the digits for the matching quotient. The remainder gives the slot or tag. [readBoth](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReadIndices.lean) leaves the row digits and tag on 54 and 55, and the column digits and slot on 57 and 58. No enumeration table is assumed as input.
* For the replacement column, `readRight` decodes just the row. [rowDotFramed_runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowDot.lean) keeps its digits and tag live while reading the corresponding block of the old bank on 25. The result in register `a` is $U(a)=\sum_k m_k z_k x_{k,a}$, with active entries $z_k$ and previous level $x$.

### Two remaining stack routines

[IndexedPrograms](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedSolver.lean) requires two fixed flows with [IndexedAtCell](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedCell.lean) traces for all the indicated visits in reachable positive frames. Each flow must consume its temporary operands and return a single width-$(w+1)$ word in register `a`, restoring the rest of the parked frame. The wrapper suspends and restores the outer tuple.

1. **Ordinary matrix entry.** For column $(k,b)$ and convolution row $(l,a)$ the entry vanishes unless $k=l$. In that case it is $1$ for $b=a$, $-d_{k,j}$ for $b=a+e_j$, and zero otherwise. For population row $(j,a)$ it is $m_k d_{k,j}$ for $b=a+e_j$ and zero otherwise. [HasseSparseEntry](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSparseEntry.lean) gives the digit cases, uniqueness of a matching shift and a bounded `bumpRow` for a supplied coordinate on 59. The comparison loop, case selection and word calculation still need implementation and bounds.
2. **Scaled right side.** At completed level $i$ on 37, the [required word](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameSolve.lean) is $U(a)+(i+1)z_k x_{k,a}$ for convolution row $(k,a)$ or $U(a)(N_j-a_j)$ for population row $(j,a)$. The extra cell read, signed difference and arithmetic still need to be composed into a bounded flow.

The [index budget](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexTime.lean) has degree zero in input length. The shifted sum and [pair writer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScalarSolver.lean) charge overhead quadratic in width, hence degree six in the local input bound. Each missing flow needs its own uniform `LocalBudget` with a primitive-recursive factor in the cover bound and an absolute exponent. Given both, `IndexedPrograms.scalars` and `ScalarPrograms.records` supply the earlier [record interface](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordSolver.lean). The seeded solver, bounded evaluation stage and `headline_of_indexed` all depend on this witness.

### Tranche 28 checks and rebuild order

The static import walk matched the 276 report modules named in [HasseCoverAudit](lean/HasseCoverAudit.lean). There are 1,836 distinct individual `#print axioms` requests, 121 more than at the starting head. A source scan of all 56 report modules changed since tranche 24 and [HasseCoverChecks](lean/HasseCoverChecks.lean) found zero occurrences of `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `sorryAx` or `implemented_by`. No axiom output has been collected for this revision.

From the [counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/), `python3 -B check-system-records.py` passed 36 offset domains, 11,700 word sums, 984 shifted sums, 31 systems, 249 Cramer cells in each of two orders and 2,000 cost pairs. It also checked 3,698 decoded addresses, 606,483 column tests with 1,849 matches and 2,312 word pairs. This is an independent finite model. The Lean flow checks remain unrun. New cases cover a bank prefix above older records, levels zero and five, both column branches with a live suffix on 52, four index examples including $r=0$ and $M=1$, a shifted sum with tuple restoration and the row increment.

On bakkie, rebuild the two standalone report trees with Lean 4.35.0 and Mathlib `56a00585`. Use the current sources in the [tranche 27 order](#checks-and-coordinator-handoff) for the first 42 modules after tranche 24, including the changed `HasseRowDot`. Append these 14 in order.

```text
HasseColumnIndex HasseRowIndex HasseMarkColumn HasseEmitPair
HasseScalarRecords HasseScalarSolver HasseFindBlock HasseBlockDecode
HasseRowDecode HasseReadIndices HasseIndexTime HasseIndexedCell
HasseIndexedSolver HasseSparseEntry
```

Compile fresh with `-j2 --trust=0 -DwarningAsError=true`, run the expanded audit, replay with `leanchecker -v` and run the executable checks. Require a clean placeholder scan, a build log and an axiom union contained in `propext`, `Classical.choice` and `Quot.sound` before recording verification.

The page 4 formal scope note in [paper.tex](preprints/hasse-vertex-cover-fpt/paper.tex) now identifies both missing routines. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the tranche 24 rendering pending coordinator rebuild and layout review.

## Tranche 27 paired system entries

**PARTIAL, UNVERIFIED.** The clean starting head was `7a8e6cef2e73`. Source and independent checks through `86d96e6d67c6` include 25 new report modules and edits to three earlier ones. No Lean build, axiom output, kernel replay, Lean executable checks or PDF build ran on xanthe. Treat tranches 25 and 26 as unverified pending coordinator evidence. All statements about the extension below describe the proposed source.

### What a record program must do

[HasseRecordSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordSolver.lean) defines `RecordProgram`. Its single fixed flow must work for every visited successor cell of every reachable positive frame at a retained sample. Its `LocalBudget` must have one absolute exponent and a primitive-recursive factor in the cover bound. The proposed reductions are `RecordProgram.tables`, `TableProgram.cells`, `CellProgram.operands` and the earlier operand solver. The resulting `RecordProgram.seeded`, `RecordProgram.evaluation` and `headline_of_records` are all conditional.

* The current cell's tuple and slot are on stacks 3 and 34, the old bank on 25 and the completed level $i$ on 37. [RecordStep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecordBuild.lean) supplies a column number $p$ on 40 and row number $q$ on 44. It requires prepending one word to 41 and one to 42, preserving both existing suffixes and restoring every other stack, including the companions on 43 and 45.
* [Rows](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemTables.lean) specifies the first word by the integer convolution or population equation at $(q,p)$. The second is identical except in the requested column, where it is the scaled right side from [FrameSolve.scaled](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFrameSolve.lean). The two enumerations and the entries are mathematical witnesses. The input supplies no tables, enumeration or addresses beyond the machine's own counters.
* Still missing are a consistent decoding of the row and column, the entry calculations including the replacement test, and a proof that the resulting flow restores the frame and meets this budget. In particular a population sum alone does not give the full right side. The convolution equation also uses a single old cell, and the inactive population equation uses the signed target difference. No unconditional FPT machine theorem is claimed.

### Stack programs in this increment

* [HasseDotFrame](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotFrame.lean) tracks the sample, column numbering and older records through recursive calls. The zero tuple is visited last, so its block is first in the bank. [Dot.program](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotLoop.lean) sweeps the slots in descending order. Its term is $m_k(D_{kr}+t(k+1)^{r+1})x_{k,0}$ for zero-based active column $r$ and the zero-one acceptance matrix $D$. The [proposed bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotTime.lean) is $2^{14}(T+2)^6(w+2)^2$ transitions, with $T=4h+2+\mathrm{types}(2h)$ and word length $w+1$. This supplies the last numerator in [HasseCellSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCellSolver.lean).
* [HasseCramerOrder](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCramerOrder.lean) allows the same change of row order in both determinants, including a sign reversal. [HasseSampleDivide](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDivide.lean) retains the original fixed-order wrapper. [CellAssembly](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandPlan.lean) now admits a common row order chosen per visited system. Rebuild its consumer [HasseOperandSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandSolver.lean) as well.
* [HasseSystemCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemCount.lean) parks the outer tuple and counts $M$ records per accepted offset. [HassePairedBuild](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedBuild.lean) uses descending counters so that prepending pairs gives column-major order. [HasseSystemDet](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemDet.lean) runs the same determinant routine twice with shared scratch. [HasseSystemOperands](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSystemOperands.lean) clears the tables and leaves the replaced determinant on `a` and $(i+1)\det A$ on `b`. Traversal preserves the entry budget's exponent. The proposed determinant and sum budgets each have degree six in the input length plus one. This is a local bound only.
* [HasseDotOffset](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDotOffset.lean) consumes a supplied row offset, ranks it, moves the preceding bits aside and restores them after summing the block. [rowDot_runs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowDot.lean) gives the corresponding store at a record visit with the outer tuple already parked. [HasseRowDotTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRowDotTime.lean) proposes the width bound. The entry producer still has to supply those digits and use the result.

### Checks and coordinator handoff

A static import walk matched all 262 modules named in [HasseCoverAudit](lean/HasseCoverAudit.lean). The driver requests 1,715 distinct individual axiom reports, 149 more than at the starting head. A source scan of all 42 post-tranche-24 report modules and [HasseCoverChecks](lean/HasseCoverChecks.lean) found zero occurrences of `sorry`, `admit`, `native_decide`, `axiom` or `unsafe`. These are source checks only.

From the counting report directory, `python3 -B check-system-records.py` passed 36 offset domains, 11,700 word sums, 984 shifted sums, 31 systems, 249 Cramer cell comparisons and 2,000 cost pairs. The [model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check-system-records.py) compares the recurrence with direct coefficient extraction and permutes both index sets. It includes shorter station lists for additional algebraic cases. It does not execute Lean or the stack machine.

On bakkie, use the two standalone trees with Lean 4.35.0 and Mathlib `56a00585` as in the earlier receipts. After tranche 24 the full additional dependency order is

```text
HasseBankReady HasseSampleDet HasseSuccessorDivide HasseReplaceBank HasseLevelLoop
HasseLevelCell HasseCramerOrder HasseSampleDivide HasseLevelCount HasseDiscardBank
HasseActiveDivide HasseLevelSolver HasseCloseLevel HasseOperandPlan HasseBankClock
HasseLocalLevels HasseOperandTime HasseOperandSolver HasseWordBudget HasseDotFrame
HasseDotEntry HasseDotRead HasseDotTerm HasseDotLoop HasseDotNumerator
HasseDotTime HasseCellSolver HasseSystemTables HasseSystemDet HasseSystemScratch
HasseSystemOperands HasseSystemTime HasseSystemSolver HassePairedBuild HasseSystemCount
HasseRecordBuild HasseRecordTime HasseRecordSolver HasseBlockWindow HasseDotOffset
HasseRowDot HasseRowDotTime
```

Compile fresh with `-j2 --trust=0 -DwarningAsError=true`, run the expanded audit, replay with `leanchecker -v` and run the executable checks. The five added flow cases cover two origin sums, a shifted sum with partial tables, the paired traversal with a marker entry and signed determinant scaling. Require a clean placeholder scan and an axiom union contained in `propext`, `Classical.choice` and `Quot.sound` before changing the verification status.

The page 4 scope note in [paper.tex](preprints/hasse-vertex-cover-fpt/paper.tex) has changed. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) is still the tranche 24 rendering. Its rebuild and layout check are pending on the coordinator side.

## Tranche 26 operand programs

**PARTIAL, UNVERIFIED.** The clean starting head was `d407fe3fc3ca`. It already included the unverified successor division, bank replacement, level iteration, level plan, cell reader, active division and frame readiness files. The new source through `456aef794c7a` connects those drafts to [HasseOperandSolver](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandSolver.lean). All new statements below describe source awaiting a Lean build.

### Remaining witnesses

`OperandPrograms.seeded` and `OperandPrograms.evaluation` construct the two requested interfaces given an `OperandPrograms` witness. The conditional statement is `headline_of_operands`. Its hypothesis requires two fixed flows with a common `LocalBudget`, bounded by a primitive-recursive factor in the cover bound times an absolute power of the input length plus one. Both flows operate on reachable positive frames of retained samples. The quantified matrix entries describe the store mathematically. The machine receives no additional input.

* [CellAssembly](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandPlan.lean) must produce the replaced determinant and the scaled divisor for one successor cell. At level $i$, the words are the determinant after replacing the requested column by the scaled right side, and $(i+1)\det A$. This requires generating the integer CE and PC rows, obtaining the old cells and evaluating the determinants in compatible orders. All registers except `a` and `b` must be restored.
* [DotNumerator](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandPlan.lean) must sum $m_k D_{k,\mathrm{active}} x_{k,0}$ over slots at the last bank and leave its word on `a`. It must restore every other register. The proposed closing flow reads the divisor from the suspended target.

### Construction in the source

* [HasseLevelCount](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLevelCount.lean) copies the suspended word while preserving its suffix. Incrementing the negative of a positive target $l+1$ to zero gives $l$ iterations on stack 36. The inherited level loop keeps the completed count on 37 and replaces only the occupied bank prefix.
* [HasseSampleDet](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDet.lean) uses the integer determinant estimate at the existing width. For $u=\mathrm{scale}(h)(n+1)$ the matrix order is at most $u$ and each entry has absolute value at most $2^{6u^2}$. Bounding the factorial by $(2^u)^u$ gives $|\det A|\le 2^{u^2+6u^3}$. The proposed sample budget covers this exponent, $n$ more bits for the level and the coefficient bit budget. [HasseSampleDivide](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleDivide.lean) uses the exact quotient to bound the replaced determinant.
* [HasseDiscardBank](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDiscardBank.lean) sweeps the same accepted offsets to drop exactly one block per offset. [HasseCloseLevel](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCloseLevel.lean) charges the final division, counter cleanup and removal of the current frame's bank and scalar. The result remains on `total` and the caller's records survive.
* [HasseOperandTime](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOperandTime.lean) charges all iterations and cleanup from the single-call bound. [HasseBankClock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBankClock.lean) groups the affine costs of descent, scalar return and the cell calls. At each remaining dimension it multiplies the base budget by one factor depending only on the core length. [HasseLocalLevels](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseLocalLevels.lean) supplies that depth budget to the existing recursive solver.

### Verification status

No Lean compilation, axiom output, executable checks or kernel replay are claimed for this checkpoint. A source scan of the 17 report modules added since tranche 24 found no proof placeholders, native decision calls or new axioms. The import graph matches the 237 names listed by [HasseCoverAudit](lean/HasseCoverAudit.lean). That driver now requests 1,566 individual axiom reports, including 56 additional names. These counts describe the audit source only.

Independent finite calculations checked the affine cost identity and inequality on 5,733 tuples, the sample width inequalities on 150 size pairs, unary iteration counts for 1,013 positive signed words, 400 bank suffix cases and 4,088 suspended-word copy cases. These checks used arithmetic and list models. They did not execute the compiled machine.

For a fresh build use the two standalone trees and the pinned dependencies as in the earlier receipts. After the tranche 24 modules, compile the following additional files in order with Lean 4.35.0 and Mathlib `56a00585`. Run the expanded audit and kernel replay before changing this status.

```text
HasseBankReady HasseSampleDet HasseSuccessorDivide HasseReplaceBank HasseLevelLoop
HasseLevelCell HasseSampleDivide HasseLevelCount HasseDiscardBank HasseActiveDivide
HasseLevelSolver HasseCloseLevel HasseOperandPlan HasseBankClock HasseLocalLevels
HasseOperandTime HasseOperandSolver
```

The [paper source](preprints/hasse-vertex-cover-fpt/paper.tex) updates the page 4 scope note only. The [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf) remains the tranche 24 rendering pending a separate build.

## Tranche 25 — unverified source checkpoint

Started clean at `992bfd8cdfb5` with master `0129199622` already included. The isolated [HasseSuccessorDivide](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSuccessorDivide.lean) draft at `cb6e98facc` relates level numerators to the old integer operands and proposes a division and transfer flow from prepared determinant words on a and b to the successor numerator on total. It assumes readiness, scratch layout and sufficient width. No compilation, kernel replay or audit extension ran because available disk was below the 102 GB build cutoff at entry. Check this module after HasseSuccessorBank and HasseFrameSolve before using it. The verified counts and paper remain those of tranche 24.

Still open are production of scaled CE/PC rows and both determinant words, the full successor kernel, recursive width and intermediate bounds, level iteration, the active base calculation, restoration of the suspended frame with its numerator and the uniform PositiveSolver time bound.

## Tranche 24 verification

Started clean at `8ef70deae978`, already containing master `0129199622`. **PARTIAL.** All new modules live in the [counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/).

* `HasseResumeOffsets` and `HasseOffsetTraversal` separate entry from resumption. Rejected tuples are skipped locally. The all-zero last tuple is always admissible, so the search cannot wrap. Each accepted body may hand control to the recursive dispatcher. The bound charges every raw tuple, even those skipped.
* `HasseResumeShift` parks the tuple after subtracting its digits and restores both tuple and target before advancing. In `HasseSlotTraversal`, `traverseSlotsFrom` permits a distinct completion branch at entry when the slot count is positive. Entry then always issues a child. Only the return handler needs the actual completion code. This makes the two finite flows in `HasseInitialBank` independent of recursion depth.
* `buildBank` collects the numerators of the bumped, shifted children above the older records. Slots within a block are increasing. Blocks occur in reverse order of accepted rounds. `HasseBankOrder` proves uniqueness and coverage and matches the read word to the numerator of the corresponding entry of `Exec.run` at level zero. Word encoding alone does not rule out overflow.
* `HasseBankFrame` reserves $rM$ below the current targets at dimension $r$ and proves that descending one dimension allows the next offset subtraction. `HasseBankReturn` tracks the actual reachable histories, from a seed through zero, scalar and tagged cell descents. `bankReturnLaw` constructs the return law assuming a continuation at the completed bank and a monotone depth budget covering its cost and all calls. The continuation hypothesis no longer takes child traces.
* `HasseBankRoot` proves the layout and target margin for the actual marked root at the sample width. `positiveOfBanks` reduces `PositiveSolver` to a fixed finishing flow, the reachable-frame continuation proof and a uniform time bound.
* `HasseOffsetRank` starts with a copy of an admissible offset on stack 3 and an empty stack 31. After one decrement it counts subsequent accepted tuples until wrap. `rankStep` identifies each increment with the change of the first index in the growing bank. The flow consumes the tuple and leaves the rank on 31. In `HasseOffsetRead`, `fetchInitial_runs` uses this rank and a slot on 27 to read the initial entry onto `total`.
* `HasseSuccessorBlock` and `HasseSuccessorBank` traverse offsets and slots and prepend a complete new level on stack 26, preserving the source store outside that stack. `successorBank_runs` assumes a bounded kernel that leaves the word of the corresponding `Exec.advance` numerator on `total` and restores its other registers. This is a single sweep. Computing that word, alternating or replacing banks across levels, and handling the final active base value remain open.

**Verification.** Proof head `41dc0626aa`. Rebuild `HasseSlotTraversal` in tranche 23 and append the following modules in order.

```text
HasseResumeOffsets HasseOffsetTraversal HasseResumeShift HasseInitialBank HasseBankOrder
HasseBankFrame HasseBankReturn HasseBankRoot HasseOffsetRank HasseOffsetRead
HasseSuccessorBlock HasseSuccessorBank
```

All 13 changed modules passed fresh Lean 4.35.0 compilation with `-j2 --trust=0 -DwarningAsError=true` and single-threaded `leanchecker -v` replay in two batches (the last two separately), reusing unchanged imports. The source copies and audit matched the checkout. The final combined audit checked **220 modules, 10,371 stored entries, 10,350 owned declarations and 6,352 theorem entries**, including 1,510 individual axiom reports. The union was `Classical.choice`, `Quot.sound` and `propext`. The scan of all 222 changed Lean files against master found only the two English uses of “admit” in comments and the audit diagnostic mentioning “axiom”. No full-library rebuild, replay of unchanged imports or historical executable rerun was performed.

The page 4 formal-scope note now records conditional initialization and computed ranks. Two cached Tectonic runs with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` gave identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `1df286a7b87651875c09056a63b6aa4d9892780e6c8b089f8bd751251c3ccd75` |
| paper.pdf | `17b1cc6cdfdced3dec2573da4a8ac4f024c6e00179c97d71f88968061625a4c7` |

## Tranche 23 verification

Started clean at `228f99a81e0c`, containing current master `0129199622`. Both tranche 22 drafts compiled unchanged in a fresh directory with Lean 4.35.0, `-j2 --trust=0 -DwarningAsError=true`, reusing prior objects for unchanged imports. Single-threaded `leanchecker -v HasseCellIndex HasseSlotReturn` passed. The combined audit checked 206 modules, 10,080 stored entries, 10,059 declarations and 6,189 theorem entries using only `Classical.choice`, `Quot.sound` and `propext`.

The cached sources for all 204 earlier modules matched the checkout. In [HasseSlotTraversal](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotTraversal.lean), `collected` describes the already returned suffix at each slot counter. The step from $i+1$ to $i$ prepends the numerator of child $i$ to that suffix. The induction in `traverseSlots` charges each slot at most `slotCharge`, including descent, deposit, restoration and dispatch. It leaves the complete block in increasing slot order above the older records. It requires the tagged child traces, a ready call with targets in range and a continuation from the completed block. It does not construct a recursive frame invariant.

[HasseRankedCells](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRankedCells.lean) proves the length and entry formula for a bank in a supplied order. Given an offset in that list and its first index on stack 31, `readRanked` reads the corresponding slot value on either bank. Computing the rank on stacks and matching the actual offset sweep to this list remain open.

Proof head `7d73af7284`. Append `HasseCellIndex HasseSlotReturn HasseSlotTraversal HasseRankedCells` to tranche 21. The last two modules passed the same trust-zero compilation and single-threaded kernel replay. The final combined audit checked **208 modules, 10,106 stored entries, 10,085 owned declarations and 6,204 theorem entries**. The axiom union remained the same. All four source copies and the audit matched the checkout. The scan of 210 changed Lean files against master found only two English uses of “admit” in comments and the audit diagnostic mentioning “axiom”. Unchanged dependencies were not replayed and historical executable checks were not repeated.

The page 4 scope note records slot restoration and indexed access. Two cached, untrusted Tectonic runs with `SOURCE_DATE_EPOCH=1797897600` produced identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `3f4a92bd48ad74dc17a0b298f74630d173d4f160d99970d004fca5d8dffbed99` |
| paper.pdf | `cfa604a46395c2d231b62913f1403fd19304db54e5d2ac849f19af1dee1fe56b` |

## Tranche 22 — unverified work in progress

Started clean at `0892c01d2bf2` with master `0129199622` already included. The last verified results are those of tranche 21. The following two additional modules at `d7077e1b8d` are drafts. They add 193 lines with ten public theorem statements and one private helper. The audit driver now includes both modules and requests the ten public axiom reports.

* [HasseSlotReturn](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSlotReturn.lean) splits the slot counter at a tagged cell call. The proposed cell handler restores multiplicities after deposit, then dispatches the next slot or consumes the delimiter and passes control to a supplied offset continuation. `slotSegment` assumes a child trace and a remaining segment.
* [HasseCellIndex](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCellIndex.lean) uses the unary product flow to form `a*M+k` on stack 27 before reading or writing either bank. This requires the block number on stack 31 and the slot on stack 27. Computing the rank of an accepted offset and matching the deposit order to this layout are open.

Free space fell below the predecessor's 100 GiB build cutoff. No compilation, replay, combined audit or paper build ran for this tranche. The scan of 208 changed Lean files against master found only two English uses of “admit” in comments and the audit diagnostic mentioning “axiom”. The four-page manuscript and PDF retain the scope and hashes recorded below. Resume with a fresh trust-zero build and replay of `HasseCellIndex HasseSlotReturn` after tranche 21, then rerun the combined audit. The remaining obligations above still apply.

## Tranche 21 verification

Started clean at `aa5e76f9e011`, already containing master `0129199622`. Proof head `ff91003cd7` adds five modules, 415 lines and 19 named theorems. Append `HasseContinuation HasseRecursiveCall HasseScalarReturn HasseReturnInduction HasseCellBank` to tranche 20 in that order. Lean 4.35.0 compiled the five in an empty directory with `-j2 --trust=0 -DwarningAsError=true` under the shared lock. Single-threaded `leanchecker -v` replayed all five. The objects matched the development build byte for byte. All 199 reused dependency sources matched the cached copies. The five sources and audit matched their fresh copies. Historical executable checks and replay of unchanged dependencies were not repeated.

The combined audit checked 204 modules, 10,039 stored entries, 10,018 owned declarations and 6,167 theorem entries. It prints 1,467 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. Scanning all 206 changed Lean files against master found only two English uses of “admit” in comments and the audit diagnostic mentioning “axiom”. The headline remains conditional.

Two Tectonic builds with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced byte-identical four-page PDFs. The scope note on page 4 distinguishes the verified dispatcher from the outstanding array continuations.

| File | SHA-256 |
| --- | --- |
| paper.tex | `7762e01315c209cfd76dcf9e624f18f02b4af71ea9465212dd76c77b6c989c93` |
| paper.pdf | `299896fb799dae2f67817ea049096175849fb6a301640878009025e0799dcc91` |

## Tranche 20 verification

Started clean at `ffb62777ba2e` with master `0129199622` already contained. Proof head `9e6938f376` adds four modules, 437 lines and 13 named theorems. Append `HasseActiveRoute HasseDimensionRoute HasseZeroChain HassePositiveSolver` in that order to tranche 19. Lean 4.35.0 compiled these modules in a fresh directory under the shared lock with `-j2 --trust=0 -DwarningAsError=true`. Single-threaded `leanchecker -v` replayed all four. The objects matched the development objects byte for byte. All 195 unchanged source files matched the cached dependencies. The audit and four new sources matched their fresh copies. Historical executable checks and replay of unchanged dependencies were not repeated.

The combined audit checked 199 modules, 9,917 stored entries, 9,896 owned declarations and 6,099 theorem entries. It prints 1,450 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. Scanning the 201 changed Lean files against master found only two English uses of “admit” in comments and the audit diagnostic mentioning “axiom”. The headline still requires the positive-coordinate solver.

Two cached Tectonic renders with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced identical four-page PDFs. The scope note on page 4 describes signed branching and the zero and empty cases.

| File | SHA-256 |
| --- | --- |
| paper.tex | `fa89ef77fb5d2eed7c96b615c71c0ec0b33c9f44869d0875f35f6fed70b16379` |
| paper.pdf | `468f40ef6eff24001501e079f4a5502f92bd037692521368204c51d271c80330` |

## Tranche 19 verification

Started clean at `fe9c7f0d90` with master `0129199622` already contained. Proof head `e485cd5e3a` adds five modules, 361 lines and twelve named theorems. In a fresh output directory Lean 4.35.0 compiled `HasseActiveFrames HasseSlotLoop HasseChildSchedule HasseRootReturn HasseSuspendedSolver` in that order with `-j2 --trust=0 -DwarningAsError=true`. Single-threaded `leanchecker -v` replayed all five. The audit and all five sources matched the build copies byte for byte. The unchanged dependencies were reused and the historical executable checks were not rerun.

The combined audit checked 195 modules, 9,765 stored entries, 9,744 declarations and 6,013 theorem entries. It prints 1,438 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. The scan of 197 changed Lean files found only two English uses of “admit” and the audit diagnostic mentioning “axiom”. The theorem `headline_of_suspended` remains conditional.

The formal scope on page 4 records the supplied child traces and root cleanup. Two Tectonic 0.17.0 renders with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `2898f3b6458e59ba2396ea7c218a7330ea2777309253d1cf10552550ae1215fa` |
| paper.pdf | `8e7ad9b0d125a311e97b30cdcd8254dc10dfd87376c804264a3d07a526e4e08e` |

## Tranche 18 verification

Started clean at `399d8546af` with master `0129199622` already contained. Proof head `1cac2bb929` adds four modules, 272 lines and eight named theorems. All 186 unchanged report sources matched their dependency build copies. In a fresh directory Lean 4.35.0 compiled `HasseBankSweep HasseTupleFrames HasseShiftSweep HasseRootCount` in that order with `-j2 --trust=0 -DwarningAsError=true`. Single-threaded `leanchecker -v` replayed all four. The unchanged modules and historical executable checks were not rerun.

The combined audit checked 190 modules, 9,662 stored entries, 9,641 declarations and 5,964 theorem entries. It prints 1,426 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. A scan of all 192 changed Lean files found only two English uses of “admit” and an audit diagnostic mentioning “axiom”. The theorem `headline_of_seeded` still requires a `SeededSolver`.

The revised scope note on page 4 describes the supplied child run. Two Tectonic renders using `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `85897562c2f893dac4bd5b450b694b7feaa4f94556fb14ebf883ef1c8b97cbd0` |
| paper.pdf | `f5c5da1f9157455da774de3fa4ba656977760d3d47c386a14a75acb456d7978c` |

## Tranche 17 verification

Started clean at `7dbfcd6294`, already containing master. Proof head `65da0c8910` adds three modules, 461 lines and 12 named theorems. The 183 unchanged report sources matched the dependency build copies. Lean 4.35.0 compiled `HasseSignedOffsets` and `HasseSlotFrames` in a fresh directory, then `HasseSeededSolver` in another fresh directory using those objects. All three passed `-j2 --trust=0 -DwarningAsError=true`, matched the development objects byte for byte and passed single-threaded `leanchecker -v` replay. Historical executable checks were not rerun.

The expanded audit checked 186 modules, 9,607 stored entries, 9,586 declarations and 5,939 theorem entries. It printed 1,418 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. The scan of 188 changed Lean files found only two English uses of “admit” in comments. The theorem `headline_of_seeded` remains conditional.

Two cached Tectonic renders with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` yielded identical four-page PDFs. The page 4 scope note distinguishes the verified operations from the open recursive solver.

| File | SHA-256 |
| --- | --- |
| paper.tex | `7fe83a92f701c4af471abf7c91a2e472081ce3e6ed438b9fd35a1e7aaa8eb176` |
| paper.pdf | `961d38a6ecaee76e3c47a8b704b2c8318c5aa0d642c87e2fc824b5fa4e85bd3f` |

## Tranche 16 verification

Started clean at `378f8ca174` with master already contained. Proof head `c93b5c44e0` adds five report modules, 486 lines and 16 named theorems. The 178 unchanged report sources matched their dependency build copies. In a fresh output directory Lean 4.35.0 compiled `HasseEmptyOperands HasseEmptyKernel HasseEmptyTime HasseActiveCensus HassePointDispatch` in that order with `-j2 --trust=0 -DwarningAsError=true`. All five objects matched the development build byte for byte. Single-threaded `leanchecker -v` replayed all five. The historical executable checks and unchanged dependencies were not rerun.

The expanded audit checked 183 modules, 9,493 stored entries, 9,472 declarations and 5,869 theorem entries. It printed 1,406 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. A scan of the 185 changed Lean files found no proof escapes. The only matches were English prose in two comments and an audit error message.

The page 4 scope note now states what runs for empty and nonempty cores. Two cached Tectonic renders with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `5427d4079439ece2882827036ada20aadffdcf07765d4eb536add95df258b671` |
| paper.pdf | `a70d8df9adfc7bc0483e261577ac79752e8d6e0088fba10bb8cdc200ff881497` |

## Tranche 15 verification

Proof head `16b931cc9d` adds four modules (603 lines, 19 named theorems including five private lemmas). All four compiled from source with Lean 4.35.0, `--trust=0` and warnings as errors. The 174 unchanged report dependencies matched their cached build sources. The fresh module sources and audit matched the worktree byte for byte. Kernel replay with `leanchecker -v HasseWidthBuilder HasseUnaryPower HasseScale HassePointSolver` passed for all four. Unchanged modules and historical executable checks were not rerun.

The expanded `lean/HasseCoverAudit.lean` checked 178 modules, 9,367 stored entries, 9,346 declarations and 5,796 theorem entries, with 1,390 principal names. The axiom union was `Classical.choice`, `Quot.sound` and `propext`. A scan of all 180 changed Lean files found no proof escapes. Both matches for “admit” were English prose in comments in HasseEvaluation.

The four-page paper now states the width construction and the remaining point solver assumption. Two cached Tectonic renders with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` agreed byte for byte.

| File | SHA-256 |
| --- | --- |
| paper.tex | `a11b417d19bb6ba022fd191e6f06ab5bfed4af4a80247ce2aabe49b0855557bb` |
| paper.pdf | `5e763fd40a202f7e7a5e6573e297175b03b8befce25cb12cf47031fdae892984` |

## Tranche 14 verification

Started clean at `142b58ef92` with master `0129199622` already merged. The five new modules at `39363482c1` were checked under `/tmp/math-lean-build.lock` with 123 GiB free. Append `HasseSampleSweep HasseSampleRound HasseSweepBound HasseSweepMount HasseSweepStage` in that order to the tranche 13 build list. The second build used an empty output directory with the preceding fresh objects for the 169 unchanged modules. All 169 dependency sources matched byte for byte. The compiler command was `lean -j2 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`.

All five objects matched the development build byte for byte. Single-threaded `leanchecker -v` replayed all five. The updated combined audit checked 174 modules, 9,226 stored entries, 9,205 owned declarations and 5,708 theorem entries. It printed 1,376 principal names including 22 new theorems and the stage and bounded-stage definitions. Only `Classical.choice`, `Quot.sound` and `propext` occurred. The scan of 176 changed Lean files against master found no proof placeholders, native decision calls or axiom declarations outside comments and strings. Unchanged modules were not replayed and historical executable checks were not rerun.

## Tranche 13 verification

Started clean at `1bf0a52d2f`. Master `0129199622` was already merged. The four new modules at `f32d947a9c` passed `lean -j2 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` twice under `/tmp/math-lean-build.lock` with 124 GiB free. The final run built all four in an empty directory using the preceding fresh objects for 165 unchanged dependencies, whose sources matched byte for byte. The four new objects matched between builds. Append `HasseChildFrame HasseFrameSolve HasseFrameSamples HasseFrameWidth` in that order to the tranche 12 build list. Single-threaded `leanchecker -v` replayed those four modules. Unchanged modules and historical executable checks were not rerun.

The combined audit checked 169 modules, 8,763 stored entries, 8,742 owned declarations and 5,481 theorem entries. It prints 1,352 principal names including all 29 new theorems. The axiom union was exactly `Classical.choice`, `Quot.sound` and `propext`. The 171 changed Lean files against master scanned clean for proof placeholders, native decision calls and axiom declarations outside comments and strings.

## Tranche 12 verification

Started clean at `d27d9c92f2` with master `0129199622` already merged. The three new modules at `af291d26cd` compiled twice under `/tmp/math-lean-build.lock` with 125 GiB free, using `lean -j2 --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`. The second build used an empty output directory. All 162 unchanged dependency sources matched the previous fresh builds byte for byte. The new objects matched between builds. Single-threaded `leanchecker -v HasseEmptyWidth HasseEmptyMount HasseEmptyBounds` passed. Append those names in that order after the tranche 11 modules for reproduction.

The combined audit checked 165 modules, 8,660 stored entries, 8,640 owned declarations and 5,405 theorem entries. It prints 1,323 principal names including all 23 added theorems. The axiom union was exactly `Classical.choice`, `Quot.sound` and `propext`. The 167 changed Lean files against master scanned clean for placeholders, native decision calls and axiom declarations outside comments and strings. Unchanged dependencies were not replayed and the historical executable checks were not rerun.

## Tranche 11 verification

Started clean at `7ccfc7128a` with master `0129199622` already merged. The changed Lean sources at `44c12a2fbd` passed local verification under `/tmp/math-lean-build.lock` with 125 GiB free.

* `HassePointStack` compiled twice with `lean -j2 --trust=0 -DwarningAsError=true -o HassePointStack.olean HassePointStack.lean`. The fresh build used an empty output directory and the previous fresh objects for the 161 unchanged modules after byte comparisons of their sources. The two new objects matched byte for byte. Single-threaded `leanchecker -v HassePointStack` replayed the changed module. To reproduce the full build, append `HassePointEvaluation HassePointStack` in that order to the historical tranche 9 list.
* The updated audit ran with the same compiler flags over 162 modules, 8,435 stored entries, 8,415 owned declarations and 5,274 theorem entries. It prints 1,300 principal names, including the 27 new theorems. The axiom union was exactly `Classical.choice`, `Quot.sound` and `propext`. The source count is 1,653 named proofs, 1,632 public and 21 private. The two report trees and both drivers scanned clean for proof placeholders, native decision calls and axiom declarations outside comments and strings.
* This tranche did not rerun the historical executable checks or replay unchanged dependencies. The general headline remains conditional on `EvalStageBounded`.

## Tranche 10 verification

Started clean at `dfc1a2edc8` with master `0129199622` already merged. The proof and audit sources at `e26ab0cc20` passed the following checks under the shared build lock.

* The one new report module, `HassePointEvaluation`, compiled twice with `lean -j2 --trust=0 -DwarningAsError=true -o HassePointEvaluation.olean HassePointEvaluation.lean`. The second run used an empty output directory and the previous fresh build of the 160 unchanged dependencies after comparing their sources byte for byte. The new objects matched. Single-threaded `leanchecker -v HassePointEvaluation` replayed the changed module. The first attempt at the second build hit a thread creation error. The retry used two explicit workers and a higher virtual address limit.
* The updated `HasseCoverAudit.lean` ran with the same Lean flags and audited all 161 modules. It found 8,202 stored entries, 8,182 owned declarations and 5,174 theorem entries. The axiom union was exactly `Classical.choice`, `Quot.sound` and `propext`. The audit prints 1,273 principal names, including all 13 new theorems. The source count rises to 1,626 named proofs with 1,605 public and 21 private. There are no new placeholders or native decision calls.
* To reproduce from scratch, append `HassePointEvaluation` to the build order below before running the current audit. The full dependency replay and executable checks below are historical results from tranche 9.

## Tranche 9 verification

The proof sources of this pass were final at `0ea896dcadae6c31573a54da51fa190b94cc235f` and were checked with the repository pin, Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) via elan and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package checkouts of that development build matched the lockfile and were clean; the pinned package libraries were read from it. The fresh proof build used a new empty output directory and only the pinned package libraries. The Lean builds and replays ran under the named lock `/tmp/math-lean-build.lock`, with 133 GiB free before and 127 GiB after. When the build was ready, another lane's kernel replay held the lock and two runs were queued ahead. The build waited in the queue and took the lock in turn. No fetched scripts or hooks were run. The fresh build, audit, public pass, executable checks and replay ran from 01:11 to 01:43 PST on 2026-12-22, with 607 s of compile time.

This pass started at the PR head `b92c07c14eadf6fdfa02a8de2989ed8658594818`. Master was unchanged at `0129199622` and already merged. The preceding pass incorporated it with the merge `4151f3f4ed`, where only the catalogue overlapped.

All **160 modules** passed fresh compilation with warnings as errors and single-threaded kernel replay. There were 137 counting-report modules and 23 companion modules. Every compiled object matched the lane's development build byte for byte. All modules were compiled in one new directory in the order listed below and replayed together in one `leanchecker` run. The audit ran against the complete set. The module counts exclude the two verification drivers.

| Audit | Count |
| --- | ---: |
| Module constant entries | 8,150 |
| Declarations attributed to the owning module | 8,130 |
| Theorem entries including generated theorems | 5,138 |
| Named source theorems and lemmas | 1,613 |
| Public names individually checked with `#print axioms` | 1,592 |
| Private named proofs | 21 |
| Distinct axioms used | 3 |
| Additional axioms | 0 |
| Placeholders or native decision calls | 0 |

The [combined audit](lean/HasseCoverAudit.lean) checks the axiom dependencies of all owned declarations including private and generated ones. It prints 1,260 principal results individually, 118 of them from `HasseLagrange` and `HasseLagrangeTime`, 130 from `HassePoints` and `HasseEvaluation` and 19 from `HassePointReader`. An additional pass printed every public theorem and lemma. Of these, 95 used no axioms, 154 used only `propext`, 2 used only `Quot.sound`, 269 used `propext` and `Quot.sound`, 2 used `Classical.choice` and `Quot.sound`, and 1,070 used all three. The last group includes `HasseCounting.Exec.countBits_exact`, `HasseCounting.Stack.Ctrl.headline_of_consumer`, `HasseCounting.Stack.Cons.headline_of_stage`, `HasseCounting.Stack.Cons.headline_of_interp`, `HasseCounting.Stack.Points.headline_of_points` and `HasseCounting.Stack.Points.headline_of_eval`. A source scan checked both standalone trees, the audit and the executable checks, outside comments, for proof placeholders, native decision calls and new axiom declarations.

**Reproduction.** Copy the Lean sources from [the counting report](research/reports/2026-11-29-hasse-vertex-cover-fpt/) and [the companion report](research/reports/hasse-vertex-integrity-gkz/) into a single empty directory, keeping the bare module names. Copy [HasseCoverAudit.lean](lean/HasseCoverAudit.lean) and [HasseCoverChecks.lean](lean/HasseCoverChecks.lean) beside them. Set `ELAN_TOOLCHAIN` from `lean/lean-toolchain` and put this directory first on `LEAN_PATH`, followed by the dependencies' pinned library directories. Use `LEAN_NUM_THREADS=2` for compilation. In that directory compile each stem below with `lean -DwarningAsError=true -o NAME.olean NAME.lean`. After compiling all four groups, run `lean -DwarningAsError=true HasseCoverAudit.lean` and `lean -DwarningAsError=true HasseCoverChecks.lean`. Replay the named modules with `LEAN_NUM_THREADS=1 leanchecker -v` followed by their names. The four groups below are in build order.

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
ExactBumpScore ExtensionFibre FacetDeficit HasseFiniteTarget HasseStackCode HasseWords
HasseAddTrace HasseRows HassePositions HasseLabelCount HasseGapBoard HasseInterpolation
HasseIntervals HasseOrders HasseInput HasseGreedy HasseCount HasseBatch HasseMagnitude
HasseStages HasseSampling HasseCost HasseSamples HasseStored HasseBitBudget
HasseFractions HasseDeterminants HasseSystemSize HasseCramer HasseSolveBudget
HasseInterpolationSize HasseReconstructionSize HasseRecovery HasseEnumeration
HasseMinorOrder HasseMinorChecks HasseTable HasseQuotient HasseExecutableRows
HasseExecutableLoop HasseExecutablePoint HasseExecutableGrid HasseNumbering
HasseExecutableCount HasseDecode HasseSeek HassePorts HasseOutputTrace HasseUniform
HasseBitAddress HasseSuffixCover IntervalDifference JumpMoments LastEventWindows
MixedRadixLift ModularJumpExchange ModularMarkerOrder ModularPrefix ModularRankPolynomial
NormalCapacity OnePointFibre PrimeFibreUnits PrimePowerWindow RadialBranchArithmetic
RankWindowArithmetic RowForcing SmallBoxFrobenius StablePrecision TwinWidthCounting
UnimodularVertex VertexCoverGap WilsonLift

HasseProduct HasseDivideDigit HasseMultiplier HasseTimesTrace HasseDivision HasseDivider
HasseDivideTrace HasseRowAddress HasseMatrixAccess HasseReadoutTrace HasseReadoutTime

HasseMount HasseWordRoutines HasseTwos HasseALU HasseSignedDivide HasseRecords HasseLoops

HasseFlow HasseUnaryFlow HasseOdometer HasseOffsetSweep HasseOrderFilter HasseCoreOrders
HasseCoreOracle HasseTypeNumbers HasseCensusFlow HasseCoverFlow HasseOrderSetup
HasseOrderLoop HasseWordFlow HasseOrderTerm HasseTableFlow HasseDeterminant HasseMinorBuild
HasseMinorSweep HasseMinorRounds HasseGridFilter HasseGridTables HasseGridLayout HasseGridSize
HassePairs HasseController HasseStage HasseConsumer HassePoints HasseLagrange HasseLagrangeTime
HasseEvaluation HassePointReader
```

**Executable checks.** [HasseCoverChecks](lean/HasseCoverChecks.lean) checks the full evaluator on antichains of sizes 0 through 9 against the encoding of $n!$. It checks recovery on singular all-one and all-zero two-by-two matrices with populations $(1,1)$ against 6 and 0. For chains through size 7 it tests cover size and order count, then runs the comparison controller for its exact transition count on every pair and checks the entire resulting store. It checks both input carries for every pair of six-bit summands, all 4,096 products, 4,032 nonzero-divisor quotient and remainder pairs, and three signed division controller examples. It runs each new routine for exactly its proved transition count and compares every register of the final store. This covers addition, subtraction, negation, the sign test and multiplication on all 1,024 pairs of five-bit words with values in $[-16,16)$, exact signed division on all 219 pairs $(qy,y)$ in that range with $y\ne0$, and reading and overwriting each record of a four-record table of width three. Flows run through their compiled code. The offset sweep runs for every coordinate count $r$ and degree bound $M$ below four and must make $\binom{M+r}{r}$ passes. The order sweep runs on tuples of length below five, once with an oracle that never reports a relation and once with the unary comparison of entries, and must make $h!$ and one passes. With the table oracle it runs on the cores of chains of sizes 0, 3 and 4 and of two disjoint two-element chains. Its pass counts must equal the evaluator's numbers of candidate orders, 1, 1, 1 and 6. Every sweep must restore its input stacks and leave its scratch stacks empty. The census flow runs on the cores of chains of sizes 0, 3 and 5 and of two disjoint chains of sizes two and three and of sizes three and three. Each core is read in four arrangements: increasing, decreasing, rotated by one, and odd positions before even ones. On the two-chain inputs these arrangements give different censuses. The census stack must equal the census of the order that the word names, and every other stack must be restored. The greedy cover followed by the order setup runs on chains of sizes 0, 3 and 5, on two disjoint chains of sizes two and three, and on divisibility among $1,\dots,6$. The core stack must hold the label numbers of the evaluator's core, and three further stacks the first tuple and the digit bound of the order sweep and the length of the core. Every other stack must be restored. The order stage runs from the encoded input on chains of sizes 0 and 3, on two disjoint chains of sizes one and two and of sizes two and two, and on divisibility among $1,\dots,4$. Its consumer counts the rounds that call it and copies each census onto a second stack. The count must equal the evaluator's number of candidate orders. The second stack must hold the censuses of the core orders in the order of the sweep. Every other stack must be restored. The word flows run at width 8 on all 160 pairs of a value in $[-16,16)$ and one of $-16,-5,0,7,15$. Addition, subtraction, negation and multiplication must leave the exact word and empty every other stack of the unit. The sign test must branch on the sign and restore every stack. The unary-to-word flow runs at width 8 for every $n<20$, and must leave the word of $n$ and restore every other stack. The factorial product runs at width 24 on the lists $()$, $(0)$, $(1,0)$, $(3,2,0,1)$, $(5)$ and $(4,4)$, from the values 1 and $-3$. It must leave the word of the product and restore every other stack. Exact division runs at width 10 on all 992 pairs $(qy,y)$ with $q$ and $y$ in $[-16,16)$ and $y\ne0$, and must leave the word of $q$ and empty every other stack of the unit. For every pair $i,j<4$ a flow reads record $i$ of a four-record table of width three onto the left operand, negates it and writes it back as record $j$. The table must change in record $j$ only, and the index and scratch stacks must be empty. The determinant flow runs on the $1\times1$ matrix $(3)$, on $\begin{pmatrix}1&2\\3&4\end{pmatrix}$ and on two $3\times3$ matrices at width 8. At width 4 it runs on a $3\times3$ matrix of determinant 24, whose word wraps modulo 16. At width 10 it runs on a $3\times3$ matrix with negative entries and on a $4\times4$ matrix. The accumulator must hold the word of the cofactor expansion along the first row, and every other stack must be restored. The minor sweep runs at width 7 on the $2\times1$ tables $(1,2)$, $(1,1)$ and $(0,2)$ and on the $3\times2$ tables with rows $(1,1),(2,4),(3,9)$ and $(1,1),(2,4),(3,6)$. Its failure count must be empty exactly when `Exec.test` accepts the rational matrix, and every other stack must be restored. The grid filter runs at width 7 with one inactive column on $D=(1,-2)$ and $B=(1,1)$ for four grid points, and on $D=(0,0)$ and $B=(1,2)$ for three. Its bits must equal `Exec.pass` of `perturb D B` at the points $1,\dots,G$ with the last on top, and every other stack must be restored. The table flows run for the core lengths 0, 1 and 2 at widths 5, 9 and 9. They must leave both tables and the numbers of slots and types, and restore every other stack. The tables and the grid filter run for the empty core order over two and three labels with three and four grid points at width 7. The bits must equal the membership bits of the grid of `Exec.fixed []`. The size flows run for the core length 0 and zero to three labels. They must leave `points 0 n` and the width in unary and restore every other stack. The controller check runs the order stage on chains of sizes 0, 1, 3 and 4 with a consumer that adds one per core order at width 8: the accumulator and the word of one are laid down before the loop, the unit adds the word of one in each round on a core order, and the word of one is dropped after the loop. On a chain every core order has one extension, so the total is the count. The preparation and the loop must stay within the summed bound, leave the word of one on the accumulator, and restore the word of one and every other private stack. The cleanup and the readout must take exactly the sum of their costs, leave the value port with the reversed accumulator word of one, and empty every other port. The whole controller body, the two stages composed, must then run from the encoded input to the same final store in exactly the sum of the two stage counts. The consumer of a stage then runs at width 8 on chains of sizes 0, 1, 3 and 4 and on antichains of sizes 0 through 5. A stub interpolation stage pushes the word of one, which is the interpolation value of every core order there, and its term stage, the preparation, the rounds, the cleanup and the readout run through their compiled code. The first stage must stay within the summed bound, leave the total on the accumulator and the bit length on its stack, and empty every other private stack. The cleanup and the readout must take exactly the sum of their costs and leave the value port with the reversed word of the total, with every other port empty. The bit length flow of the interpolation stage runs for zero to five labels: it must lay `n²+2` cells down on the bit length stack within its bound and restore every other stack. The grid stage runs in the store of a round for the empty core order over zero and one labels: from the round's store of the order stage, with the bit length on its stack and every other stack empty, it must leave the grid store of the round's core order on the layout stacks, within the bound `gridOfCost`, and change no other stack. The run for zero labels takes 758,147 transitions. The unreduced pairs layer runs at width 8 on every combination of the values $-3$, 0 and 2 for the four components of two pairs and the scalars $-5$ and 3: 162 cases. Multiply, add, negate, scale, move and copy must each take exactly their cost, leave the words of the exact integer components on the output pair, keep the stacks they restore and empty every other stack. The Lagrange stage runs on the two pairs $(1,3)$, $(2,5)$ over the common denominator 1 at pair width 24, and on the three pairs $(1,3)$, $(2,-5)$, $(3,2)$ over the common denominator 2 at pair width 44, with the output at width 8 and the bit length on a stack of its own. It must stay within `lagrangeCost`, leave the words of the values 1 and 13 on `out`, keep the bit length and empty every other stack: 28,576 transitions within 37,527, and 147,857 within 186,065. The point reader runs on every bit pattern of the grid points $1,\dots,G$ for $G\le6$, 127 cases, with one point and two count cells already on its output stacks. It must stay within `readerCost G`, prepend the retained points in increasing order and add their number to the count, and empty the bits, the current point, the flag and its scratch stack. These runs use a burst simulator that counts the transitions up to the exit label, the halt transition excluded. These runs copy the store into an array every 32 transitions. Otherwise a store built by repeated updates reads each stack through every earlier update. The full evaluator can be expensive even for a small nonempty core. The chain tests exercise the cover, ordering and access routines separately.

**Independent finite check.** In the preceding verification, for each label set of size zero through four, an independent Python enumeration looped over all subsets of the off-diagonal comparison pairs and retained the transitive ones. It found 1, 1, 3, 19 and 219 posets respectively. It checked the greedy cover against all vertex subsets and counted words by a direct recurrence that either ends a slot or removes one occurrence of an allowed type. After multiplying by the type factorials and summing over core orders, every answer agreed with direct permutation enumeration. In 22 cases the greedy cover left comparable outsiders. This tests the combinatorial reduction only.

## Tranche 9 manuscript

[LaTeX](preprints/hasse-vertex-cover-fpt/paper.tex) and [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf), four pages. In this pass one sentence of the formal-scope note on page 4 changed. It said that the consumer's array solves and interpolation on stacks remain written arguments. It now says that the consumer's grid points and interpolation run on stacks and that the point evaluation's array solves remain written arguments. Lean proves the grid stage in a round, the point reader and the Lagrange stage on stacks within polynomial bounds, so the new sentence claims no more than Lean proves. No other text changed, and no novelty or priority wording was touched. The PDF was rendered with the existing Tectonic 0.17.0 binary, run as `--only-cached --untrusted` with `SOURCE_DATE_EPOCH=1797897600`. Two independent builds gave byte-identical PDFs. Their standard output had no warning. At 70 dpi, pages 1 to 3 render pixel-identical to the preceding PDF, and the page count stays at four. Every font is embedded.

| File | SHA-256 |
| --- | --- |
| paper.tex | `6bb3468bbe40b0882d74d76649c160628d4435db407027c5836b9f192602c1cf` |
| paper.pdf | `82528b8295480062a47791c160508428899d944a69653066c6081272253d0a59` |

## Tranche 10 manuscript

The page 4 scope note now identifies the verified one-coordinate cell update and leaves general array solves on stacks open. The four-page PDF was rendered with the cached Tectonic resources, `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600`.

| File | SHA-256 |
| --- | --- |
| paper.tex | `bd6b2ff72ea09d7be633f8d7e505e559c67e99a519239242473e4406a37af3ac` |
| paper.pdf | `c1dfb6d3b20eb769c87d969502c3fda473d71faa573e61d46f8ff67d5c365f15` |

## Tranche 11 manuscript

The page 4 scope note now describes the separate empty-core flow at a supplied width. The four-page PDF was rebuilt with cached Tectonic using `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600`.

| File | SHA-256 |
| --- | --- |
| paper.tex | `77c41e4d2bef9b2d233acd7923a924bc980177fede01393405dde0111a139261` |
| paper.pdf | `946b128e1ba3750b404158b29bcefcdea76e3d459eb164adc333c7867aa19c8c` |

## Tranche 12 manuscript

The formal scope on page 4 now records polynomial-time computation of the empty-core width and records. General array solves remain open on stacks. The four-page PDF was rendered with cached Tectonic using `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600`.

| File | SHA-256 |
| --- | --- |
| paper.tex | `0ff04f2359d65032479b7a52bbd0208af7c1df32f87178395dd4ffc26312b203` |
| paper.pdf | `a3b8fd352b9ab9abb4b7e833709403bb1a61cc65638d1ec2f40199a681630c61` |

## Tranche 13 manuscript

Page 4 records signed target shifts on stacks and exact Cramer division. The recursive stack solve remains open. Two cached Tectonic builds with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` yielded identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `4695c406819b6f3b0bf5af5d50925ee509380135e41fa21c8d415639b607cc53` |
| paper.pdf | `ce3ce2cb750f39ce6cab28df62767ce9df9cc3b1b75aa8c25bb72965cdd186f5` |

## Tranche 14 manuscript

The formal-scope note on page 4 states that the sample loop is checked given a width and point solver. It leaves general width construction and recursive stack solves open. Two cached Tectonic runs with `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797897600` produced byte-identical four-page PDFs.

| File | SHA-256 |
| --- | --- |
| paper.tex | `b9b13a0a419d77b4a56673484c77168bd1544418db811c03d393e3392ee28fc3` |
| paper.pdf | `f1945e257a17f1a1849d394a7fbb083d94b7cdb6b3ae0199c90fde0e721a66c0` |
