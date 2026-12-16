# Verification of PR #187

**PARTIAL.** Lean proves that an executable evaluator returns the exact binary number of linear extensions from the original encoded input, with no cover, core order or genericity witness supplied. It proves a fixed-parameter bound on the number of algebraic stages. The [paper](preprints/hasse-vertex-cover-fpt/paper.pdf) gives a bit-time argument. The preceding pass added a [routine library](#routine-library) for one finite controller. This pass adds [structured flows](#structured-flows-and-enumeration) that compile to the framed program form of the remaining obligation, with a frame rule. On them it enumerates the core orders and the offset vectors on stacks, with exact cost bounds, and links the order enumeration to the evaluator's sum. The order enumeration reads its comparisons from the encoded table through the existing comparison query. For a core order given as a word of indices, a [census flow](#structured-flows-and-enumeration) counts the vertices of each type on stacks, and that count is the evaluator's tally. **Lean still needs a proof that a single deterministic machine returns the count within that bit-time bound.**

## Statement checked

This pass started at the PR head `1f63c7818e72dff6ca2260bbfd31e1246574507d`. Merge `614eef1d0f5ea8b629771c185ebc6413f5053c36` incorporated master `b7622164213055638ac43ca57889c26d41ce7f3c` (PR #190). Only the catalogue overlapped. The entries of PRs #183, #187, #189 and #190 are kept in PR order. The merge did not change the toolchain, Lakefile or manifest. Earlier passes started at `d2aea832a6f2564d07f35eb07247cf9164a65c42` and `decc3ea2be6eee87b91c5a1e04c7bd9fe6db944d`, with original PR head `294dd8653d2158f303042e759c5ec46dcddaf641`. Their merges `d6f697b30e6fc5aa3fbb5ac790afb91174328f94`, `ed8b4128bdf2154f1f74192367547533df2f2c98` and `707357b78f01ae21a357bc0a66fccc506a38f2c4` had incorporated master `1494dc769529f91c7a008440a52390bc0b898447` (PR #183), `8f73672eb43ffd53f57d53417920a7250333fcf0` and `a2c2aa55891db534cfbf7047acb494dabe74bf93` (PR #165). The PR uses two independent report directories. It has no entries of its own in the package root or manuscript map. All master imports and catalogue entries are preserved. The new proofs continue the report's standalone Lean module layout.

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

The modules below are new in this pass. They are building blocks for the single controller. No theorem below discharges `Stack.Computes`.

[HasseFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFlow.lean) defines flows built from single code blocks, sequencing, tests, loops with a code-level test and calls of mounted routines. Each flow compiles to labeled stack code on labels of its own finite type. A derivation `Runs p s t m` records a run from store `s` to store `t` in exactly `m` transitions. `Runs.trace` turns it into a trace of any program in which the flow's code is placed, with the same count. `Flow.framed_trace` places a flow over the port stacks as the body of the framed program used by `Stack.Computes`, so a controller written as a flow yields exactly the trace that obligation asks for. `Runs.frame` is a frame rule: a flow whose code never names stack `A` runs in the same way whatever `A` holds, and leaves `A` unchanged. A call accepts any routine placed on renamed stacks (`Routine.onto_trace`). A program whose final labels halt serves as a routine with those labels as exits (`routineOf_trace`).

[HasseUnaryFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnaryFlow.lean) keeps a list of natural numbers on one stack, each number as a run of true bits closed by a false bit. [HasseOdometer](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOdometer.lean) keeps a tuple in $[0,b)^m$ on one stack, least significant digit first. One decrement step takes the tuple of rank $r>0$ to the tuple of rank $r-1$, and the tuple of rank zero to the last tuple while raising a flag. `visits` and `visits_injective` prove that round $j$ of a sweep meets the tuple of rank $b^m-1-j$ and that every tuple is met exactly once. [HasseOffsetSweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOffsetSweep.lean) runs the body only on tuples whose digit sum is at most $M$. `sum_rounds` proves that summing over those rounds is summing over the offset vectors of degree at most $M$ in $r$ coordinates.

[HasseOrderFilter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderFilter.lean) counts, in unary, the pairs of positions $p<q$ of a tuple with equal entries and those with `rel w[q] w[p]`. The relation comes from an oracle flow given only by its specification: it pushes `rel x y` when two stacks hold $x$ and $y$ below a bound, in every store satisfying a property that the check's own writes preserve. `violations_nil` proves that nothing is counted exactly when the entries are distinct and no later entry is related to an earlier one. [HasseCoreOrders](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreOrders.lean) reads a tuple of $h$ indices below $h$ as entries of a duplicate-free list `cs` of length $h$. `sum_orders` proves that the rounds without violations of `lessAt cs` name exactly the orderings of `cs` with no later entry below an earlier one, each once. With `cs` the computed core, `total_rounds` states the evaluator's `total I` as a sum over these rounds.

[HasseCoreOracle](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreOracle.lean) supplies that oracle from the input. The label numbers of the core lie on one stack as a unary list. Two indexed reads copy the numbers of the entries named by $x$ and $y$ onto the row and column stacks of the [comparison query](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMatrixAccess.lean). The query runs as a routine on five stacks of the caller and exits with the table entry. `coreOracle_spec` proves that this flow answers `lessAt cs` for all entries below the length of `cs`. `coreSweep_runs` runs the order sweep on the input's core with this oracle. An empty core needs no comparisons.

[HasseTypeNumbers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTypeNumbers.lean) computes every type number from three scans of a core order. Each scan records one more than the last position where a test holds. The position of a core vertex and the lower endpoint of an outsider scan the order forward. The back endpoint scans it backward. `typeNum_scans` proves that the three scans give the type number that `Exec.kind` assigns. `census_tally` proves that counting these numbers over all vertices gives the evaluator's tally. [HasseCensusFlow](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusFlow.lean) runs the scans as passes over a word of indices into the unary list of core label numbers. A pass reads the label number of each entry and asks an oracle flow about it and the current label. The position pass compares the two numbers for equality with `eqOracle`. The endpoint passes ask the comparison table, in either orientation, with `askOracle`. Both oracles are stated in HasseCoreOracle. The type number is assembled in unary, and `bumpFlow` of HasseUnaryFlow increments its census entry in place. `censusFlow_runs` proves that the census flow leaves the census of the order that the word names and restores every other stack. `digitType_eq` identifies each step's number with the type number of the order.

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

The offset and order sweeps combine these costs; `offsetSweep_runs` and `orderSweep_runs` state the totals. The census bound `censusCost` and its per-label part `labelCost` are explicit polynomials in $h$, $S$, $n$ and the number of types, defined in the module. Each flow returns its scratch stacks to empty. The costs assume prepared operands and scratch.

## Remaining obligations

[HasseBitAddress](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBitAddress.lean) proves `headline_of_computes`. A sufficient remaining witness is a **single** choice of finite stack and label types, entry label and program body, together with `Nat.Primrec f` and `Stack.Computes entry p f d` for one absolute $d$. For every valid input and every cover bound $k$, the body must run from the separated unary size and comparison table to the trim label with only a big-endian word left. Its value must be the count. The body transitions plus that word's length must be at most $f(k)(L+1)^d$.

1. The core orders and the offset vectors are now enumerated on stacks, the order sweep reads its comparisons from the input table, and the census of types for an order runs on stacks. One piece of this step remains: the restricted alphabets and the recursion over alphabet sizes must run on stacks. This means the arrays indexed by offset vectors at each alphabet size, built with the [record table](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecords.lean) or the offset sweep.
2. Compute the word width from the input and move operands between the table and the [register file](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseALU.lean). Call the signed routines on the right sides, minors, determinants, fraction operations and the final exact division, and connect the size bounds to every intermediate value. The routines are exact for every operand in range, but they are not yet called on these values.
3. Link the greedy cover, order loop with the census as its body, grid filter, array solves, interpolation, factorials and sum into one controller. Prove its trace including cleanup and its total uniform bound. The executable equality and the separate traces alone give no witness for `Stack.Computes`.

The [research report](research/reports/2026-11-29-hasse-vertex-cover-fpt/) also discusses jump profiles, modular width and other applications. The audit includes the Lean lemmas in both report trees. This receipt concerns the Hasse vertex-cover counting headline only.

## Local verification

The proof sources at commit `a8fc8f77b9032c4f00022b604562ea405b86c20a` were checked with the repository pin, Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) via elan and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package revisions matched the lockfile. The fresh proof build used a new empty output directory and only the pinned package libraries. All Lean builds and replays ran under `flock /tmp/math-lean-build.lock` with over 336 GiB free. No fetched scripts or hooks were run.

All **137 modules** passed fresh compilation with warnings as errors and single-threaded kernel replay. There were 114 counting-report modules and 23 companion modules. Every compiled object matched the corresponding independent development build byte for byte. All modules were compiled in one new directory in the order listed below and replayed together in one `leanchecker` run. The audit ran against the complete set. The module counts exclude the two verification drivers.

| Audit | Count |
| --- | ---: |
| Module constant entries | 4,689 |
| Declarations attributed to the owning module | 4,675 |
| Theorem entries including generated theorems | 2,967 |
| Named source theorems and lemmas | 929 |
| Public names individually checked with `#print axioms` | 908 |
| Private named proofs | 21 |
| Distinct axioms used | 3 |
| Additional axioms | 0 |
| Placeholders or native decision calls | 0 |

The [combined audit](lean/HasseCoverAudit.lean) checks the axiom dependencies of all owned declarations including private and generated ones. It prints 439 principal results individually. An additional pass printed every public theorem and lemma. Of these, 50 used no axioms, 59 used only `propext`, two used only `Quot.sound`, 160 used `propext` and `Quot.sound`, two used `Classical.choice` and `Quot.sound`, and 635 used all three. The last group includes `HasseCounting.Exec.countBits_exact`. A source scan checked both standalone trees, the audit and the executable checks for proof placeholders, native decision calls and new axiom declarations.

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
HasseCoreOracle HasseTypeNumbers HasseCensusFlow
```

**Executable checks.** [HasseCoverChecks](lean/HasseCoverChecks.lean) checks the full evaluator on antichains of sizes 0 through 9 against the encoding of $n!$. It checks recovery on singular all-one and all-zero two-by-two matrices with populations $(1,1)$ against 6 and 0. For chains through size 7 it tests cover size and order count, then runs the comparison controller for its exact transition count on every pair and checks the entire resulting store. It checks both input carries for every pair of six-bit summands, all 4,096 products, 4,032 nonzero-divisor quotient and remainder pairs, and three signed division controller examples. It runs each new routine for exactly its proved transition count and compares every register of the final store. This covers addition, subtraction, negation, the sign test and multiplication on all 1,024 pairs of five-bit words with values in $[-16,16)$, exact signed division on all 219 pairs $(qy,y)$ in that range with $y\ne0$, and reading and overwriting each record of a four-record table of width three. Flows run through their compiled code. The offset sweep runs for every coordinate count $r$ and degree bound $M$ below four and must make $\binom{M+r}{r}$ passes. The order sweep runs on tuples of length below five, once with an oracle that never reports a relation and once with the unary comparison of entries, and must make $h!$ and one passes. With the table oracle it runs on the cores of chains of sizes 0, 3 and 4 and of two disjoint two-element chains. Its pass counts must equal the evaluator's numbers of candidate orders, 1, 1, 1 and 6. Every sweep must restore its input stacks and leave its scratch stacks empty. The census flow runs on the cores of chains of sizes 0, 3 and 5 and of two disjoint chains of sizes two and three and of sizes three and three. Each core is read in four arrangements: increasing, decreasing, rotated by one, and odd positions before even ones. On the two-chain inputs these arrangements give different censuses. The census stack must equal the census of the order that the word names, and every other stack must be restored. The full evaluator can be expensive even for a small nonempty core. The chain tests exercise the cover, ordering and access routines separately.

**Independent finite check.** In the preceding verification, for each label set of size zero through four, an independent Python enumeration looped over all subsets of the off-diagonal comparison pairs and retained the transitive ones. It found 1, 1, 3, 19 and 219 posets respectively. It checked the greedy cover against all vertex subsets and counted words by a direct recurrence that either ends a slot or removes one occurrence of an allowed type. After multiplying by the type factorials and summing over core orders, every answer agreed with direct permutation enumeration. In 22 cases the greedy cover left comparable outsiders. This tests the combinatorial reduction only.

## Manuscript

[LaTeX](preprints/hasse-vertex-cover-fpt/paper.tex) and [PDF](preprints/hasse-vertex-cover-fpt/paper.pdf), four pages. The manuscript is unchanged in this pass. Its page count and hashes were rechecked. Two independent Tectonic 0.17.0 builds in the preceding verification with the cached bundle, `--only-cached --untrusted` and `SOURCE_DATE_EPOCH=1797292800` gave byte-identical PDFs. All four pages were rendered and inspected.

| File | SHA-256 |
| --- | --- |
| paper.tex | `e24ad5c3212eba6dcb7bee1033bf621ebab9c47d9cc5d96ab1ddda16055308aa` |
| paper.pdf | `95bf7563cde18a973d8a673c43023fab44ab47508a83f11de613dcd88f2ed1f9` |
