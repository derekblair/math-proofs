# Verification of PR #176

**Both move bounds proved.** [Builder.count_and_minimum](lean/MathProofs/PolyspacePoset/UniformDevice.lean) proves the uniform two-answer bound. A single fixed machine takes the dimension and the strict comparison matrix and returns the exact number of labelled linear extensions and an attained minimum jump number. Lean bounds all moves, including generation, by $O^*(2.4889^n)$ and all intermediate storage by a polynomial.

[Weighted.fast_counter](lean/MathProofs/PolyspacePoset/FastCounter.lean) proves the faster plain count in $O^*(2.47144^n)$ bit moves and polynomial space on the same input representation. The [volume identity](lean/MathProofs/PolyspacePoset/VolumeIdentity.lean), price comparisons, [dispatch](lean/MathProofs/PolyspacePoset/BranchBound.lean), [weighted traversal](#weighted-execution) and [exact recovery](lean/MathProofs/PolyspacePoset/CounterRecovery.lean) are all covered. The conclusion has no generator, interval or recovery hypothesis.

[Paper](preprints/polyspace-poset-algorithms/paper.pdf) · [Source](preprints/polyspace-poset-algorithms/paper.tex) · [Count and jumps](lean/MathProofs/PolyspacePoset/Histogram.lean) · [Base theorem](lean/MathProofs/PolyspacePoset/Main.lean) · [Audit](lean/PolyspacePosetAudit.lean) · [Reports](research/reports/2026-11-29-polyspace-poset-algorithms/)

## What the theorem counts

`PolyspacePoset.base_counter` takes an arbitrary list of labels in a partial order with decidable equality and strict comparison. The distinct labels form the induced finite poset $P$, with $n=|P|$. Input order is immaterial. Repeated occurrences of one label describe a single vertex. The result is the cardinality of the permutations of $P$ in which no later label is strictly below an earlier label. This gives one extension for the empty input. The universal permutation enumeration appears only in the specification.

For optional maximal labels $A$ disjoint from a core $Q$, `counter_correct` and `row_subsets` identify entry $k$ with $\sum_{S\subseteq A,\ |S|=k}e(Q\cup S)$. A label is early if no member of the right core $R$ precedes it. Fix a left ideal $L$, write $E$ for the early labels and $B=A\setminus E$. A prefix using $i$ early labels, a stripped suffix using $r$ late labels and $j=k-i-r$ extras contribute

$$F(L,E;i)F(R,B;r)\binom{|E|-i}{j}\prod_{t=0}^{j-1}(|R|+r+t).$$

Each extra has one recoverable position after the first suffix token. The first $|L|$ core labels and the first subsequent core token determine the cut even if there are intervening optionals. The proof works for any cut with nonempty right core. In particular the singleton base can cut at zero and count ordered subsets on each side of the sole core token. This polynomial base and a scan of all subsets implement the mathematical recurrence independently of the Python helper's closed formula and pruned enumerator.

## Base proof map

All modules below are in [MathProofs/PolyspacePoset](lean/MathProofs/PolyspacePoset/).

| Modules | Checked conclusion |
| --- | --- |
| [Words](lean/MathProofs/PolyspacePoset/Words.lean), [Insertion](lean/MathProofs/PolyspacePoset/Insertion.lean) | Distinct labelled words and the empty-core base. Removing a specified fresh label inverts insertion. `tails_card` gives the rising product. |
| [Cut](lean/MathProofs/PolyspacePoset/Cut.lean), [Bijection](lean/MathProofs/PolyspacePoset/Bijection.lean), [Recurrence](lean/MathProofs/PolyspacePoset/Recurrence.lean) | `midpoint_bijection` proves unique decoding and coverage. `countRow_split` sums all fibres, `insertion_ratio` gives the factorial quotient and `countRow_one` closes the singleton base. |
| [Scan](lean/MathProofs/PolyspacePoset/Scan.lean), [Traversal](lean/MathProofs/PolyspacePoset/Traversal.lean), [Counter](lean/MathProofs/PolyspacePoset/Counter.lean) | Depth-first include/exclude scan, exact sum over fixed-size ideals, two child vectors per successful split and zero-padded lookup at every degree. |
| [Exact](lean/MathProofs/PolyspacePoset/Exact.lean) | At full degree, taking the maximal labels as optional counts the whole ideal. Reversing a word preserves the count in the dual. `exactCount_correct` combines the two halves. |
| [Matching](lean/MathProofs/PolyspacePoset/Matching.lean), [Work](lean/MathProofs/PolyspacePoset/Work.lean) | On the same `walk`, charge $2^q$ per call, including leaves. For any $r$ disjoint comparable pairs on $q$ core labels, `work_bound` is $(q+1)^6 4^q(2/3)^r$. The proof sums both child discounts and absorbs the ceiling loss at every depth. |
| [Outer](lean/MathProofs/PolyspacePoset/Outer.lean), [Residual](lean/MathProofs/PolyspacePoset/Residual.lean), [Price](lean/MathProofs/PolyspacePoset/Price.lean) | `outer_A` sums weights over maximal antichains. `outer_B` uses an independent unmatched set. The forced and free cases both give factor $4/3$. A lost complete pair is charged to a distinct maximal endpoint. |
| [Rate](lean/MathProofs/PolyspacePoset/Rate.lean), [Main](lean/MathProofs/PolyspacePoset/Main.lean), [Stack](lean/MathProofs/PolyspacePoset/Stack.lean) | The rational cutoff $7/64$, both outer halves and the outer scan give `totalWork_bound`. A completed row entry on $s=\lvert Q\cup A\rvert$ labels needs at most $s^2+s+1$ bits. Along $h>0$ descents, $2^{h-1}<q$ and the sum of one vector length per active frame is at most $(h+1)(\lvert A\rvert+1)$. |

## Earlier verification on 15 December 2026

The earlier histogram proof and paper were at `47c6ae135261c09b9e3b44bff09c5919c15093f7`. Work resumed at `6d9ae5bdabf862c189b58b41c87ea66998259ddd`. Merge `64855d90b` incorporated master through #178. Merge `cbd2fd722` incorporated master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. The catalogue and root imports retain both incoming entries.

### Jump histogram and minimum

[Histogram](lean/MathProofs/PolyspacePoset/Histogram.lean) proves `count_and_jumps` for any list of labels of a type with a partial order, decidable equality and decidable strict comparisons. Its specification uses the same finite set of permutations as the base theorem. The function `jumps` directly tests both strict comparisons at each adjacent pair. For an extension, `adjacent_partition` and `jump_index` identify the answer with $n-1-b$ in natural subtraction. Index zero counts the unique empty word. Every finite poset has at least one extension by deletion of a maximal label. The maximum occupied bump index gives an attained minimum jump number. Equivalently, this is the least index of a positive entry of the computed histogram. Summing all entries gives the exact count.

The new proof uses one insertion at a time and deletes a specified maximal label to resolve its tag. This changes the implementation of the earlier gap and tag formulas. Page 2 describes the verified recurrence.

| Modules | Verified statement |
| --- | --- |
| [Bumps](lean/MathProofs/PolyspacePoset/Bumps.lean), [Slots](lean/MathProofs/PolyspacePoset/Slots.lean) | A suffix of length $m$ has $b$ bump gaps, $m-1-b$ other internal gaps and one terminal slot. Inserting an incomparable extra destroys exactly the bump in its own gap, if present. A terminal insertion alone changes the last token. `tails_score` transports any natural-valued score through the fixed labelled insertion order. Each backward layer is materialized. |
| [Weighted](lean/MathProofs/PolyspacePoset/Weighted.lean), [Bins](lean/MathProofs/PolyspacePoset/Bins.lean) | `summary_glue` proves the endpoint and boundary rule. `scores_split` sums over the midpoint bijection. A singleton cut at zero has a stripped suffix with one bump exactly when it has a dependent label. `bins_correct` proves that the computed finite grids represent the distribution for every degree. |
| [Tag](lean/MathProofs/PolyspacePoset/Tag.lean) | `tagged_correct` accepts an arbitrary score of the selection bit, terminal-tag bit, core endpoint tokens and bump count. A pass with the tag deleted counts omissions. Appending it to degree $k-1$ counts terminal words at degree $k$. Subtraction of these disjoint classes leaves selections with an interior tag. The ordinary degree determines whether an anonymous endpoint denotes the empty word. |
| [Endpoints](lean/MathProofs/PolyspacePoset/Endpoints.lean), [Jumps](lean/MathProofs/PolyspacePoset/Jumps.lean) | A nonempty word ends at a maximal label. Summing terminal classes once per maximal label recovers that endpoint. Reversal in the dual preserves bumps and supplies the opposite endpoint. `aggregate_correct` proves the outer join. `histogram_correct`, `minimum_correct` and `empty_jump` prove the distribution, attainment, optimality and empty case. |
| [Banks](lean/MathProofs/PolyspacePoset/Banks.lean), [Histogram](lean/MathProofs/PolyspacePoset/Histogram.lean) | The instrumented evaluator builds each bank of terminal tables once per ideal and score. `run_value` agrees with the direct extension sum. `read_histogram` holds at all indices, including out-of-range zeros. `minimum_occupied` permits reading the first positive bin directly from the vector. |

### Resource theorems and their scope

The statement about all histogram bins is
$$\text{candidate visits}\ \leq\ 5(n+1)^8(24889/10000)^n.$$
The separate plain counter has exponent 6 on the polynomial factor. Deleting a tag preserves the recursive core sizes and all candidate counts, even when it changes the optional labels passed down the recursion. The two banks multiply the charge by at most $n+1$ and computing the vector uses $n+1$ scores. `histogramVisits` counts these passes. The separate function `minimumJumps` can also be computed from the completed vector by `minimum_occupied`.

* [Capacity](lean/MathProofs/PolyspacePoset/Capacity.lean) bounds a grid by $(n+1)^4$ records, each layer of the suffix pass by a cubic number of keys and the growth of its scores by `pull_bound`. With $M=2^{n+n^2+1}$, a completed or partial indicator bin is at most $M$. The independently evaluated product of the binomial with the right score is at most $M^3$, including when the corresponding left count vanishes.
* [Profile](lean/MathProofs/PolyspacePoset/Profile.lean) instruments the same recursion. Projection recovers the original value and the original subset charge. The peak uses a sum along the active path and a maximum over successive calls. The explicit layout reserves four grids, two insertion layers, iterator masks and arithmetic scratch per frame, plus the outer banks, input matrix and output. `run_peak` bounds the peak **reservation** per pass by `outerBits n + (n+1)*frameBits n`.
* [Resident](lean/MathProofs/PolyspacePoset/Resident.lean) proves that the actual grids of completed calls, partial scan accumulators at every leaf boundary and the stored grids in both banks have bounded length and entries. This checks the data that inhabit the reserved table slots.
* [Traffic](lean/MathProofs/PolyspacePoset/Traffic.lean) implements an ideal test by probing a strict order matrix. `matrix_sweep` returns the same value as `sweep` with at most $2^q q^2$ order probes, for an enumeration without duplicates. `pull_traffic` bounds the weighted lookup and arithmetic charges within the insertion layers. It excludes the final query and the cost of supplying an arbitrary initial score.

These are formal bounds on the quantities defined in those modules. A reservation alone does not show that every operation fits its scratch allocation. The extra observable counters serve the analysis. Neither the Lean runtime nor the Python evaluator has a certified machine cost here.

## Bounded evaluator and indexed costs

The third successor began at `990679bea87c9e3ee89081e302f462a3f7057165`. Merge `37e097f59` incorporated master through #177 at `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. Both catalogue entries and both sets of root imports are present.

[Machine.headline](lean/MathProofs/PolyspacePoset/Headline.lean) quantifies over every dimension $n$ and every $n$ by $n$ strict comparison matrix satisfying irreflexivity and transitivity. The order on the numbered vertices is the supplied order, independent of the order of their indices. No matching, time hypothesis, positivity of a histogram entry or nonempty-input assumption is required. For $E$ the allowed labelled permutations, the result is $|E|$ and a number $j$ attained by an extension, with every extension having at least $j$ jumps. The empty order returns $(1,0)$.

The theorem gives explicit polynomials `Machine.factor` and `Machine.space`. It bounds the two observations of `Machine.evaluate` by
$$T \le \mathrm{factor}(n)(24889/10000)^n,\qquad S \le \mathrm{space}(n).$$
The [polynomial certificate](lean/MathProofs/PolyspacePoset/Polynomial.lean) uses constants, the variable, addition, multiplication and fixed natural powers. The bounds refer to the indexed charges defined below. The [later uniform proof](lean/MathProofs/PolyspacePoset/UniformDevice.lean) refines the two-answer bound to primitive moves.

### How the observations are obtained

| Modules | Checked conclusion |
| --- | --- |
| [Machine](lean/MathProofs/PolyspacePoset/Machine.lean), [Pascal](lean/MathProofs/PolyspacePoset/Pascal.lean) | Counts are residues modulo $M=2^{n+n^2+1}$. A table search charges every record. Reductions and table writes charge setup, one iteration per key and every body invocation. Pascal rows and descending products compute the coefficients in the ring. There is no recursive binomial oracle or factorial division. |
| [Circuits](lean/MathProofs/PolyspacePoset/Circuits.lean), [Tiles](lean/MathProofs/PolyspacePoset/Tiles.lean) | The layer pass materializes all cells before descending. Nested degree, endpoint and bump loops include all repeated calls, even on zero entries. The local workspace can retain all these allocations until the end of the update. A table or key domain has at most $(2n+2)^4$ records. |
| [Execution](lean/MathProofs/PolyspacePoset/Execution.lean) | The same depth-first walk computes residues of the unbounded table. Each core scan prepays $2^q$ candidates including rejections. Sequential workspaces combine by the maximum of their peaks, while retained workspaces add. A suspended fork gets a separate slot for the masks and result buffers. `inner_run` bounds time by `ratePerCall n * work xs Q.card Q A` and live slots by `stack n n`. |
| [Terminals](lean/MathProofs/PolyspacePoset/Terminals.lean), [Pass](lean/MathProofs/PolyspacePoset/Pass.lean), [Output](lean/MathProofs/PolyspacePoset/Output.lean) | This version may rebuild the right terminal table on each left key. That extra factor is charged at the outer join. The evaluator computes each jump bin and charges two final scans with a search per index. All counts decode exactly since $|E|<M$. The minimum agrees with the attained optimum from `minimum_correct`. `run_limits` bounds the full run by `runRate n * totalWork labels` time slots and `runSpace n` live slots. |
| [Bits](lean/MathProofs/PolyspacePoset/Bits.lean), [Indexed](lean/MathProofs/PolyspacePoset/Indexed.lean), [Records](lean/MathProofs/PolyspacePoset/Records.lean) | A ripple adder and a shift-and-add multiplier implement the ring operations with explicit column counts. The matrix supplies strict comparisons. The proofs include membership masks, differences, early sets, ideal-filter probes, the round trip for bounded records and representability of completed boards, insertion layers and scalar rows. |
| [Schedule](lean/MathProofs/PolyspacePoset/Schedule.lean), [Headline](lean/MathProofs/PolyspacePoset/Headline.lean) | A slot reserves buffers and charges record transfers, mask scans, a cursor stack and arithmetic. `scan_fits`, `fork_buffers` and `arithmetic_fits` check the corresponding inequalities. `price` multiplies both slot observations by `slotBits n` and commutes with addition and workspace reuse. `evaluate` adds a separate input and output allowance. |

The numbered matrix is the resource theorem's input. For arbitrary label lists, `Machine.run_correct` still proves the answer. In particular the indexed bound does not promise to read unbounded repetitions in time depending only on the number of distinct labels.

## Serial traversal and storage

The fourth successor starts at `7a4db215794d71d453aab97217ac3a3085d646ea`, already containing master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. [Chosen](lean/MathProofs/PolyspacePoset/Chosen.lean) imports the fourth successor development. `Volume.numbered_results` states both counts on the **same** matrix input and the same set of labelled extensions. It includes minimum attainment, optimality and the following bounds for the defined observations.

| Evaluator | Time charge | Peak charge |
| --- | --- | --- |
| `Serial.execute` | $\mathrm{duration}(n)(24889/10000)^n$ | $\mathrm{capacity}(n)$ |
| `Volume.chosen` | $\mathrm{chosenRate}(n)(30893/12500)^n$ | $\mathrm{chosenSpace}(n)$ |

All four functions are certified with `Machine.Poly`. The argument assumes the matrix is the given input, so it does not charge for taking the transitive closure of a different input format. A plan records resource use and does not have to be saved by an evaluator. The theorem measures its interpretation in Lean. The following modules define which operations the charges cover.

* [Arena](lean/MathProofs/PolyspacePoset/Arena.lean) defines consecutive allocations and reuse of a returned workspace. `placed` proves that the checked address allocator succeeds and reports the exact high endpoint and elapsed charge for every plan and starting offset with enough room. A strip of $k$ operations allows $k$ fresh bits. It does not contain the gates that compute the data.
* [Registers](lean/MathProofs/PolyspacePoset/Registers.lean), [Cursors](lean/MathProofs/PolyspacePoset/Cursors.lean) and [Tables](lean/MathProofs/PolyspacePoset/Tables.lean) replace the reference sets and multisets with lists, head comparisons, ranges and Cartesian products. The list evaluator calls the ripple and shift-add routines for count arithmetic. Its simulation includes Pascal rows, searches, insertion layers and the table join.
* [Sweep](lean/MathProofs/PolyspacePoset/Sweep.lean) and [Descent](lean/MathProofs/PolyspacePoset/Descent.lean) implement include/exclude traversal. Each scan charges $2^q$ tests independently of acceptance. The parent's reservation stays live across both children. The child and update workspaces reuse the same range. [OuterScan](lean/MathProofs/PolyspacePoset/OuterScan.lean) and [Readout](lean/MathProofs/PolyspacePoset/Readout.lean) verify the dual traversal, bin sums and first positive bin. [BitBound](lean/MathProofs/PolyspacePoset/BitBound.lean) gives `serial_count`, including successful placement at every offset.
* [Probes](lean/MathProofs/PolyspacePoset/Probes.lean) costs a dense matrix implementation of the ideal test including full membership searches. [BitRecords](lean/MathProofs/PolyspacePoset/BitRecords.lean) uses four unary fields, a validity bit and a low-bit-first binary residue. [Retained](lean/MathProofs/PolyspacePoset/Retained.lean) bounds returned files at arbitrary fuel. `simultaneous` covers two accumulators, two child files, two full layer buffers, 32 spare records and the probe budget. [Lookup](lean/MathProofs/PolyspacePoset/Lookup.lean) proves that comparing all four fields and adding a masked word per record agrees with the serial lookup and fits its charge.

## Faster plain counting

[Gate](lean/MathProofs/PolyspacePoset/Gate.lean) proves the strict comparison at the first successor for arbitrary strictly ordered coordinates, including a shared endpoint witness. The previous prefix must contain every lower witness. A missing upper or lower endpoint makes the strict comparison true for interior coordinates. `signed_transition` substitutes the predicate into the rational area identity.

[Expansion](lean/MathProofs/PolyspacePoset/Expansion.lean) gives a streaming signed expansion over a list of singleton and pair factors with two or six choices per unit. `expand_value` and `expansion_count` prove the scaled product and the number of terms, counting repeated occurrences separately. For a list of signed paths whose $h$ denominators all lie in $[1,n]$, `numerator_value` clears the denominators with scale $D=n!$. The paper uses the smaller least common multiple. `recover` proves exact signed integer division **assuming** the rational path sum times $n!$ equals the count times $2^{t+p}$.

[VolumeRate](lean/MathProofs/PolyspacePoset/VolumeRate.lean) proves the five strict rational comparisons, the weighted product factorization, and `least_price` for all natural parameters $n,m,x,y,s$. The least of the four displayed prices is at most $(30893/12500)^n$. The estimator proofs below apply this arithmetic to the actual branches.

### From components to a streamed numerator

* [Paths](lean/MathProofs/PolyspacePoset/Paths.lean) proves the weighted midpoint identity for any natural-valued transition depending on the previous prefix and the added label. The second interval starts with the entire left ideal included. `paths_correct` derives the weighted sum over the core permutations from the depth-first scan.
* [Factors](lean/MathProofs/PolyspacePoset/Factors.lean) counts each endpoint occurrence separately. An upper set contributes when first met and a lower set when contained. Empty upper sets give one, and a term containing an empty lower set is disabled. `gate_equivalence` checks all requested comparisons against strictly increasing coordinates on the core word, including shared witnesses and default endpoints.
* [Signed](lean/MathProofs/PolyspacePoset/Signed.lean) constructs the denominators and the signed list for each form. `family_legal` puts every denominator in $[1,n]$ when the number of core labels and factors is at most $n$. The transition charges $n!$ divided by the destination degree and gives zero on rejection. [Components](lean/MathProofs/PolyspacePoset/Components.lean) builds the actual comparisons with the core and branches twice or six times per unit. `generate_value` gives the scaled product of the component polynomials, and `stream_eq` computes the expansion without storing the whole list.
* [PathCost](lean/MathProofs/PolyspacePoset/PathCost.lean), [StreamCost](lean/MathProofs/PolyspacePoset/StreamCost.lean) and [Magnitudes](lean/MathProofs/PolyspacePoset/Magnitudes.lean) cover weighted intervals and the streamed expansion. With $h$ core labels, $r$ disjoint comparable core pairs and $k=t+p$ residual units, `stream_estimate` bounds charged work by $2^t6^p(2(h+1)^6 4^h(2/3)^r+3)$ and peak frames by $h+2+7k$. `numerator_bits` bounds the magnitude including the final multiplication by $n!$ by $2^{4n+(n+n^2+1)(n+2)+1}$ for $h,k\le n$.
* [Grouping](lean/MathProofs/PolyspacePoset/Grouping.lean), [Nested](lean/MathProofs/PolyspacePoset/Nested.lean), [Choices](lean/MathProofs/PolyspacePoset/Choices.lean) and [Alternatives](lean/MathProofs/PolyspacePoset/Alternatives.lean) implement greedy maximal matchings on labels, units and groups. `independent_rest` proves the absence of cross comparisons among residual units. `moved` proves the two extra moves per second link. `prices_BC` and `routes` establish B and C for the actual interval and expansion charges up to a polynomial factor. The proof allows the mixed-link upper bound whenever a first link is outside the pair--pair class. `route_recovery` verifies sizes, orientation and exact division given the rational identity proved below.

### Proof of the previously assumed identity

[VolumeIdentity](lean/MathProofs/PolyspacePoset/VolumeIdentity.lean) proves, for a core $H$ and an oriented, disjoint list of residual components $cs$ covering the rest of $P$ with no comparisons between different residual components,
$$|P|!\,\mathrm{pathSum}(\mathrm{families}(H,\mathrm{generate}(H,cs,\mathrm{initial})))=2^{|cs|}e(P).$$
The proof counts labelled permutations, including the empty permutation. It uses no measure-theoretic assumption.

1. [Peaks](lean/MathProofs/PolyspacePoset/Peaks.lean) and [Uniform](lean/MathProofs/PolyspacePoset/Uniform.lean) partition permutations by the last label. Requiring a particular label to be last in a set $S$ contributes $1/|S|$ when the earlier event depends only on the remaining positions in $S$. A last label outside $S$ can be removed recursively. [PrefixLaw](lean/MathProofs/PolyspacePoset/PrefixLaw.lean) iterates this lemma.
2. [Deadlines](lean/MathProofs/PolyspacePoset/Deadlines.lean) assigns one residual label to each occurrence of an endpoint, including both copies of a square. A prefix adds the labels whose endpoints it has reached, so the active set has size exactly $|S|+c(S)$. [OrderTests](lean/MathProofs/PolyspacePoset/OrderTests.lean) and [FullTests](lean/MathProofs/PolyspacePoset/FullTests.lean) identify the endpoint and strict gate tests on that permutation.
3. [Incidence](lean/MathProofs/PolyspacePoset/Incidence.lean), [Projection](lean/MathProofs/PolyspacePoset/Projection.lean) and [SumExchange](lean/MathProofs/PolyspacePoset/SumExchange.lean) exchange the path and permutation sums. There is exactly one induced core word. It survives exactly when the core comparisons hold.
4. [PairScore](lean/MathProofs/PolyspacePoset/PairScore.lean) verifies the two-position identity for the six signed alternatives. [Relabel](lean/MathProofs/PolyspacePoset/Relabel.lean), [Cancellation](lean/MathProofs/PolyspacePoset/Cancellation.lean) and [Elimination](lean/MathProofs/PolyspacePoset/Elimination.lean) swap the two positions while preserving every other contribution. Each component can now be replaced in the sum by twice its validity indicator. `valid_word` identifies the surviving permutations with the extensions.
5. [FastCount](lean/MathProofs/PolyspacePoset/FastCount.lean) discharges the structural hypotheses for the actual decompositions. `scaled_exact` proves the signed numerator after multiplication by $n!$ equals the count times $2^{|cs|}(n!)^{|H|}$. `exact_quotient`, `branch_correct` and `chosen_correct` no longer require a volume premise.

### Four prices on the same input

* **A.** [AntMass](lean/MathProofs/PolyspacePoset/AntMass.lean) bounds the mass of antichains across a link by subtracting the forbidden endpoint product. [Groups](lean/MathProofs/PolyspacePoset/Groups.lean) bounds the mass after deleting any incident vertex. [SecondLinks](lean/MathProofs/PolyspacePoset/SecondLinks.lean) accounts for the exceptional three-label groups. [PriceA](lean/MathProofs/PolyspacePoset/PriceA.lean) multiplies the charges using the actual greedy matchings. [BothSides](lean/MathProofs/PolyspacePoset/BothSides.lean) handles the outer scan and the two halves with the same bound because the dual preserves antichains.
* **U.** [Four](lean/MathProofs/PolyspacePoset/Four.lean) uses one feasible weight table scaled by 315. It checks every combination of eight path orientations and sixteen still-free subsets in the kernel. The four-label weight is $124/315$. [Block](lean/MathProofs/PolyspacePoset/Block.lean) multiplies independent restrictions, [Embedding](lean/MathProofs/PolyspacePoset/Embedding.lean) transports the table to actual labels, and [BlockWork](lean/MathProofs/PolyspacePoset/BlockWork.lean) bounds both children through the shared `work_by` induction. [PairCore](lean/MathProofs/PolyspacePoset/PairCore.lean) and [PriceU](lean/MathProofs/PolyspacePoset/PriceU.lean) derive U including the singleton expansion.
* **Selection.** [Selection](lean/MathProofs/PolyspacePoset/Selection.lean) proves `common_bound` and `chosen_time`. The selector uses the same $n,m,x,y,s$ for U, A, B and C. [Prices](lean/MathProofs/PolyspacePoset/Prices.lean) certifies positive denominators and bounds each unreduced operand by $2^{70n}$. [ComparePrices](lean/MathProofs/PolyspacePoset/ComparePrices.lean) uses two shift-add products and a borrow test per comparison. [Divider](lean/MathProofs/PolyspacePoset/Divider.lean) and [RecoveryBits](lean/MathProofs/PolyspacePoset/RecoveryBits.lean) prove restoring division at polynomial width, including the exact zero remainder. [Chosen](lean/MathProofs/PolyspacePoset/Chosen.lean) combines the selection, chosen branch and extraction costs. It charges A in matrix slots and U/B/C in stream steps, with additional serial comparison and division costs.

## Bit programs and bounded signed evaluation

The fifth successor began at `f14374d1a2f833cdd8cae081e6dc29593196fa5e`. Master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` was already included. [BitResults](lean/MathProofs/PolyspacePoset/BitResults.lean) imports the 130 modules of that stage. [Volume.bounded_numbered](lean/MathProofs/PolyspacePoset/BoundedChoice.lean) gives the exact pair of answers on every strict matrix, including dimension zero. Its jump evaluator is `Serial.execute` above. The plain evaluator is `Volume.boundedCount`, with time charge at most $\mathrm{wordRate}(n)(30893/12500)^n$ and live charge at most $\mathrm{wordSpace}(n)$. Both prefactors are certified by `word_polys`. These two bounds and the earlier jump bounds still use the observations of their respective evaluators.

### Addressed bits

[Memory](lean/MathProofs/PolyspacePoset/Memory.lean) gives a second semantics for concrete programs. A literal, load or NAND writes one bit. A branch reads one bit. Each of these instructions takes one tick. Sequence adds ticks and takes the maximum of the address bounds. The bound is one past the highest address accessed on the executed path, including reads. The suffix beyond that address stays untouched. Agreement on the bounded prefix preserves the observed time, extent and final values there. `bounded_ok` gives a finite input and output interface. The semantics measures data addresses and executed instructions. The syntax tree of a generated program and its generation cost are outside these observations.

* [Transfer](lean/MathProofs/PolyspacePoset/Transfer.lean) copies $k$ bits between disjoint intervals in exactly $k$ ticks. [Returns](lean/MathProofs/PolyspacePoset/Returns.lean) proves that copy-back preserves every other caller field. [BoardImage](lean/MathProofs/PolyspacePoset/BoardImage.lean) packs the four unary keys, validity and residue of each serial record, pads to `boardBits` and recovers a fitting file from the stored bits. `board_children` decodes both boards simultaneously after the two calls have used the same scratch addresses.
* [Gates](lean/MathProofs/PolyspacePoset/Gates.lean) and [Bus](lean/MathProofs/PolyspacePoset/Bus.lean) compile Boolean formulas and vectors, preserving the input prefix and reusing scratch between output bits. [MaskCode](lean/MathProofs/PolyspacePoset/MaskCode.lean) implements difference, early labels and maximal labels from the order matrix and masks. [Tally](lean/MathProofs/PolyspacePoset/Tally.lean) computes a unary cardinality with at most $n(n+2)$ ticks and $n^2$ extra bit addresses. [IdealCode](lean/MathProofs/PolyspacePoset/IdealCode.lean) checks inclusion, cardinality and downward closure.
* [Subsets](lean/MathProofs/PolyspacePoset/Subsets.lean) traverses the numbered labels, sets a candidate bit only at a core label and restores that bit on return. [FilterScan](lean/MathProofs/PolyspacePoset/FilterScan.lean) composes this cursor and the ideal test. Given a program for accepted updates with cost $c(L)$, `sweep_code` computes the reference sweep in at most $(\mathrm{filterFee}(n)+3n)2^{|Q|}+\sum_{L\in\mathrm{ideals}(Q,d)}c(L)$ ticks. The fixed cap covers the entire scan, including failures.
* [BoardScan](lean/MathProofs/PolyspacePoset/BoardScan.lean) makes this invariant concrete for a file accumulator. With the accumulator at $a$ and board width $w$, its child slots begin at $a+w$ and $a+2w$. Both children and the merge start at $a+3w$. Given programs returning the specified images using at most $s$ scratch bits each, `update_code` proves a top bound of $a+3w+s$, charging all three $w$-bit copies. The merge sees the old accumulator and both saved boards. The result overwrites only the accumulator in the retained prefix. `board_sweep` requires a correct accepted-update program.
* [BitAdder](lean/MathProofs/PolyspacePoset/BitAdder.lean) and [BitProduct](lean/MathProofs/PolyspacePoset/BitProduct.lean) prove addressed addition and multiplication modulo the word limit, including carry propagation, conditional addition, result compaction and transfer. [BinCode](lean/MathProofs/PolyspacePoset/BinCode.lean) sums the bins and returns the first positive index with default zero. `Store.load_input` copies a row-major matrix. `Store.read_numbered` reads the exact count and an attained optimum from the actual numbered histogram **given** the dense array of located bin values. Both results are decoded from bits of the same final memory.

### Arithmetic and matching for the faster evaluator

* [Greedy](lean/MathProofs/PolyspacePoset/Greedy.lean) implements a first-hit search returning the partner and residual list together. [MatchCost](lean/MathProofs/PolyspacePoset/MatchCost.lean) charges the two directed matrix probes, both levels of cross tests, orientation and record reservations. `matching` proves that the three returned partitions equal `units`, `groups` and `bundles` within the polynomial `matchFee`. This is a separate construction bound.
* [Products](lean/MathProofs/PolyspacePoset/Products.lean), [PriceTape](lean/MathProofs/PolyspacePoset/PriceTape.lean) and [Generated](lean/MathProofs/PolyspacePoset/Generated.lean) use one shift-add per factor, prove that each suffix fits, and charge six generations in the three comparisons. [PriceCode](lean/MathProofs/PolyspacePoset/PriceCode.lean) additionally generates the two words of each quote and the factorial with actual indexed bit programs. Their factor lists specialize to the supplied size parameters. [Scaling](lean/MathProofs/PolyspacePoset/Scaling.lean) forms the factorial, scaled numerator and denominator and applies the restoring divider. The remainder is zero.
* [TransitionBits](lean/MathProofs/PolyspacePoset/TransitionBits.lean) uses serial factorial construction and restoring division at a singleton. `generated_weight` bounds this arithmetic for each generated form when the enlarged prefix lies in the core. The degree is positive. The bound allows one divisor bit per unit of degree. This statement takes the predicates from the form. [GateFields](lean/MathProofs/PolyspacePoset/GateFields.lean) below compiles them from the matrix.
* [ResiduePaths](lean/MathProofs/PolyspacePoset/ResiduePaths.lean) and [ResidueStream](lean/MathProofs/PolyspacePoset/ResidueStream.lean) perform interval joins, coefficient products and signed sums modulo $2^{\mathrm{digits}(\mathrm{precision}(n))}$. The induction transports addition and multiplication through the ring map. A partial sum may wrap. The signed coefficient accumulator is a word and each alternative contributes a small signed constant. The final stream is nonnegative by `scaled_exact` and strictly below the modulus by `stream_width`. Thus `word_route_value` recovers its exact magnitude. [BoundedChoice](lean/MathProofs/PolyspacePoset/BoundedChoice.lean) composes this result with the price tournament and exact scaling. `Paid` bounds the arithmetic plan by a polynomial times the original frame charges. The A branch retains its original slot accounting.

## Matrix to answers on a finite bit store

The sixth successor began at `81335256e5b403dafb5a6a70fa304e29506c63c1` with master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` already included. [Store.bit_execution](lean/MathProofs/PolyspacePoset/BitExecution.lean) fixes a program `jumpProgram n` **before** quantifying over the order on the $n$ labels. The type `Point (shape n)` uses a dummy matrix to name the labels. The theorem accepts any partial order with decidable strict comparisons on that type. Its only data hypothesis states that bit $in+j$ records $i<_{P}j$. No initial values are required for scratch, bins or answer registers. `matrix_execution` specializes the general proof to the original indexed matrix type. `loaded_execution` also handles a copy from the next $n^2$ addresses at an extra $n^2$ ticks.

[Store.tape_execution](lean/MathProofs/PolyspacePoset/FlatExecution.lean) proves that the machine reaches the halt address after at most $\mathrm{bitFactor}(n)(24889/10000)^n$ transitions on a data store of $\mathrm{dataSpace}(n)$ bits. Both prefactors have polynomial certificates. At $b=n^2+(n+1)\mathrm{digits}(n)$ the low-bit-first count occupies $\mathrm{digits}(n)=n^2+n+1$ bits. The next $n+1$ bits give a jump number attained by some extension and no greater than that of any extension. The address bound includes both registers. **The read-only instructions and program counter are separate from the data store.**

| Modules | What runs on the store |
| --- | --- |
| [Segments](lean/MathProofs/PolyspacePoset/Segments.lean), [WordPrograms](lean/MathProofs/PolyspacePoset/WordPrograms.lean) | A program may start anywhere after its live inputs. Its correctness holds under arbitrary changes to higher scratch cells. Scope saves temporary results, passes their addresses to a continuation and copies down the answer. |
| [KeyBits](lean/MathProofs/PolyspacePoset/KeyBits.lean), [FileSearch](lean/MathProofs/PolyspacePoset/FileSearch.lean), [FileWrite](lean/MathProofs/PolyspacePoset/FileWrite.lean), [BoardIO](lean/MathProofs/PolyspacePoset/BoardIO.lean) | Bit comparisons identify the four unary fields. The reader sums matching word values up to the first invalid record. The writer evaluates every Cartesian key, stores the validity and key bits and pads the file with zeros. `board_lookup` accepts a query key already in memory. |
| [ScalarFile](lean/MathProofs/PolyspacePoset/ScalarFile.lean), [PackedReadout](lean/MathProofs/PolyspacePoset/PackedReadout.lean), [PascalCode](lean/MathProofs/PolyspacePoset/PascalCode.lean) | Scalar files use one unary index. Pascal rows are built and queried on the store. A packed output file can also be converted to the dense histogram expected by `read_numbered`. The full program writes dense bins directly. |
| [LayersCode](lean/MathProofs/PolyspacePoset/LayersCode.lean), [RowPrograms](lean/MathProofs/PolyspacePoset/RowPrograms.lean), [JoinCode](lean/MathProofs/PolyspacePoset/JoinCode.lean), [RefreshCode](lean/MathProofs/PolyspacePoset/RefreshCode.lean), [BaseCode](lean/MathProofs/PolyspacePoset/BaseCode.lean) | A materialized insertion layer supplies all three lookups for each new entry. The join multiplies by the computed coefficient and reads comparisons at the boundary. `merge_slots` instantiates the merge in the masked board layout. The two base cases have independent programs. |
| [Decisions](lean/MathProofs/PolyspacePoset/Decisions.lean), [ForkCode](lean/MathProofs/PolyspacePoset/ForkCode.lean), [ScanCode](lean/MathProofs/PolyspacePoset/ScanCode.lean), [RecursiveCode](lean/MathProofs/PolyspacePoset/RecursiveCode.lean), [DescentBound](lean/MathProofs/PolyspacePoset/DescentBound.lean) | The full evaluator expands the serial subset cursor in the instruction tree. Candidate membership is fixed on each path. Closure and early labels are decided from matrix bits. Each accepted fork evaluates both children at the same scratch base, retains them above the accumulator and runs the merge. `descent_code` has no child or merge hypotheses. With fuel $k$ it charges at most `descentFee n * work (numbered p) k Q A` ticks and `frameSize n + k * (3 * boardBits n)` scratch addresses, including failed probes. |
| [ScaledCode](lean/MathProofs/PolyspacePoset/ScaledCode.lean), [TerminalRow](lean/MathProofs/PolyspacePoset/TerminalRow.lean), [TerminalCode](lean/MathProofs/PolyspacePoset/TerminalCode.lean), [MeetCode](lean/MathProofs/PolyspacePoset/MeetCode.lean) | Terminal maxima are selected by matrix tests. The dual pass swaps the two indices on every order probe. The join uses the original direction. Recomputing the right terminal for each left key multiplies time while the same scratch cells can be reused. |
| [PassCode](lean/MathProofs/PolyspacePoset/PassCode.lean), [HistogramCode](lean/MathProofs/PolyspacePoset/HistogramCode.lean), [JumpProgram](lean/MathProofs/PolyspacePoset/JumpProgram.lean) | Each cut adds into one word. `pass_charge` accounts for all subsets and both recursive charges on every accepted cut. The $n+1$ passes produce `BinsAt` in consecutive slots, so the readout proof applies without an assumed histogram. `clock_bound` uses the existing rational bound on `totalWork`. |
| [InstructionTape](lean/MathProofs/PolyspacePoset/InstructionTape.lean), [FlatExecution](lean/MathProofs/PolyspacePoset/FlatExecution.lean) | The assembler links each block to its successor. A step reads one instruction, then either writes a bit or branches. The finite memory interface checks addresses. `assembled_run` proves the exact number of successful steps for any embedded block and successor. `finite_steps` reaches the end of the tape with the final memory restricted to the finite data region. |

## Online control for the jump evaluator

The seventh successor starts from `f09b323ae846e5326f92bd5eb3a2bda49aa4f2a5`. Master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` was already included. The expanded program above is a reference for the simulation. The new machine starts from $n^2$ input bits and generates instructions as needed. It has no external instruction tape.

[Store.serial_control](lean/MathProofs/PolyspacePoset/SerialControl.lean) takes any order on the $n$ numbered points and any bit vector encoding its strict comparisons. Neither `boot` nor `serialStep` takes the order instance as an argument. For some $t$ the control string is empty, the count register holds the cardinality of the extension set and the jump register holds an attained lower bound on every extension’s jumps. The theorem proves

$$
t \leq \mathrm{onlineRate}(n)(24889/10000)^n,\qquad
\mathrm{peak} \leq \mathrm{liveBits}(n),\qquad
\mathrm{traffic}+\mathrm{initialCharge} \leq \mathrm{trafficFactor}(n)(24889/10000)^n.
$$

All three functions have certificates in the polynomial grammar. Peak counts the control string and all data bits at every instruction boundary, starting with the initial state. The transfer charge includes initialization, one unit per step, the actual control bit probes, an allowance for reading the whole data store and writing both new stores, and one visit per serialized constructor plus one unit per emitted bit. It includes skipped code when emitted. The counters in `Journey` are observations. Execution consults only `now`. The transfer bound does not cover the internal work and temporary storage of all transition functions.

### Why the control string stays small

Write $R=\mathrm{rootSize}(n)$, $S=\mathrm{stepSize}(n)$ and $D=\mathrm{maxDepth}(n)$. The initial packet has at most $R$ nodes. Expanding one request produces at most $S$ nodes and increases the largest allowed address by at most $S$. The machine allocates $K=n^2+R+DS+\mathrm{dataSpace}(n)$ data bits. An instruction, including a request, occupies at most $W=\mathrm{wordRoom}(n,K)$ bits. Branch offsets count instructions, so the bound on an enclosing header does not depend on the bit lengths of nested headers. At most $(R+DS)W$ control bits are live. Specifically, the proof reserves $dSW$ bits for $d$ remaining call levels in addition to the current packet and the actual length of the unprocessed suffix. Sequential calls reuse the same reserve. Over the entire run, the corresponding step bound is $R+S\cdot\mathrm{calls}$. The simulation bounds the number of calls by $D$ times the reference program's ticks.

| Modules | Checked conclusion |
| --- | --- |
| [Packets](lean/MathProofs/PolyspacePoset/Packets.lean), [PacketOps](lean/MathProofs/PolyspacePoset/PacketOps.lean), [Resume](lean/MathProofs/PolyspacePoset/Resume.lean) | Suspended work has four tags for recursion, terminal evaluation, subset scanning and filtering. A packet can ask for another packet. Only the selected branch is evaluated. A depth overrun sets a failure bit. |
| [StreamScan](lean/MathProofs/PolyspacePoset/StreamScan.lean), [StreamCore](lean/MathProofs/PolyspacePoset/StreamCore.lean), [StreamEnds](lean/MathProofs/PolyspacePoset/StreamEnds.lean), [StreamProgram](lean/MathProofs/PolyspacePoset/StreamProgram.lean) | Reassociate subset scans into two resumable calls. The filter follows matrix tests and the terminal continuation stores an endpoint and a score. `stream_agrees` proves exact report equality, a bound on calls and absence of depth failure. |
| [SyntaxSize](lean/MathProofs/PolyspacePoset/SyntaxSize.lean), [SyntaxWords](lean/MathProofs/PolyspacePoset/SyntaxWords.lean), [SyntaxFiles](lean/MathProofs/PolyspacePoset/SyntaxFiles.lean), [SyntaxLayers](lean/MathProofs/PolyspacePoset/SyntaxLayers.lean), [SyntaxJoin](lean/MathProofs/PolyspacePoset/SyntaxJoin.lean) | Count all constructors in each nested local program, including unexecuted code, and bound every read and write address. |
| [FrameCheck](lean/MathProofs/PolyspacePoset/FrameCheck.lean), [FrameEnds](lean/MathProofs/PolyspacePoset/FrameEnds.lean), [FrameStep](lean/MathProofs/PolyspacePoset/FrameStep.lean), [FrameRoot](lean/MathProofs/PolyspacePoset/FrameRoot.lean), [FramePoly](lean/MathProofs/PolyspacePoset/FramePoly.lean) | `small_step` and `small_root` bound the two generators' output sizes and preserve the limits on all suspended lists, counters and addresses. `poly_stepSize` and `poly_rootSize` certify the bounds. |
| [FieldCodec](lean/MathProofs/PolyspacePoset/FieldCodec.lean), [TaskCodec](lean/MathProofs/PolyspacePoset/TaskCodec.lean), [ControlWord](lean/MathProofs/PolyspacePoset/ControlWord.lean), [ControlTape](lean/MathProofs/PolyspacePoset/ControlTape.lean) | The prefix code stores labels, lists, counters and gates explicitly. Decoding a word preserves an arbitrary following strip. Skipping a compiled block consumes exactly that block. |
| [Online](lean/MathProofs/PolyspacePoset/Online.lean), [LocalRun](lean/MathProofs/PolyspacePoset/LocalRun.lean), [GlobalRun](lean/MathProofs/PolyspacePoset/GlobalRun.lean), [OnlineLimits](lean/MathProofs/PolyspacePoset/OnlineLimits.lean), [OnlineExecution](lean/MathProofs/PolyspacePoset/OnlineExecution.lean) | The next instruction comes from the head of the string. The proof tracks every intermediate length, preserves the pending suffix and recovers both answers on the finite store. |
| [BitCursor](lean/MathProofs/PolyspacePoset/BitCursor.lean), [ReadFields](lean/MathProofs/PolyspacePoset/ReadFields.lean), [ReadTask](lean/MathProofs/PolyspacePoset/ReadTask.lean), [ReadControl](lean/MathProofs/PolyspacePoset/ReadControl.lean) | The cursor requests one tag bit or updates a unary counter per bit. Its probe transcript followed by the unread suffix reconstructs the original string. The decoders agree on arbitrary input strings. |
| [Renderer](lean/MathProofs/PolyspacePoset/Renderer.lean), [ProbeRun](lean/MathProofs/PolyspacePoset/ProbeRun.lean), [SerialControl](lean/MathProofs/PolyspacePoset/SerialControl.lean) | A bottom-up writer computes branch sizes and prepends the new instructions to the pending suffix. The branch reader reuses the bits it has seen. `serial_step` bounds probes by the current length and serializer charges by twice the next length. `journey_limits` sums them. |

## Physical stack execution

The eighth successor starts from `6597eff2abe448927b0987985c4029cc533de84e`. Master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` was already included. This proof uses the same depth-bounded packets and replaces the earlier instruction cursor with a moving data head and bracketed control. All new theorem names are in `PolyspacePoset.Store.Physical`.

[interpreter](lean/MathProofs/PolyspacePoset/PhysicalResult.lean) takes the dimension and exactly $n^2$ matrix bits. For every order represented by those bits it reaches an empty program and an empty return stack. The count is the cardinality of the extension set and the jump number is attained and minimal. Both are read directly from the final data stack. The proof checks

$$
t\leq\mathrm{rawRate}(n)(24889/10000)^n,\qquad
\forall i\leq t,\quad\mathrm{stateBits}(s_i)\leq\mathrm{allBits}(n).
$$

The rate and space functions have certificates in `Machine.Poly`. The space bound includes both sides of the data head, the control string, unread spool, pending return actions, address counter, prefix tree, output and control phase as applicable to the current state. **In this interpreter theorem the only external step is construction of the serialized prefix tree** by `sourceFor n q`. This includes the initial request. Every such argument is legal and has at most `taskBits n (dataLimit n)` bits. Its response has at most `sourceBound n` symbols from an alphabet of size at most 16.

### Simulation

| Modules | Checked conclusion |
| --- | --- |
| [Physical](lean/MathProofs/PolyspacePoset/Physical.lean), [PhysicalPath](lean/MathProofs/PolyspacePoset/PhysicalPath.lean) | The interpreter has a three-valued signal, two binary stacks and two instruction stacks. Each instruction symbol fits in four bits. `Path.iterate` bounds space at every step and records the legality of calls. |
| [HeadMotion](lean/MathProofs/PolyspacePoset/HeadMotion.lean), [DataWindow](lean/MathProofs/PolyspacePoset/DataWindow.lean), [GateMotion](lean/MathProofs/PolyspacePoset/GateMotion.lean) | A visit to address $i$ takes $2i+1$ symbols. The return walk restores the traversed prefix. A NAND retains its first input in a one-bit flag while visiting the second. The write clears the flag. |
| [SkipMotion](lean/MathProofs/PolyspacePoset/SkipMotion.lean), [PhysicalExec](lean/MathProofs/PolyspacePoset/PhysicalExec.lean), [LocalTape](lean/MathProofs/PolyspacePoset/LocalTape.lean) | The unchosen arm is consumed one symbol at a time. Each nested fork pushes one bit and each matching join pops it. Neither request arguments nor gates in that arm are executed. `exec_local` simulates an arbitrary address-bounded block with any continuation. |
| [PhysicalInvoke](lean/MathProofs/PolyspacePoset/PhysicalInvoke.lean), [PhysicalSupply](lean/MathProofs/PolyspacePoset/PhysicalSupply.lean), [PhysicalSimulation](lean/MathProofs/PolyspacePoset/PhysicalSimulation.lean) | Argument bits are pushed individually. Each newly generated instruction is pushed from the reversed spool, then consumed exactly once. `sim` reserves just one extra block per active level. The bound counts both installation and consumption for the whole program. |
| [PhysicalBounds](lean/MathProofs/PolyspacePoset/PhysicalBounds.lean), [PhysicalData](lean/MathProofs/PolyspacePoset/PhysicalData.lean), [PhysicalExecution](lean/MathProofs/PolyspacePoset/PhysicalExecution.lean) | The intermediate machine with a spool supplier halts with the reference data, including both output registers. The result bounds its moves and its two message lengths. |
| [WriterMachine](lean/MathProofs/PolyspacePoset/WriterMachine.lean), [WriterSteps](lean/MathProofs/PolyspacePoset/WriterSteps.lean), [WriteAddress](lean/MathProofs/PolyspacePoset/WriteAddress.lean), [WriteTree](lean/MathProofs/PolyspacePoset/WriteTree.lean), [WritePacket](lean/MathProofs/PolyspacePoset/WritePacket.lean) | Prefix input contains one copy of each unary address. The finite writer builds the reverse movement script. For $s$ source symbols it takes at most $3s+1$ steps, growing by at most two slots per step. No subtree lengths or jump offsets are provided. |
| [BoundedRun](lean/MathProofs/PolyspacePoset/BoundedRun.lean), [WriterState](lean/MathProofs/PolyspacePoset/WriterState.lean), [WriterFlight](lean/MathProofs/PolyspacePoset/WriterFlight.lean), [IntegratedRun](lean/MathProofs/PolyspacePoset/IntegratedRun.lean) | Replace the spool supplier by the writer plus a prefix-tree producer. `Flight.lift` composes the small-step simulations, preserving every intermediate space bound and valid request. |
| [ZeroTail](lean/MathProofs/PolyspacePoset/ZeroTail.lean), [BareInput](lean/MathProofs/PolyspacePoset/BareInput.lean), [AnswerBits](lean/MathProofs/PolyspacePoset/AnswerBits.lean) | Trailing zero data can be omitted during execution, including loads beyond the allocated part. The runtime never computes the padding bound. Reading short high ends gives the same integers. |
| [SourceDevice](lean/MathProofs/PolyspacePoset/SourceDevice.lean), [DeviceRun](lean/MathProofs/PolyspacePoset/DeviceRun.lean), [DeviceLink](lean/MathProofs/PolyspacePoset/DeviceLink.lean), [PhysicalResult](lean/MathProofs/PolyspacePoset/PhysicalResult.lean) | A fixed finite table may inspect the tops of the dimension, input and work stacks and issue bounded stack edits. Each move increases storage by at most the number of work stacks plus five bits. `uniform_of_generator` links any such verified device to the interpreter. |

### The precise generator hypothesis

For a single device $d$ and polynomial budget $B$, `Generates d B` requires a run of at most $B(n)$ transitions on unary $n$ and each of the following arguments.

* The empty bit list must produce `raw (mainPacket (shape n))`.
* For a `Request (shape n)` called $r$ with `r.good` and `r.base + stepSize n ≤ dataLimit n`, the bits `(putTask r).reverse` must produce `raw (expand r)`. This characterization follows from `child_packet`. The four tags cover core evaluation, a terminal half, a subset scan and a filter.

On return the dimension must be restored, the input and work stacks empty, and the output equal to the required prefix string. The device never receives the order, data tape or pending program. The linked transition function is independent of $n$. Its bound is $\mathrm{rawRate}(n)(B(n)+2)(24889/10000)^n$ moves and $\mathrm{allBits}(n)+n+d.\mathrm{states}+B(n)(d.\mathrm{width}+5)+1$ bits. The [uniform theorem](lean/MathProofs/PolyspacePoset/UniformDevice.lean) supplies the generator for this link.

## Fixed generation and restoring division

The ninth successor starts from `6454b8233239cd3d5b439a409c3f883a46b010d3`, which already included master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. The 46 additional modules use `PolyspacePoset.Store.Physical.Builder` and its `Division` namespace.

### Structural cases and initialization

[Builder.handled_device](lean/MathProofs/PolyspacePoset/SourceCases.lean) is an intermediate result giving **one fixed finite device** and one polynomial bound valid simultaneously for the following inputs. Its conclusion is `Produces`, which includes halting, exact output, restored dimension and empty input and work stacks.

| Input | Covered by the device |
| --- | --- |
| Empty input | All dimensions, including zero. The entire bin and readout tree is generated. |
| Core | Positive recursion depth and exactly one point in the first list. |
| Terminal | Both orientations and every domain, including empty domains. |
| Scan | Both kinds when at least one point is pending. |
| Filter | Handled in the full construction below. |

[StackProgram](lean/MathProofs/PolyspacePoset/StackProgram.lean) defines programs of edits, conditionals and loops. Each edit and each test reads at most one named stack top. [StackLink](lean/MathProofs/PolyspacePoset/StackLink.lean) assigns instruction labels and loop continuations. [StackMachine](lean/MathProofs/PolyspacePoset/StackMachine.lean) restricts observation and updates to the fixed width of the program. [Runs.compile](lean/MathProofs/PolyspacePoset/StackCompiler.lean) preserves transition bounds in every installed context. The finite table depends on the program alone.

* [StackFields](lean/MathProofs/PolyspacePoset/StackFields.lean) and [StackTags](lean/MathProofs/PolyspacePoset/StackTags.lean) copy self-delimiting fields without disturbing the unread suffix. [StackInspect](lean/MathProofs/PolyspacePoset/StackInspect.lean) restores that prefix after inspection. [StackScan](lean/MathProofs/PolyspacePoset/StackScan.lean) prints two children, moving a label across the length of the selected list for the second. [StackRepeat](lean/MathProofs/PolyspacePoset/StackRepeat.lean) and [StackTerminal](lean/MathProofs/PolyspacePoset/StackTerminal.lean) handle singletons, nonempty terminal domains and empty left halves. [covered_device](lean/MathProofs/PolyspacePoset/StackGenerator.lean) bounds these rewrites by $58L+75$ transitions on $L$ input bits, including loading, dispatch and cleanup.
* [UnaryScope](lean/MathProofs/PolyspacePoset/UnaryScope.lean) specifies arithmetic and printing with a fixed set of live registers. [UnaryProduct](lean/MathProofs/PolyspacePoset/UnaryProduct.lean), [UnaryLoop](lean/MathProofs/PolyspacePoset/UnaryLoop.lean) and [UnaryShift](lean/MathProofs/PolyspacePoset/UnaryShift.lean) give closures under multiplication, bounded concatenation and variable shifts. These use unary values bounded by polynomials. [PrintColumns](lean/MathProofs/PolyspacePoset/PrintColumns.lean) derives the carry addresses in the shrinking adder. [PrintAdder](lean/MathProofs/PolyspacePoset/PrintAdder.lean) and [PrintReadout](lean/MathProofs/PolyspacePoset/PrintReadout.lean) emit both the forward computations and the reverse transfers. [PrintRoot](lean/MathProofs/PolyspacePoset/PrintRoot.lean) combines the readout with the initial bins and all numbered labels.
* [ReadScores](lean/MathProofs/PolyspacePoset/ReadScores.lean) parses the bin, score and base of a right terminal with an empty domain. The endpoint field can be skipped since the other endpoint is absent. [PrintPay](lean/MathProofs/PolyspacePoset/PrintPay.lean) prints both possible indicator words and the branch. [TerminalProgram](lean/MathProofs/PolyspacePoset/TerminalProgram.lean) erases the parsed values on return.

### Exact division on loaded operands

[Division.device_divides](lean/MathProofs/PolyspacePoset/DivideDevice.lean) implements restoring division with one fixed transition table. The $k$-bit dividend starts most significant bit first. The positive divisor fits in $d$ bits and is loaded with a high zero. The other stacks hold the remainder, quotient, saved divisor and trial difference. The dimension stack temporarily holds the old candidate and is restored each column. [DivideBorrow](lean/MathProofs/PolyspacePoset/DivideBorrow.lean) computes each difference bit and borrow, [DivideRestore](lean/MathProofs/PolyspacePoset/DivideRestore.lean) restores the divisor and chosen remainder, and [DivideRun](lean/MathProofs/PolyspacePoset/DivideRun.lean) composes columns from high to low.

The bound is $T=k(10d+16)+1$ transitions and at most $s+6(k+d+1)+11T$ bits at every transition, with $s$ the fixed number of control states. [Division.recover_loaded](lean/MathProofs/PolyspacePoset/DivideRecovery.lean) takes both widths equal to `precision n` and the outputs of `scaleWords` applied to the residue traversal. The final quotient bits decode to the extension count and the remainder is zero. This is a theorem from loaded operands.

## Uniform bit complexity for both answers

The tenth successor starts from `12463a56092a3f58d267187fdab7880771ae2bc3`, with master `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25` already included. Merge `8632f2098` then incorporated master `066c1491d3c659b209224eda7c928ea11a091087` through PR #172. The union preserves both catalogue entries and all root imports. The generator proof adds 42 modules under `PolyspacePoset.Store.Physical.Builder`.

[UniformDevice](lean/MathProofs/PolyspacePoset/UniformDevice.lean) proves `all_requests`, then `generator_exists`, then **`count_and_minimum`**. The existential device and polynomial budgets precede the quantifiers over the dimension, represented order and matrix. The input condition `Reads false (inputBits n x) (shape n)` says the supplied $n^2$ bits represent the strict comparison relation. There is no generator hypothesis. In the final state the instruction and return stacks are empty. [answers](lean/MathProofs/PolyspacePoset/AnswerBits.lean) identifies the decoded count with the cardinality of the extension set and proves attainment and optimality of the decoded jump number. The two output registers suffice for this statement. Histogram bins are intermediate data.

### Construction of the finite generator

* [UnaryLayout](lean/MathProofs/PolyspacePoset/UnaryLayout.lean) keeps the request on work stack zero while register zero refers to the dimension. [FieldRead](lean/MathProofs/PolyspacePoset/FieldRead.lean) skips unary fields, counts one field and rewinds in at most $5L+3$ transitions on $L$ bits. [FieldSpan](lean/MathProofs/PolyspacePoset/FieldSpan.lean) composes these reads across variable-length domains. [UnarySum](lean/MathProofs/PolyspacePoset/UnarySum.lean) and [LabelSelect](lean/MathProofs/PolyspacePoset/LabelSelect.lean) turn a filtered lookup into a bounded sum. A position contributes only if it survives and its number of earlier survivors is the desired rank.
* [FieldProgram](lean/MathProofs/PolyspacePoset/FieldProgram.lean) compiles each family at a fixed scratch offset. It removes the constant header, runs the printer and clears the tape. [FieldRoute](lean/MathProofs/PolyspacePoset/FieldRoute.lean) charges for restoring the request before dispatch. [ScanProgram](lean/MathProofs/PolyspacePoset/ScanProgram.lean) handles both exhausted scans. [FilterRoute](lean/MathProofs/PolyspacePoset/FilterRoute.lean) separates exhausted filters from nonempty ones and implements each nonempty case with its exact edge predicate and two recursive requests.
* [BoardBatch](lean/MathProofs/PolyspacePoset/BoardBatch.lean) visits the same product of row numbers, nullable endpoints and scores as `points`. [PrintBoard](lean/MathProofs/PolyspacePoset/PrintBoard.lean) derives the strided destinations and padding. [PrintTimes](lean/MathProofs/PolyspacePoset/PrintTimes.lean), [PrintFalling](lean/MathProofs/PolyspacePoset/PrintFalling.lean) and [PrintCore](lean/MathProofs/PolyspacePoset/PrintCore.lean) emit the base rows for every depth-zero request or empty core, the singleton request or the initialized board and inner scan.
* [PrintSearch](lean/MathProofs/PolyspacePoset/PrintSearch.lean) prints a bounded search of fixed-stride records. [PrintReduction](lean/MathProofs/PolyspacePoset/PrintReduction.lean) and [PrintItem](lean/MathProofs/PolyspacePoset/PrintItem.lean) print the reduction over terminal keys, with a recursive core call and the prescribed continuation. [LastFinish](lean/MathProofs/PolyspacePoset/LastFinish.lean) handles both terminal orientations including an empty selection.
* [PrintPascal](lean/MathProofs/PolyspacePoset/PrintPascal.lean) constructs the binomial factor. [PrintLayer](lean/MathProofs/PolyspacePoset/PrintLayer.lean) passes the preceding board address to each score layer. [PrintRows](lean/MathProofs/PolyspacePoset/PrintRows.lean) and [PrintJoin](lean/MathProofs/PolyspacePoset/PrintJoin.lean) assemble the two bounded sums using stored, forced or empty rows. [JoinProgram](lean/MathProofs/PolyspacePoset/JoinProgram.lean) closes all exhausted filters. The fork stores both child results before refreshing the parent.

The proof establishes existence and a polynomial bound for the finite table. It does not enumerate the full table or estimate its practical size.

### Scaling and operand loading for the faster count

Let $d=\mathrm{precision}(n)$, $h$ be the number of core labels and $k$ the number of residual components. [ScaleInput](lean/MathProofs/PolyspacePoset/ScaleInput.lean) starts with unary $n$, the fields $k,h$ and $d+1$ bits of the final residue value, high bit first. All six work stacks start empty. [ScaleAdd](lean/MathProofs/PolyspacePoset/ScaleAdd.lean) adds low bits first and discards the last carry. [ScaleFactor](lean/MathProofs/PolyspacePoset/ScaleFactor.lean) and [ScaleLoop](lean/MathProofs/PolyspacePoset/ScaleLoop.lean) use repeated addition by unary factors to multiply the stream result by $n!$, then build $2^k(n!)^h$ by repeated factorial passes and doubling. The arithmetic identities hold on fixed-width words. The recovery lemmas ensure the required values fit.

[ScaleLoad](lean/MathProofs/PolyspacePoset/ScaleLoad.lean) transfers the two computed operands to the divider. [ScaleDevice](lean/MathProofs/PolyspacePoset/ScaleDevice.lean) compiles the entire postprocessing program into one finite transition table. `post_poly` bounds the moves and `post_space` bounds storage at every step. [ScaleRecovery](lean/MathProofs/PolyspacePoset/ScaleRecovery.lean) applies it to the actual `wordRoute` output for each admissible decomposition and decodes the count with zero remainder.

### Selection, dispatch and the A price

[MeasuredWork](lean/MathProofs/PolyspacePoset/MeasuredWork.lean) carries the actual value of `totalWork` through request generation and the interpreter. [PhysicalPrice](lean/MathProofs/PolyspacePoset/PhysicalPrice.lean) applies the A inequality to this run. One fixed device returns both answers in a polynomial times the A price, on every order. Whenever the selector chooses A, the price is at most $(30893/12500)^n$.

* [MatchLoad](lean/MathProofs/PolyspacePoset/MatchLoad.lean) loads the strict comparison matrix in row-major order and converts the entries to delimited flags. [RecordCode](lean/MathProofs/PolyspacePoset/RecordCode.lean) encodes two unary keys $a,b$ by $(a+b)^2+a+1$. The program recovers their sum by counting squares. Nesting has fixed depth. Zero represents an absent partner or an unused round.
* [HistoryStage](lean/MathProofs/PolyspacePoset/HistoryStage.lean) prepends decisions to the tape, retaining the input below them. [MatchNext](lean/MathProofs/PolyspacePoset/MatchNext.lean) proves that filtering the used keys and taking the first linked survivor gives the specified next component. [MatchPass](lean/MathProofs/PolyspacePoset/MatchPass.lean) compiles this update. [MatchProgram](lean/MathProofs/PolyspacePoset/MatchProgram.lean) runs it three times for $n$ rounds each. The original strict comparisons orient the first matching. A higher link probes at most four pairs at the preceding level.
* [MatchPrices](lean/MathProofs/PolyspacePoset/MatchPrices.lean) counts paired records, double links, mixed links and paired groups. [StackTranslate](lean/MathProofs/PolyspacePoset/StackTranslate.lean) and [StackProcess](lean/MathProofs/PolyspacePoset/StackProcess.lean) place a binary subroutine in fresh registers, preserve the caller's data and account for its return. [FactorCompare](lean/MathProofs/PolyspacePoset/FactorCompare.lean) multiplies both lists of integer factors and compares the results by a borrow scan. Each cross product fits in $140n+1$ bits. [PriceContest](lean/MathProofs/PolyspacePoset/PriceContest.lean) compares U with A and B with C, then compares the two winners. All ties go left.
* [MatrixSplit](lean/MathProofs/PolyspacePoset/MatrixSplit.lean) emits the selected method, the scale parameters and the ordered core and residual records. [BranchInput](lean/MathProofs/PolyspacePoset/BranchInput.lean) also prepares the actual branch input. For A it regenerates the matrix in reverse order so a single scan restores it on the interpreter tape. For U, B and C it supplies the split and comparison flags.
* [BranchBound](lean/MathProofs/PolyspacePoset/BranchBound.lean) proves one uniform time and space bound up to the two possible endpoints of the controller. On A it reaches the answer registers with the exact count and attained minimum. On the other methods it reaches the weighted entry state. This last state holds the chosen fields, with no count asserted. The transition there is stationary pending the traversal.

### Weighted singleton and recovery

[EndpointCodes](lean/MathProofs/PolyspacePoset/EndpointCodes.lean) describes all two or six choices using vertex keys, signs, endpoint polarities and gate requirements. [GateScan](lean/MathProofs/PolyspacePoset/GateScan.lean) proves their tests against the original definitions. A missing predecessor delays a lower endpoint. A seen successor reaches an upper endpoint. A gate consults the earlier prefix, whereas the degree includes the newly visited vertex. The [programs](lean/MathProofs/PolyspacePoset/GateFields.lean) count occurrences, including repetitions.

[LeafWeight](lean/MathProofs/PolyspacePoset/LeafWeight.lean) constructs $n!$, divides by the positive degree and returns the fixed-width quotient, or a zero word on gate failure. [LeafDevice](lean/MathProofs/PolyspacePoset/LeafDevice.lean) starts from a serialized singleton request and returns the enabled bit, gate decision, degree and transition word. It covers a fresh vertex, a duplicate-free extended prefix and at most $n$ sites and $n$ gates. The [singleton frame](lean/MathProofs/PolyspacePoset/FrameBases.lean) derives these conditions at each such call.

[RecoveryEnd](lean/MathProofs/PolyspacePoset/RecoveryEnd.lean) removes the need for an externally trimmed word or a preassembled input for scaling. It starts with unary $n$, the full low-bit-first residue in stack zero, $h$ in stack one and $k$ in stack two. [RecoveryLayout](lean/MathProofs/PolyspacePoset/RecoveryLayout.lean) computes $d+1$ from $n$. [RecoveryTransfer](lean/MathProofs/PolyspacePoset/RecoveryTransfer.lean) packs the parameters, copies the low $d+1$ bits, discards the high bits and calls the verified scaling and division programs directly. The decoded count is in stack three at halt.

### Residue joins and signed traversal

[ResidueColumn](lean/MathProofs/PolyspacePoset/ResidueColumn.lean) consumes one low multiplier bit, conditionally adds the current left word and doubles that word modulo the radix. [ResiduePipe](lean/MathProofs/PolyspacePoset/ResiduePipe.lean) loads $x,z,y$ and returns the low $d$ bits of $z+xy$ in at most $15d+9+d(13d+12)$ moves. The result also covers overflow of both operations and $d=0$. [ResidueJoin](lean/MathProofs/PolyspacePoset/ResidueJoin.lean) proves that this implements the residue operation in `wordJoin`. [BitReturn](lean/MathProofs/PolyspacePoset/BitReturn.lean) supports placing the result in a larger request by delimiting each bit.

* [SignedOpening](lean/MathProofs/PolyspacePoset/SignedOpening.lean) accepts the selected fields in loader order. It emits a pending request with the unit coefficient, an all-zero accumulator and the two scale parameters.
* [SignedDevice](lean/MathProofs/PolyspacePoset/SignedDevice.lean) takes a nonempty residual list in a valid request. It emits two or six delimited child requests in the order of `alternatives`, updating the coefficient modulo the word limit. Each child has one fewer residual component. The site and gate lengths plus the remaining mass stay at most $n$. [SignedDeposit](lean/MathProofs/PolyspacePoset/SignedDeposit.lean) reads two delimited words and a request, rechecks the enabled bit and returns either the old sum or the sum plus the signed product. These are separate finite devices with polynomial bounds on every run.
* [SignedStack](lean/MathProofs/PolyspacePoset/SignedStack.lean) proves that replacing the top request by its children preserves the stack invariant, including when there are no children. Each pending request has at most five siblings per ancestor behind it. The whole stack has at most $5n+1$ requests, each containing a copy of the matrix. `Stacked.space` bounds the encoded stack and running sum by the polynomial `queueSpace`.
* [SignedBudget](lean/MathProofs/PolyspacePoset/SignedBudget.lean) gives a complete visit sequence from the opening request to the exact `wordRoute` residue. The charge is at most $\mathrm{allowance}(n)(30893/12500)^n+2$ when A loses. Each visit pays one unit, plus the `timedPaths` charge at a finished choice. [SignedVisit](lean/MathProofs/PolyspacePoset/SignedVisit.lean) proves that this charge comes out of the pending forest and that the sum plus its value is preserved. This statement concerns request boundaries. It uses the mathematical interval result at a deposit.

## Weighted execution

[Weighted.fast_counter](lean/MathProofs/PolyspacePoset/FastCounter.lean) quantifies a single controller and two polynomial bounds before the dimension, order and comparison matrix. Its inputs are the unary dimension and the row-major bits of the strict comparison relation. The order and the proof that the bits describe it occur only in the specification. For every such input the actual iterates reach a fixed point with the exact labelled count in at most $u(n)(30893/12500)^n$ moves. At **each** iterate through halt, storage is at most $w(n)$. The output tag identifies the count field in A’s answer tape or work stack three of the recovery bank. The separate [two-answer theorem](lean/MathProofs/PolyspacePoset/UniformDevice.lean) gives the minimum as well at the larger base.

### How an interval runs

* [WeightedFrames](lean/MathProofs/PolyspacePoset/WeightedFrames.lean) encodes the current word and a stack of tagged fields. Each interval carries a signed request, the earlier prefix $B$ and the unprocessed set $Q$. [CoreFilters](lean/MathProofs/PolyspacePoset/CoreFilters.lean) implements the set operations in core order. [FrameBases](lean/MathProofs/PolyspacePoset/FrameBases.lean) handles the empty interval and constructs a valid singleton from disjointness and the signed request invariant.
* [MidpointScan](lean/MathProofs/PolyspacePoset/MidpointScan.lean) runs the exclusion branch first and uses its returned sum for inclusion. [MidpointTest](lean/MathProofs/PolyspacePoset/MidpointTest.lean) checks cardinality and missing predecessors against the original matrix. At an accepted $L$, [MidpointPair](lean/MathProofs/PolyspacePoset/MidpointPair.lean) proves the subcalls on $(B,L)$ and $(B\cup L,Q\setminus L)$ satisfy the same invariant. The first return replaces the suspended right call by a join holding the old sum and the left word. The second return executes the modular multiply-add.
* [MidpointRun](lean/MathProofs/PolyspacePoset/MidpointRun.lean) returns the cast of the exact `timedPaths` result above any suffix satisfying the space bound. A binary scan of $m$ remaining labels pays $2^{m+1}-1$ nodes in addition to the work at accepted choices. An interval uses at most four rewrites per unit of its time charge. [FrameSpace](lean/MathProofs/PolyspacePoset/FrameSpace.lean) bounds each frame and the active word. [WeightedTrace](lean/MathProofs/PolyspacePoset/WeightedTrace.lean) reserves $n+3$ such blocks per level, plus storage for the pending signed requests and final fields.

### From the selected split to halt

* [QueueTrace](lean/MathProofs/PolyspacePoset/QueueTrace.lean) retains the pending siblings and the deposit under a full interval. [SignedTrace](lean/MathProofs/PolyspacePoset/SignedTrace.lean) implements a visit sequence of charge $t$ with at most $4t+1$ rewrites, including completion. A deposit consumes the actual returned word.
* [WeightedTable](lean/MathProofs/PolyspacePoset/WeightedTable.lean) compiles initialization and all ten instruction tags. [TailCopy](lean/MathProofs/PolyspacePoset/TailCopy.lean) locates and emits the suspended suffix and rewinds its scratch within $5L+4$ moves for a tape of length $L$, after computing the field offset. [RewriteDevice](lean/MathProofs/PolyspacePoset/RewriteDevice.lean) gives a single polynomial time and space device on every bounded source in the trace.
* [CounterMachine](lean/MathProofs/PolyspacePoset/CounterMachine.lean) switches between the dispatcher, printer and recovery program by finite control. [CounterPrint](lean/MathProofs/PolyspacePoset/CounterPrint.lean) and [TraceFlight](lean/MathProofs/PolyspacePoset/TraceFlight.lean) charge input reversal, execution and dispatch. The completion header leads to [PacketFlight](lean/MathProofs/PolyspacePoset/PacketFlight.lean), which pushes both unary parameters and the reversed word, one bit per move. [CounterRecovery](lean/MathProofs/PolyspacePoset/CounterRecovery.lean) runs the bank through exact division.
* [CounterRate](lean/MathProofs/PolyspacePoset/CounterRate.lean) absorbs the one-time costs and the polynomial cost per rewrite into the coefficient of the same exponential. [WeightedExecution](lean/MathProofs/PolyspacePoset/WeightedExecution.lean) composes this run with selection. The A exit already carries its answer. All other exits run the weighted program. This discharges all three obligations from the previous verification.

## Fresh verification

The verified code, audit and paper are at `1f49780d2b12801fd812358e6200dc393b94332e`. Merge `c6b77de22e` incorporated master `b587f10d13a2a6b209d7b8a7d5fab533466c6459` through PR #184, retaining both catalogue entries and root imports. The exclusive lock was `/tmp/math-lean-build.lock`. Available space was 453,081,690,112 bytes when the fresh build started, above the 100 GB floor. The checks used elan Lean 4.35.0 at the repository pin. All nine package revisions matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The import path contained only the new output directory and the pinned package libraries. The build covered this PR’s modules and companions. Unrelated library targets were outside the check.

| Inputs | Modules | Unique declarations | Theorem entries | Named theorems |
| --- | ---: | ---: | ---: | ---: |
| Main development | 441 | 11,164 | 6,913 | 2,379 |
| Earlier standalone companions | 6 | 81 | 47 | 22 |
| Total | 447 | 11,245 | 6,960 | 2,401 |

All 447 modules passed fresh compilation with warnings as errors and single-threaded kernel replay. The main build started in an empty directory and compiled the entire sequence through `FastCounter`. All 447 compiled files matched their independently built development or companion files byte for byte.

The [main audit](lean/PolyspacePosetAudit.lean) counts each declaration once by its owning module. The 441 modules contain 11,186 stored entries including 22 repeated generated entries. The two audits collected dependencies for every declaration, including generated and private ones. Their axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`. There were zero other axioms and zero occurrences of `sorry`, `admit` or `native_decide` in the Lean inputs or audit. Of the 2,366 public main theorems checked with `#print axioms`, 1,496 used all three, 483 used only `propext` and `Quot.sound`, 301 used only `propext`, 20 used only `Quot.sound` and 66 had no axioms. The respective numbers for the 22 named companion theorems were 14, four, one, zero and three. The unconditional `PolyspacePoset.Store.Physical.Builder.Weighted.fast_counter` used the three standard axioms.

**Reproduction.** In `lean/`, create an empty output directory with subdirectory `MathProofs/PolyspacePoset/` and put its root first on `LEAN_PATH`, followed only by the pinned package libraries. Compile the following module stems in order using `lean -DwarningAsError=true -o`, preserving the module paths. Run `lean -DwarningAsError=true PolyspacePosetAudit.lean` and `LEAN_NUM_THREADS=1 leanchecker -v MathProofs.PolyspacePoset` in the same environment. Compile the standalone companions separately, then replay their six module names and run the audit below.

~~~text
Words Insertion Cut Bijection Recurrence Scan Traversal Counter Stack
Exact Matching Work Outer Residual Price Rate Main
Bumps Slots Weighted Bins Tag Endpoints Jumps Capacity Profile Banks
Histogram Resident Traffic VolumeRate Gate Expansion
Machine Pascal Circuits Tiles Execution Terminals Pass Output
Bits Indexed Records Schedule Polynomial Headline
Paths Factors Signed Components PathCost StreamCost Magnitudes
Grouping Nested Choices Alternatives
Arena Registers Cursors Tables Sweep Descent OuterScan Readout BitBound
AntMass Groups SecondLinks PriceA Four Block Embedding BlockWork PairCore
PriceU BothSides Selection Peaks Uniform PrefixLaw Deadlines OrderTests
FullTests Incidence Projection SumExchange PairScore Relabel Cancellation
Elimination VolumeIdentity FastCount Divider RecoveryBits Probes BitRecords
Retained Lookup Prices ComparePrices Chosen
Memory Transfer Returns BoardImage Gates Bus MaskCode Tally IdealCode
Subsets BitAdder BinCode Products PriceTape Scaling Generated Greedy MatchCost
FilterScan BoardScan BitProduct PriceCode TransitionBits ResiduePaths
ResidueStream BoundedChoice BitResults
Segments WordPrograms KeyBits FileSearch FileWrite BoardIO ScalarFile
PackedReadout PascalCode LayersCode RowPrograms JoinCode RefreshCode BaseCode
Decisions ForkCode ScanCode RecursiveCode DescentBound ScaledCode TerminalRow
TerminalCode MeetCode PassCode HistogramCode JumpProgram BitExecution
InstructionTape FlatExecution
Packets PacketOps Resume StreamScan StreamCore StreamEnds StreamProgram
SyntaxSize SyntaxWords SyntaxFiles SyntaxLayers SyntaxJoin FrameCheck
FrameEnds FrameStep FrameRoot FramePoly FieldCodec TaskCodec ControlWord
ControlTape Online LocalRun GlobalRun OnlineLimits OnlineExecution BitCursor
ReadFields ReadTask ReadControl Renderer ProbeRun SerialControl
Physical PhysicalPath HeadMotion DataWindow GateMotion SkipMotion
PhysicalExec LocalTape PhysicalInvoke PhysicalSupply PhysicalSimulation
PhysicalBounds PhysicalData PhysicalExecution WriterMachine WriterSteps
WriteAddress WriteTree WritePacket BoundedRun WriterState WriterFlight
IntegratedRun ZeroTail BareInput SourceDevice DeviceRun DeviceLink
AnswerBits PhysicalResult
StackProgram StackLink StackMachine StackCompiler StackTray StackRoute
StackFields StackTags StackDelay StackSend StackScan StackRepeat StackTerminal
StackInspect StackSelect StackDispatch StackGenerator UnaryLayout UnaryMove
UnaryCopy UnaryScope UnaryArithmetic UnaryProduct UnaryPrint UnaryLoop
UnaryHalf UnaryShift PrintGates PrintWords PrintNonzero PrintColumns
PrintAdder PrintReadout PrintPass PrintRoot PrintPay ReadScores
TerminalProgram SourceCases DivideStacks DivideBorrow DivideRestore
DivideColumn DivideRun DivideDevice DivideRecovery
FieldHead FieldWalk FieldRead UnarySum UnaryTest LabelSpan
FieldSpan LabelCount LabelSelect PrintAll PrintWires PrintDomain
PrintScan FieldProgram FieldRoute ScanProgram PickProgram LastProgram
FilterRoute RowBatch BoardBatch PrintFields PrintBoard PrintTimes
PrintFalling PrintCore CoreProgram PrintSearch PrintQuery PrintPost
PrintReduction PrintItem LastFinish PrintSegment PrintPascal PrintKeys
PrintAsk PrintLayer PrintRows PrintJoin JoinProgram UniformDevice
ScaleAdd ScaleFactor ScaleMove ScaleLoop ScaleSetup ScaleLoad
ScaleInput ScaleDevice ScaleRecovery
MeasuredWork PhysicalPrice StackTranslate StackStash StackIsolate StackProcess
FactorSpool FactorWords FactorBorrow FactorCompare StackOutput FactorBudget
CrossFactors PriceFields PriceContest FieldDevice PriceDevice RecoveryFields
RecoveryWord RecoveryLayout RecoveryTransfer RecoveryBank RecoveryEnd RecordCode
HistoryWrite HistoryLoop HistoryStage MatchKey MatchHistory MatchNext MatchScan
MatchEdges MatchTable MatchPass MatchMatrix MatchSource MatchLevels MatchRead
MatchProgram MatchLoad MatchCounts MatchPrices SelectorDevice ComponentSpan
ComponentLists ComponentAccess ComponentRoutes ComponentSelect MatrixSplit
BranchInput BranchMachine BranchRun BranchBound EndpointCodes EndpointScan
GateScan GateResult GatePrograms GateFields LeafParameters StackReturn LeafDivide
LeafBudget LeafWeight LeafInput LeafSize LeafDevice ResidueShift ResidueColumn
ResidueLoad ResiduePipe ResidueJoin ResidueLiteral BitFields BitReturn SignedTape
SignedRows SignedChild SignedCalls SignedSize SignedDevice SignedOpening
SignedStack SignedValue SignedVisit SignedDeposit SignedBudget
TailSweep TailCopy GuardedPrint WeightedRule CoreKeys CoreFilters MidpointTest
WeightedFrames FrameRead FramePrint FrameBases FrameSplit FrameChoice
CallEncoding VisitFrame FinalFrame WeightedTable FrameSpace WeightedTrace
MidpointPair MidpointScan MidpointRun QueueTrace SignedTrace RewriteDevice
CounterMachine CounterEntry CounterPrint TraceFlight BankTransfer PacketFlight
CounterRecovery CounterRate WeightedExecution FastCounter
~~~

**Controller transfer checks.** All 255 bit strings of length zero through seven reached the printer in the required orientation after both initialization and ordinary dispatch. All 4,080 combinations of those strings and two unary sizes from zero through three reached the recovery bank in the required order. These checks isolate transfer steps with a small test controller. The compiled continuation copy also passed on all 255 strings after each of four different field prefixes. The test checks halt, restoration of the input, the complete output and clearance of scratch stacks. The general execution theorem above covers arbitrary valid inputs.

<details>
<summary>Run the controller checks with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.FastCounter
open PolyspacePoset PolyspacePoset.Store PolyspacePoset.Store.Physical
  PolyspacePoset.Store.Physical.Builder PolyspacePoset.Store.Physical.Builder.Weighted

def board : Hardware := ⟨device skip,device skip,device skip,Division.recover⟩

def advance (x : Stage board) (n : ℕ) := (List.range n).foldl (fun y _ => move y) x

def printerTest (u : Strip) : Bool :=
  let dim := dimension 3
  let ok (s : Stage board) (n : ℕ) (r : Strip) :=
    match advance s n with
    | .run z => z.dim == dim && z.input == r.reverse && z.out.isEmpty
    | _ => false
  ok (.before (.weighted dim (u.map Mark.bit))) (u.length+5) (true::false::u) &&
    ok (packet board 3 (false::u)) (u.length+3) (false::u)

def bankTest (u : Strip) (h k : ℕ) : Bool :=
  let src := true::(putNat h ++ (putNat k ++ u.reverse))
  match advance (packet board 3 src) (u.length+h+k+4) with
  | .post z =>
    let rows := (List.finRange (device board.recovery).width).map z.work
    z.dim == dimension 3 && z.input.isEmpty && z.out.isEmpty &&
      rows == [u,dimension h,dimension k,[],[],[]]
  | _ => false

def words := (List.range 8).flatMap fun d => (List.range (2^d)).map (Serial.binary d)
#eval (words.length,words.all printerTest)
#eval words.all fun u => (List.range 4).all fun h => (List.range 4).all (bankTest u h)

def copyTest (l : List ℕ) (u : Strip) : Bool :=
  let tape := fieldsOf l ++ u
  let reg := write (fun _ => 0) 0 3
  let p := copyRest 1
  let z := pack p 0 (layout tape (write reg 1 l.length) [.empty])
  let y := (List.range (5*tape.length+4)).foldl (fun x _ => engineStep x) z
  (command y).isNone && y.dim == dimension 3 && y.input.isEmpty &&
    y.out == (u.map Mark.bit ++ [.empty]) &&
    (List.finRange (device p).width).all (fun j => y.work j == bankAt tape reg j.val)

#eval [[],[0],[1,0],[0,2,1]].map fun l => words.all (copyTest l)
~~~

</details>

**Price, singleton and residue checks.** Five compiled factor comparisons halted after 23, 395, 537, 919 and 1,871 moves. Five factor divisions halted after 69, 597, 453, 993 and 1,356 moves. The endpoint tests returned `[(true, false), (false, true)]` and degrees `[0, 1, 4, 6]`, counting repeated occurrences separately. Six compiled multiply-add examples halted after 9, 49, 207, 373, 532 and 633 moves. Four conversions to delimited fields took 3, 15, 49 and 73 moves. The compiled tests check every intermediate storage bound, compare the entire output word and require empty scratch at halt.

<details>
<summary>Run the comparison, singleton and residue checks with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.SignedBudget
open PolyspacePoset PolyspacePoset.Store PolyspacePoset.Store.Physical
  PolyspacePoset.Store.Physical.Builder PolyspacePoset.Store.Physical.Builder.Division

def checkSpool (p : Prog) (input output : Strip) (limit : ℕ) : Option ℕ :=
  let d := device p
  let rec go (t fuel : ℕ) (e : Engine d) : Option ℕ :=
    if engineBits e > d.states+input.length+t*(d.width+5) then none
    else if (command e).isNone then
      if e.dim == output && e.input.isEmpty && e.out.isEmpty &&
        (List.finRange d.width).all (fun i => (e.work i).isEmpty) then some t
      else none
    else match fuel with
      | 0 => none
      | a+1 =>
      let r := engineStep e
      let bank := Vector.ofFn r.work
      go (t+1) a {r with work := fun i => bank[i]}
  go 0 limit (engineStart d input [])

def compareCheck (d : ℕ) (l r : List ℕ) :=
  checkSpool compareFactors (factorInput d l r) (dimension (decide (l.prod ≤ r.prod)).toNat)
    (factorBudget d (rawFactors l).length (rawFactors r).length)
def divideCheck (d : ℕ) (l r : List ℕ) :=
  checkSpool factorsDivide (factorInput d l r) (Serial.binary d (l.prod/r.prod)).reverse
    (divideBudget d (rawFactors l).length (rawFactors r).length)
#eval [(0,[],[]),(2,[2,3],[2,2]),(3,[2,3],[3,2]),(4,[2,2,3],[5,3]),(6,[7,5],[6,6])].map
  (fun (d,l,r) => compareCheck d l r)
#eval [(1,[],[]),(3,[3,2,1],[2]),(3,[2],[3]),(4,[2,2,3],[5]),(5,[4,3,2,1],[4])].map
  (fun (d,l,r) => divideCheck d l r)

def r (a b : ℕ) := decide (a < b)
#eval let c := [1,3,5]
      let fs := [joint 0 4,joint 0 4,joint 1 4]
      let gs := [joint 1 (joint 2 4)]
      [(allowedAt r c fs gs,allowedAt r c (joint 0 1::fs) gs),
       (acceptedAt r c [1] gs 3,acceptedAt r c [1,3] gs 5)]
#eval let fs := [joint 0 4,joint 0 4,joint 1 4]
      [[],[1],[1,3],[1,3,5]].map fun s => degreeAt r [1,3,5] s fs

def joinCheck (d x z y : ℕ) :=
  checkSpool joinProg (joinInput d x z y) (Serial.binary d (z+x*y)).reverse (joinBudget d)
#eval [(0,0,0,0),(1,1,1,1),(3,7,7,7),(5,30,5,21),(8,255,253,128),(9,511,1,1)].map
  (fun (d,x,z,y) => joinCheck d x z y)
#eval [[],[false],[true,false,true],[false,true,true,false,false]].map fun a =>
  checkSpool delimit a (bitFields a).reverse (17*a.length+3)
~~~

</details>

**Scaling and recovery checks.** The compiled postprocessor has 216 states and six work stacks. On $(n,h,k,x)$ equal to $(0,0,0,1)$, $(1,1,1,0)$, $(2,2,1,16)$, $(2,1,1,7)$, $(3,2,1,36)$ and $(4,4,4,12345)$ it halted after 212, 3,010, 18,736, 17,670, 77,662 and 284,596 moves, respectively. Each run checked every intermediate storage bound and compared the entire final work bank with direct quotient and remainder calculations, including inexact divisions. In this test harness a vector stores the six work stacks after each move to avoid repeated evaluation of earlier updates.

<details>
<summary>Run the scaling checks with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.ScaleRecovery
open PolyspacePoset PolyspacePoset.Store PolyspacePoset.Store.Physical
  PolyspacePoset.Store.Physical.Builder PolyspacePoset.Store.Physical.Builder.Division

def trial (n h k x : ℕ) : Option ℕ :=
  let y := 2^k*n.factorial^h
  let z := n.factorial*x
  let d := Volume.precision n
  let expect := frame d y (z%y) [] (Serial.binary d (z/y)) []
  let rec check (t fuel : ℕ) (e : Engine scaler) : Option ℕ :=
    if engineBits e > postSpace n then none
    else if (command e).isNone then
      if e.dim.isEmpty && e.input.isEmpty && e.out.isEmpty &&
        (List.finRange scaler.width).all (fun i => e.work i == expect.bank i.val) then some t
      else none
    else match fuel with
      | 0 => none
      | a+1 =>
      let r := engineStep e
      let bank := Vector.ofFn r.work
      check (t+1) a {r with work := fun i => bank[i]}
  check 0 (postTime n) (scaledStart n h k x)

#eval (scaler.states,scaler.width)
#eval [(0,0,0,1),(1,1,1,0),(2,2,1,16),(2,1,1,7),(3,2,1,36),(4,4,4,12345)].map
  (fun (n,h,k,x) => trial n h k x)
~~~

</details>

**Ninth successor execution checks.** The structural dispatcher with empty fallback programs had 302 control states and six work stacks. Its eight runs halted after 202, 386, 187, 567, 258, 250, 256 and 280 transitions. Every output matched the expansion, the dimension was restored and all input and work stacks were empty. A compiled shift program passed all 33 inputs from 0 to 32. The initial source decompositions matched the reference trees at dimensions 0, 1 and 2. The latter check compares source expressions. The arbitrary-dimension initialization program is proved existentially in Lean.

The divider had 38 states and six work stacks. Its transition table passed every pair of a four-bit dividend and a positive four-bit divisor (240 cases), a zero-width dividend and two unequal-width pairs. Each check compared the entire final work bank with the expected encoding and checked the space bound at every transition.

<details>
<summary>Run the finite-table checks with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.DivideRecovery
import MathProofs.PolyspacePoset.SourceCases
open PolyspacePoset PolyspacePoset.Store PolyspacePoset.Store.Physical
  PolyspacePoset.Store.Physical.Builder

def checkDevice (d : Device) (n fuel : ℕ) (q : Strip) (out : Source) : Option ℕ :=
  let rec go (i t : ℕ) (e : Engine d) :=
    if (command e).isNone then
      if e.dim == dimension n && e.input.isEmpty && e.out == out &&
          (List.finRange d.width).all (fun j => (e.work j).isEmpty) then some t else none
    else match i with
    | 0 => none
    | j+1 => go j (t+1) (engineStep e)
  go fuel 0 (engineStart d (dimension n) q)

def point3 (i : Fin 3) : Machine.Point (shape 3) := ⟨i⟩

def trials : List (Request (shape 3)) :=
  let x := point3 0
  let y := point3 2
  let l := [x,y]
  [.core true 1 [x] [] 9, .core false 3 [y] l 17,
   .scan (.outer 0) [x] [] 9, .scan (.inner true 3 l [x]) [x,y] [y] 19,
   .terminal (.left 2 l) [] 10, .terminal (.left 0 []) l 9,
   .terminal (.right 2 (some y) 1) [x] 9, .terminal (.right 1 none 0) [x,y] 11]

#eval (partialDevice.states,partialDevice.width)
#eval trials.map fun r => checkDevice partialDevice 3 (58*(putTask r).length+75)
  (putTask r).reverse (raw (expand r))

def shiftTest (n : ℕ) : Bool :=
  let prog := Prog.seq (duplicate 0 1) (.seq (actAt 2 .up)
    (.seq (shiftLoop 1) (.loop (positive 1) (.seq (actAt 1 .down) (mark .empty)))))
  (checkDevice (device prog) n (30*n+15) [] (List.replicate (n/2) .empty)).isSome

#eval (List.range 33).all shiftTest

def rootCheck (n : ℕ) :=
  let a := n*n
  let b := outBase n
  let u := initialBins n
  let sums := List.replicate (n+1) Mark.seq ++ rawCode (putBits b (Serial.binary (Machine.digits n) 0))
    ++ backs (n+1) (sumItem n a b)
  let first := pieces (n+1) (firstItem n a (b+Machine.digits n)) ++
    rawCode (putBits (b+Machine.digits n) (resultBits n 0))
  sourceFor n [] == pairSource u (pairSource sums first)

#eval (List.range 3).map rootCheck

open PolyspacePoset.Store.Physical.Builder.Division

def divisionCheck (k d x y : ℕ) : Bool :=
  let rec go (f : ℕ) (z : Engine divider) : Bool :=
    if engineBits z > Division.space d k then false else
    if (command z).isNone then
      let result := endAt d y k (x/y) (x%y)
      z.dim.isEmpty && z.input.isEmpty && z.out.isEmpty &&
        (List.finRange divider.width).all (fun j => z.work j == result.work j)
    else match f with
    | 0 => false
    | i+1 => go i (engineStep z)
  go (Division.time d k) (beginAt d y k x)

#eval (divider.states,divider.width)
#eval (List.range 16).all fun x => (List.range 15).all fun j => divisionCheck 4 4 x (j+1)
#eval [divisionCheck 0 1 0 1, divisionCheck 8 3 253 5, divisionCheck 5 8 17 233]
~~~

</details>

**Eighth successor execution checks.** With only the matrix as the initial data, the empty order halted in 7,104 moves with four prefix-tree requests, a maximum of 8,348 interpreter and writer bits, and eight data bits at halt. The answer was one extension and zero jumps. Nested branches with a shared successor agreed with the reference store on all sixteen four-bit inputs. Placing a request in either unchosen arm caused zero calls and both runs wrote beyond the original data extent correctly. A separate test with three labels built one block of each request type and checked the entire reversed spool, pending suffix, data bits and empty argument stack. All four passed. These tests exercise the interpreter with the specified external producer.

<details>
<summary>Run the moving-head examples with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.PhysicalResult
open PolyspacePoset PolyspacePoset.Store PolyspacePoset.Store.Physical

def trial (n : Nat) (fuel : Nat) (s : State) : Option (Nat × Nat × Nat × Strip) :=
  let rec go (i t peak calls : Nat) (z : State) :=
    let top := max peak (stateBits z)
    match z with
    | .run ⟨[],[],[],r,.live false⟩ => some (t,top,calls,r)
    | _ =>
      match i with
      | 0 => none
      | j+1 => go j (t+1) top (calls+(requestOf z).isSome.toNat) ((runtime n).step z)
  go fuel 0 0 0 s

#eval (trial 0 200000 (bare 0 (fun _ => false))).map fun (t,k,q,r) =>
  (t,k,q,r.length,countAt 0 r,jumpsAt 0 r)

def branchTrial (x : Nat) : Bool :=
  let m : Memory := fun i => x.testBit i
  let c := Code.seq (.branch 1
    (.branch 0 (.set 3 (.lit true)) (.set 0 (.load 2)))
    (.branch 2 (.set 1 (.nand 0 3)) (.set 2 (.lit false)))) (.set 3 (.nand 1 0))
  let z := State.print [] (dataBits 4 m) (beginWrite (rawCode c))
  match trial 0 1000 z with
  | some (_,_,0,r) => r == dataBits 4 (run c m).mem
  | _ => false

#eval (List.range 16).all branchTrial

def skipTrial (flag : Bool) : Bool :=
  let call := invoke [true,false,true]
  let keep := assign 2 (.lit true)
  let c := if flag then arms 0 keep call else arms 0 call keep
  match trial 0 1000 (.run (ready c [flag])) with
  | some (_,_,0,r) => r == [flag,false,true]
  | _ => false

#eval [false,true].map skipTrial

def checkSpool (r : Request (shape 3)) : Bool :=
  let t : Script := [.set true,.write]
  let m := [false,true,true]
  let q := putTask r
  let c := expand r
  let x := State.run (ready (invoke q ++ t) m)
  let rec go (i : Nat) (s : State) :=
    match s with
    | .run ⟨u,o::w,l,d,.live false⟩ =>
      u == t && l.isEmpty && d == m && o::w == (Physical.emit c).reverse
    | _ =>
      match i with
      | 0 => false
      | j+1 => go j ((runtime 3).step s)
  go (q.length+3*(raw c).length+5) x
#eval let u := Machine.numbered (shape 3)
      [Request.core false 1 (u.take 1) (u.drop 1) 9,
       .terminal (.left 1 []) u 9,
       .scan (.outer 2) u [] 9,
       .pick (.last (.left 1 []) u) u [] 9].map checkSpool
~~~

</details>

**Seventh successor execution checks.** Starting with the empty matrix, the serialized machine halted with one extension and zero jumps in 243 online steps. Peak control length was 1,953 bits. The depth-bounded controller completed the empty and singleton cases with the same answers, using 3 and 16 expansions respectively. Both outcomes of the branch test agreed with the reference program on all three data bits. Eight serialized requests on three labels round-tripped and the cursor skipped all eight without consuming the suffix. The instrumented empty run charged 1,176,834,811,024 units. This deliberately loose bound includes a full rewrite of the polynomial data reservation at every transition.

<details>
<summary>Run the online examples with <code>lean -s 131072 -DwarningAsError=true</code>.</summary>

~~~lean
import MathProofs.PolyspacePoset.SerialControl
open PolyspacePoset PolyspacePoset.Store

def runStrip {n k : Nat} (p : Machine.Matrix n) (s : Online k) :
    Nat → Nat × Nat × Online k
  | 0 => (0,s.1.length,s)
  | u+1 =>
    if s.1.isEmpty then (0,0,s) else
      let a := serialStep p s
      let (t,l,r) := runStrip p a.1 u
      (t+1,max s.1.length l,r)

#eval let (t,l,r) := runStrip (shape 0) (boot 0 fun _ => false) 2000
      let m := extendData r
      (r.1.isEmpty,Serial.readBinary (sample m 1 1),Serial.readBinary (sample m 2 1),t,l)
#eval [0,1].map fun n =>
    let z := stream n (fun _ => false)
    let m := z.out.mem
    (z.complete,Serial.readBinary (sample m (outBase n) (Machine.digits n)),
      Serial.readBinary (sample m (outBase n+Machine.digits n) (n+1)),z.out.ticks,z.calls)
#eval [false,true].map fun b =>
    let c := Code.seq (.branch 0 (.set 1 (.lit true)) .done) (.set 2 (.nand 1 0))
    let m : Memory := fun i => i == 0 && b
    let p := shape 1
    let (_,_,r) := runStrip p (restrictTo 3 (codeBits p c) m) 20
    r.1.isEmpty && (List.finRange 3).all (fun i => r.2 i == (run c m).mem i.val)

def requests : List (Request (shape 3)) :=
  let p := shape 3
  let q := Machine.numbered p
  let a := q.take 1
  let b := q.drop 1
  [.core true 2 q [] 91, .terminal (.left 1 b) a 25,
   .terminal (.right 2 a.head? 4) b 15, .scan (.outer 2) b a 40,
   .scan (.inner false 1 q []) a b 25,
   .pick (.single false a b) b [] 12,
   .pick (.fork true 1 q [] b) [] [] 37,
   .pick (.last (.right 0 none 0) q) q [] 14]
def codecTrial : Bool :=
  let p := shape 3
  let l := requests.map (fun r => emitWord (Control.ask r))
  let t := [false,true,true]
  let each := l.all fun w =>
    let (op,r,v) := (wordCursor p).scan (w ++ t)
    emitWord op == w && v == w && r == t
  let (_,s,v) := (skipCursor p l.length).scan (l.flatten ++ t)
  each && s == t && v == l.flatten
#eval codecTrial
#eval let run := journey (shape 0) (boot 0 fun _ => false) 243
      (run.now.1.isEmpty,run.peak-dataLimit 0,run.traffic+initialCharge 0)
~~~

</details>

**Sixth successor execution checks.** With the fresh modules the empty order returned one extension and zero jumps in 109 transitions with address extent 8. The singleton gave the same pair in 25,204 transitions with extent 10,370. The flat machine agreed on the entire finite data region at halt for the empty order and both paths of a conditional with a shared successor. The Pascal program gave [1, 2, 1]. Starting with all bits set, the empty-core board decoded to the single word 1 in 467 ticks with extent 374. The three-bit arithmetic, readout and 2,702 ideal tests described below also passed again.

<details>
<summary>Run the new examples with <code>lean -s 131072 -DwarningAsError=true</code> in the same environment.</summary>

~~~lean
import MathProofs.PolyspacePoset.FlatExecution
open PolyspacePoset PolyspacePoset.Store

def flatTest (c : Code) (m : Memory) (k : Nat) : Bool :=
  let r := run c m
  match (pulse (tape c))^[r.ticks] (some (initial c k m)) with
  | none => false
  | some s => s.1 == (tape c).length && (tick (tape c) s).isNone &&
    (List.finRange k).all (fun i => s.2 i == r.mem i.val)
#eval [false,true].map fun b => flatTest (Code.seq (Code.branch 0 (.set 1 (.lit true)) .done)
  (.set 2 (.nand 1 0))) (fun i => i == 0 && b) 3
#eval flatTest (jumpProgram 0) (fun _ => false) 8
#eval let r := run (jumpProgram 0) (fun _ => false)
      (Serial.readBinary (sample r.mem 1 1),Serial.readBinary (sample r.mem 2 1),r.ticks,r.top)
#eval let r := run (jumpProgram 1) (fun _ => false)
      (Serial.readBinary (sample r.mem (outBase 1) 3), Serial.readBinary (sample r.mem (outBase 1+3) 2), r.ticks,r.top)
#eval (List.range 3).map fun j =>
    let r := run (chooseCode 2 2 j 0) (fun _ => true)
    Serial.readBinary (sample r.mem 0 (Machine.digits 2))
#eval let c := descendCode false (shape 0) 0 [] [] 0
      let r := run c (fun _ => true)
      ((readBoard (shape 0) r.mem 0).map (fun row => row.2.val),r.ticks,r.top)
~~~

</details>

**Fifth successor execution checks.** In Lean, all 64 pairs of three-bit words passed addition and multiplication modulo 8. Using the same pair as a two-bin histogram, the addressed readout returned the correct sum modulo 8 and first positive index, including the all-zero default. The ideal program also agreed with a direct containment, cardinality and predecessor test in all 2,702 cases. For $0\le n\le 3$ these cases use every strictly upper-triangular Boolean matrix, including those without transitive closure, every core and candidate mask and every size from zero through $n+1$. On a three-label order with one minimum and two incomparable maxima, the complete guarded cursor also passed all 40 combinations of the eight core masks and sizes zero through four. It recorded the expected set of accepted masks and restored the 15 input and cursor bits on every run. These tests exercise the component programs independently of the asymptotic statements.

**Fourth successor finite comparisons.** On the 408 orders through five labels, all three U, B and C branches agreed with the independent permutation counts. Repeating the comparisons with the restoring divider gave 1,224 correct quotients and 1,224 zero remainders. This covers 6,390 extensions. The rational selector chose U on 77 inputs, A on 297, B on 34 and C on none. Both implementations of the selected output were checked on 115 inputs, covering all choices of U or B and the four A cases of size at most three. The other 293 selected A outputs were outside this run. The serial matrix traversal also returned $(1,0)$ on the empty input and $(2,1)$ on the three-point fork.

**Third successor finite comparisons.** The bounded `Machine.run` matched all 51 transitively closed orders with labels in topological order through four vertices, plus the first 121 five-vertex orders in increasing comparison-mask order. These 172 cases include 3,253 extensions. The timed comparison stopped after 245 seconds. The other 236 five-vertex cases were not checked with this implementation. For the explicit matrix entry point the empty order gave $(1,0)$ and the three-point fork with one minimum gave $(2,1)$.

For each of the 408 orders through five labels, enumerate every choice of a core for which each remaining label has at most one remaining comparable neighbor. The Lean `stream` numerator, multiplied by $n!$, equalled the independently enumerated count times $2^{t+p}(n!)^h$ on all 8,959 decompositions. The computed B and C routes also gave the direct count with zero division remainder on every one of the 408 orders. These checks use principal ideals as labels and a separately written permutation oracle. The general identity now follows independently from the permutation proof above.

**Earlier finite comparisons.** Direct permutation enumeration and the earlier bank-based Lean evaluator agreed on all 408 transitively closed orders with labels in topological order through size five, including zero. The comparisons covered all 2,379 histogram entries, all minima and counts, totalling 6,390 extensions. Each vertex was encoded by its principal ideal and the input list was reversed. A separate test used chain cores with optional labels whose predecessor sets were arbitrary chain prefixes. For $(q,|A|)=(0,3),(1,3),(2,2),(3,2)$, all prefix assignments, tags and degrees gave 77 tagged instances and 258 degree rows. For each row the score assigned a distinct radix-$4096$ digit to every combination of selection, terminal tag, first token, last token and bump count. At most $5!$ words contribute to any row, so no carry can hide a discrepancy. All rows matched direct enumeration. The fixtures and drivers were independently written for this check. No fetched scripts or hooks ran.

**Paper.** Two separate untrusted Tectonic builds with the cached bundle and fixed timestamp gave byte-identical six-page PDFs matching the committed file. Page 6 describes both uniform move bounds and the weighted scan. It was checked after rendering. [Build instructions](preprints/polyspace-poset-algorithms/README.md)

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `a97fa3e4e8af5bcb0971ac8aac2e6104f2dc8d2f64ae86ca274c9f44d81e7697` |
| `paper.pdf` | `78bc83690e44e92c9015340fdc7cbe16dd860307231cd31f78709b9723dd8c1a` |

## Earlier standalone certificates

| File | Named theorems | Scope |
| --- | ---: | --- |
| [PolyspaceLinearExtensions](research/reports/2026-11-29-polyspace-poset-algorithms/PolyspaceLinearExtensions.lean) | 5 | Two rational comparisons at $m/n=7/64$, the pair fixed point, factorial cancellation, Pascal’s identity and a tag split. |
| [RankedJumpOrders](research/reports/2026-11-29-polyspace-poset-algorithms/RankedJumpOrders.lean) | 2 | Quotient and remainder in a product block, and the count of permutations ending away from the tag. |
| [MarkedJumpStreaming](research/reports/2026-11-29-polyspace-poset-algorithms/MarkedJumpStreaming.lean) | 6 | Local factors, a powerset expansion, and four relation lemmas about strict positions, consecutive edges and acyclicity. |
| [AntichainVolumeCount](research/reports/2026-11-29-polyspace-poset-algorithms/AntichainVolumeCount.lean) | 4 | Pair charge, the two $2.478$ cutoffs and distribution over a signed width. |
| [PairedResidualVolume](research/reports/2026-11-29-polyspace-poset-algorithms/PairedResidualVolume.lean) | 3 | Signed area polynomial, two unit factors and two slope inequalities. |
| [NestedMatchingVolume](research/reports/2026-11-29-polyspace-poset-algorithms/NestedMatchingVolume.lean) | 2 | Weights on two and four labels, two second-matching factors and the sum of the four integer weights. |

These six standalone certificates were the initial checks. The later modules linked above supply the tagged histogram, strict gate and price inequalities. The earlier checks of local identities are retained for comparison.

## Earlier independent checks

The earlier verification of the original slot formula used a separate [standard-library checker](preprints/polyspace-poset-algorithms/checks.py) from the mathematical descriptions. It imports no draft code. These tests check the formulas on finite inputs and provide no asymptotic guarantee.

* The slot recurrence and outer join agreed with direct permutation histograms on all 408 transitively closed orders with labels in topological order on zero through five vertices. The earlier checks also compared 375 full tagged tables on a four-label chain with three optional labels, varying their predecessor prefixes and tag.
* Exact rational integration over individual core words gave the direct extension count for 8,959 choices of an order and a core with residual components of size at most two. This tests the expansion independently of the midpoint implementation.
* The eight four-label orientations gave maximum weight $124/315$. Exact rational arithmetic confirmed the two histogram threshold inequalities and all five comparisons for the weighted geometric mean on page 6.

<details>
<summary>Lean audit used after compiling the six standalone modules</summary>

Run this in a separate Lean file with the freshly compiled modules and the pinned packages on the import path.

~~~lean
import AntichainVolumeCount
import MarkedJumpStreaming
import NestedMatchingVolume
import PairedResidualVolume
import PolyspaceLinearExtensions
import RankedJumpOrders
open Lean
#eval show MetaM Unit from do
  let env ← getEnv
  let targets := [`AntichainVolumeCount, `MarkedJumpStreaming, `NestedMatchingVolume,
    `PairedResidualVolume, `PolyspaceLinearExtensions, `RankedJumpOrders]
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless targets.contains m do continue
    seen := seen.insert m
    for ci in data.constants do
      let some idx := env.getModuleIdxFor? ci.name | throwError "missing owner"
      unless env.header.moduleNames[idx]! == m do continue
      checked := checked + 1
      if let .thmInfo _ := ci then theorems := theorems + 1
      for a in ← Lean.collectAxioms ci.name do
        unless [``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected {a} in {ci.name}"
        used := used.insert a
  unless seen.size == 6 && theorems ≥ 22 do throwError "incomplete audit"
  IO.println s!"{seen.size} modules {checked} declarations {theorems} theorem entries {used.toList}"
#print axioms AntichainVolumeCount.pairCharge
#print axioms AntichainVolumeCount.sparseBranchCutoff
#print axioms AntichainVolumeCount.denseBranchCutoff
#print axioms AntichainVolumeCount.splitWidth
#print axioms MarkedJumpStreaming.per_edge_factor
#print axioms MarkedJumpStreaming.subset_factor
#print axioms MarkedJumpStreaming.index_increase_of_transGen
#print axioms MarkedJumpStreaming.consecutive_transGen_is_direct
#print axioms MarkedJumpStreaming.consecutive_forced_comparison
#print axioms MarkedJumpStreaming.forced_acyclic
#print axioms NestedMatchingVolume.localWeights
#print axioms NestedMatchingVolume.secondFactors
#print axioms pairedAreaSigned
#print axioms twoUnitExact
#print axioms switchSlope
#print axioms PolyspaceLinearExtensions.matchingExponentNumerators
#print axioms PolyspaceLinearExtensions.positiveIntegerCancellationExample
#print axioms PolyspaceLinearExtensions.matchingFixedPoint
#print axioms PolyspaceLinearExtensions.terminalSlotPartition
#print axioms PolyspaceLinearExtensions.tagPermutationPartition
#print axioms RankedJumpOrders.productRank
#print axioms RankedJumpOrders.nonTagFinalOrderCount
~~~

</details>
