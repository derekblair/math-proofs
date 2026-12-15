# Verification of PR #176

**Draft · PARTIAL.** [Volume.numbered_results](lean/MathProofs/PolyspacePoset/Chosen.lean) proves the exact labelled extension count by two algorithms and the attained minimum jump number. The [volume identity](lean/MathProofs/PolyspacePoset/VolumeIdentity.lean), the U and A estimates and the joint choice among all four prices are proved. The exponential rates $O^*(2.4889^n)$ and $O^*(2.47144^n)$ with polynomial space hold for the defined resource charges. The remaining [bit-level simulation obligations](#remaining-obligations) prevent an unconditional bit-complexity verdict.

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
The [polynomial certificate](lean/MathProofs/PolyspacePoset/Polynomial.lean) uses constants, the variable, addition, multiplication and fixed natural powers. The bounds refer to the indexed charges defined below. The full refinement to primitive bit operations remains open.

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

The fourth successor starts at `7a4db215794d71d453aab97217ac3a3085d646ea`, already containing master through `c5a43f5eb8d5938b1d2893577501b0b5cf8fdb25`. [Chosen](lean/MathProofs/PolyspacePoset/Chosen.lean) imports the full development. `Volume.numbered_results` states both counts on the **same** matrix input and the same set of labelled extensions. It includes minimum attainment, optimality and the following bounds for the defined observations.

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

## Remaining obligations

1. **Complete bit execution and simultaneous storage for jumps.** The list evaluator and the allocation trace are linked to the reference answer and charges. A strip still reserves bits without specifying all the operations on those addresses. Supply the remaining control implementations, including list and Cartesian cursor construction, set filters and differences, unary key and score transformations, branch and stack updates, input loading and readout. Compose the proved local routines into a single store transition invariant. In particular, prove that each child result is copied into the reserved parent fields before workspace reuse, that all live references stay valid, and that the actual simultaneous scratch and operation counts fit at each step. The matrix input already supplies the transitive strict comparisons.
2. **Complete bit execution for the faster evaluator.** Selection comparisons and final division have separate checked column counts. Still charge matching construction, building the price powers and products, forming and streaming endpoints and gates, interval scans and joins, signed arithmetic, factorial construction and scaling. Prove intermediate word bounds through those loops and a simultaneous live-bit invariant for the chosen branch, including the A case above. Frame counts and final magnitude bounds alone do not prove this. Ranking, sampling and marked-adjacency variants are outside the headline.

## Fresh verification

The verified code, audit and paper are at `d7ccb45a72b6e5f2704c44994b7a5e3c7c5d592a`. The exclusive lock was `/tmp/math-lean-build.lock`. The checks used 472,594,919,424 bytes free against the 100 GB floor, elan Lean 4.35.0 and the repository pin. The nine package heads matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Imports used only the new output directory and the pinned package libraries. The build covered this PR's Lean inputs. The unrelated repository-wide library was outside the check.

| Inputs | Modules | Unique declarations | Theorem entries | Named theorems |
| --- | ---: | ---: | ---: | ---: |
| Main development | 103 | 3,127 | 1,960 | 684 |
| Earlier standalone companions | 6 | 81 | 47 | 22 |
| Total | 109 | 3,208 | 2,007 | 706 |

All 109 modules passed fresh compilation with warnings as errors and one-thread kernel replay. Their compiled files matched the separately built development or companion files byte for byte. The [main audit](lean/PolyspacePosetAudit.lean) counts each declaration once by its owning module. There were 3,134 stored entries in the 103 main modules, including seven repeated generated entries. The two audits collected dependencies for all declarations, including generated and private ones. The axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`. There were zero other axioms and zero occurrences of `sorry`, `admit` or `native_decide` in the Lean inputs or audit. Of the 671 public main theorems checked with `#print axioms`, 546 used all three, 63 used only `propext` and `Quot.sound`, 52 used only `propext` and ten had no axioms. The respective numbers for the 22 named companion theorems were 14, four, one and three.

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
~~~

**Fourth successor finite comparisons.** On the 408 orders through five labels, all three U, B and C branches agreed with the independent permutation counts. Repeating the comparisons with the restoring divider gave 1,224 correct quotients and 1,224 zero remainders. This covers 6,390 extensions. The rational selector chose U on 77 inputs, A on 297, B on 34 and C on none. Both implementations of the selected output were checked on 115 inputs, covering all choices of U or B and the four A cases of size at most three. The other 293 selected A outputs were outside this run. The serial matrix traversal also returned $(1,0)$ on the empty input and $(2,1)$ on the three-point fork.

**Third successor finite comparisons.** The bounded `Machine.run` matched all 51 transitively closed orders with labels in topological order through four vertices, plus the first 121 five-vertex orders in increasing comparison-mask order. These 172 cases include 3,253 extensions. The timed comparison stopped after 245 seconds. The other 236 five-vertex cases were not checked with this implementation. For the explicit matrix entry point the empty order gave $(1,0)$ and the three-point fork with one minimum gave $(2,1)$.

For each of the 408 orders through five labels, enumerate every choice of a core for which each remaining label has at most one remaining comparable neighbor. The Lean `stream` numerator, multiplied by $n!$, equalled the independently enumerated count times $2^{t+p}(n!)^h$ on all 8,959 decompositions. The computed B and C routes also gave the direct count with zero division remainder on every one of the 408 orders. These checks use principal ideals as labels and a separately written permutation oracle. The general identity now follows independently from the permutation proof above.

**Earlier finite comparisons.** Direct permutation enumeration and the earlier bank-based Lean evaluator agreed on all 408 transitively closed orders with labels in topological order through size five, including zero. The comparisons covered all 2,379 histogram entries, all minima and counts, totalling 6,390 extensions. Each vertex was encoded by its principal ideal and the input list was reversed. A separate test used chain cores with optional labels whose predecessor sets were arbitrary chain prefixes. For $(q,|A|)=(0,3),(1,3),(2,2),(3,2)$, all prefix assignments, tags and degrees gave 77 tagged instances and 258 degree rows. For each row the score assigned a distinct radix-$4096$ digit to every combination of selection, terminal tag, first token, last token and bump count. At most $5!$ words contribute to any row, so no carry can hide a discrepancy. All rows matched direct enumeration. The fixtures and drivers were independently written for this check. No fetched scripts or hooks ran.

**Paper.** Two separate untrusted Tectonic builds with the cached bundle and fixed timestamp gave byte-identical six-page PDFs matching the committed file. Page 6 summarizes the discrete proof and identifies the boundary of the Lean result. It was checked after rendering. [Build instructions](preprints/polyspace-poset-algorithms/README.md)

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `dcd44397766d2016d4c68328527fe6effe19a7b4c65e69b1466578155250aa6c` |
| `paper.pdf` | `4a3c0211ff2aaf407d3e402fc487059ee3468996d8098ae435005f089928f513` |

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
