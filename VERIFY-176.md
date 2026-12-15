# Verification of PR #176

**Draft · PARTIAL.** Lean proves exact labelled counting, the tagged histogram, every jump bin and the attained minimum. It bounds subset visits for the full histogram by $5(n+1)^8(2.4889)^n$ and proves bounds on reserved space, table contents and selected operations. The headline bit-time and live-space guarantees and the faster volume algorithm remain open.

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

## Successor verification on 15 December 2026

The proof and paper are at `47c6ae135261c09b9e3b44bff09c5919c15093f7`. Work resumed at `6d9ae5bdabf862c189b58b41c87ea66998259ddd`. Merge `64855d90b` incorporated master through #178. Merge `cbd2fd722` incorporated master `4b9a3b5729364d9f8a7c16898f38ac9593d2bb33` through #180. The catalogue and root imports retain both incoming entries.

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

### Faster plain counting

[Gate](lean/MathProofs/PolyspacePoset/Gate.lean) proves the strict comparison at the first successor for arbitrary strictly ordered coordinates, including a shared endpoint witness. The previous prefix must contain every lower witness. A missing upper or lower endpoint makes the strict comparison true for interior coordinates. `signed_transition` substitutes the predicate into the rational area identity.

[Expansion](lean/MathProofs/PolyspacePoset/Expansion.lean) gives a streaming signed expansion over a list of singleton and pair factors with two or six choices per unit. `expand_value` and `expansion_count` prove the scaled product and the number of terms, counting repeated occurrences separately. For a list of signed paths whose $h$ denominators all lie in $[1,n]$, `numerator_value` clears the denominators with scale $D=n!$. The paper uses the smaller least common multiple. `recover` proves exact signed integer division **assuming** the rational path sum times $n!$ equals the count times $2^{t+p}$.

[VolumeRate](lean/MathProofs/PolyspacePoset/VolumeRate.lean) proves the five strict rational comparisons, the weighted product factorization, and `least_price` for all natural parameters $n,m,x,y,s$. The least of the four displayed prices is at most $(30893/12500)^n$. This arithmetic lemma does not establish the prices of the evaluators.

## Remaining obligations

1. **Live storage.** Complete the refinement from the recursive values and peak reservations to an execution with an explicit indexed representation. Account for the transient storage of every primitive, including set operations, table construction and lookup, the current order and subset iterators, arithmetic scratch and output. Show that all temporaries fit the stated limits simultaneously and that the rolling layers and sibling workspaces are released as assumed.
2. **Bit time for the headline.** Connect the full evaluator on numbered labels and an encoded order to bit operations. Cover preprocessing, all scan and ideal-test overhead, all degrees and endpoint keys, tag passes and both joins, the arithmetic inside each lookup and update, and the final summation and minimum scan. Prove the remaining intermediate width bounds, including binomial and factorial computation, then sum those bit costs against the visit bound. A proof for arbitrary duplicate-heavy input lists must also charge for reading the input.
3. **Faster volume evaluator.** Construct the path family from each core order and residual decomposition, including assignment of endpoint occurrences, the zero and unit cases, enforcement of all gates and the prefix denominators. Prove the order-volume or equivalent combinatorial identity required by `recover`, and verify the weighted midpoint path recursion. Implement the nested matching choices and prove the four evaluator prices, including the four-label weights and second-link savings. Bound bit time and live space uniformly. The numerical price combination is complete. Ranking, sampling and marked-adjacency variants are separate from the headline.

## Fresh verification

The exclusive lock was `/tmp/math-lean-build.lock`. The checks used more than 440 GiB free against the 100 GB floor, elan Lean 4.35.0 and the repository pin. The nine package heads matched the manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Imports used only the new output directory and the pinned package libraries. The build covered this PR's Lean inputs. The unrelated repository-wide library was outside the check.

| Inputs | Modules | Unique declarations | Theorem entries | Named theorems |
| --- | ---: | ---: | ---: | ---: |
| Main development | 33 | 858 | 578 | 232 |
| Earlier standalone companions | 6 | 81 | 47 | 22 |
| Total | 39 | 939 | 625 | 254 |

All 39 modules passed fresh compilation with warnings as errors and one-thread kernel replay. Their compiled files matched the separately built development or companion files byte for byte. The [main audit](lean/PolyspacePosetAudit.lean) counts each declaration once by its owning module. There were 862 stored entries in the 33 main modules, including four repeated generated theorem entries. The two audits collected dependencies for all declarations, including generated and private ones. The axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`. There were zero other axioms and zero occurrences of `sorry`, `admit` or `native_decide` in the Lean inputs or audit. Of the 218 public main theorems checked with `#print axioms`, 198 used all three, 14 used only `propext` and `Quot.sound`, three used only `propext` and three had no axioms. The respective numbers for the 22 named companion theorems were 14, four, one and three.

**Reproduction.** In `lean/`, create an empty output directory with subdirectory `MathProofs/PolyspacePoset/` and put its root first on `LEAN_PATH`, followed only by the pinned package libraries. Compile the following module stems in order using `lean -DwarningAsError=true -o`, preserving the module paths. Run `lean -DwarningAsError=true PolyspacePosetAudit.lean` and `LEAN_NUM_THREADS=1 leanchecker -v MathProofs.PolyspacePoset` in the same environment. Compile the standalone companions separately, then replay their six module names and run the audit below.

~~~text
Words Insertion Cut Bijection Recurrence Scan Traversal Counter Stack
Exact Matching Work Outer Residual Price Rate Main
Bumps Slots Weighted Bins Tag Endpoints Jumps Capacity Profile Banks
Histogram Resident Traffic VolumeRate Gate Expansion
~~~

**Finite comparisons.** Direct permutation enumeration and the compiled Lean evaluator agreed on all 408 transitively closed orders with labels in topological order through size five, including zero. The comparisons covered all 2,379 histogram entries, all minima and counts, totalling 6,390 extensions. Each vertex was encoded by its principal ideal and the input list was reversed. A separate test used chain cores with optional labels whose predecessor sets were arbitrary chain prefixes. For $(q,|A|)=(0,3),(1,3),(2,2),(3,2)$, all prefix assignments, tags and degrees gave 77 tagged instances and 258 degree rows. For each row the score assigned a distinct radix-$4096$ digit to every combination of selection, terminal tag, first token, last token and bump count. At most $5!$ words contribute to any row, so no carry can hide a discrepancy. All rows matched direct enumeration. The fixtures and drivers were independently written for this check. No fetched scripts or hooks ran.

**Paper.** Two separate untrusted Tectonic builds with the cached bundle and fixed timestamp gave byte-identical six-page PDFs matching the committed file. Pages 2, 3 and 6 now describe the insertion recurrence, tag passes and proof scope. [Build instructions](preprints/polyspace-poset-algorithms/README.md)

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `5eb6b91006b48c987a52698785808990e94b5f381f00d3d69d58f40f1c10a263` |
| `paper.pdf` | `7ed4ba794e44627d39c5af6c5d89d8b8516ae76141dfa7f535f79b1973d8c8e7` |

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
