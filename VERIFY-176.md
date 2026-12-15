# Verification of PR #176

**Draft. The untagged counter is correct for every finite labelled poset.** Lean also bounds its total subset charge by $5(n+1)^6(2.4889)^n$. The deterministic bit-time and live-space bounds are still open in Lean, as are the tagged jump histogram and the faster volume algorithm.

[Paper](preprints/polyspace-poset-algorithms/paper.pdf) · [Source](preprints/polyspace-poset-algorithms/paper.tex) · [Base theorem](lean/MathProofs/PolyspacePoset/Main.lean) · [Audit](lean/PolyspacePosetAudit.lean) · [Reports](research/reports/2026-11-29-polyspace-poset-algorithms/)

## What the theorem counts

`PolyspacePoset.base_counter` takes an arbitrary list of labels in a partial order with decidable equality and strict comparison. The distinct labels form the induced finite poset $P$, with $n=|P|$. Input order is immaterial. Repeated occurrences of one label describe a single vertex. The result is the cardinality of the permutations of $P$ in which no later label is strictly below an earlier label. This gives one extension for the empty input. The universal permutation enumeration appears only in the specification.

For optional maximal labels $A$ disjoint from a core $Q$, `counter_correct` and `row_subsets` identify entry $k$ with $\sum_{S\subseteq A,\ |S|=k}e(Q\cup S)$. A label is early if no member of the right core $R$ precedes it. Fix a left ideal $L$, write $E$ for the early labels and $B=A\setminus E$. A prefix using $i$ early labels, a stripped suffix using $r$ late labels and $j=k-i-r$ extras contribute

$$F(L,E;i)F(R,B;r)\binom{|E|-i}{j}\prod_{t=0}^{j-1}(|R|+r+t).$$

Each extra has one recoverable position after the first suffix token. The first $|L|$ core labels and the first subsequent core token determine the cut even if there are intervening optionals. The proof works for any cut with nonempty right core. In particular the singleton base can cut at zero and count ordered subsets on each side of the sole core token. This polynomial base and a scan of all subsets implement the mathematical recurrence independently of the Python helper's closed formula and pruned enumerator.

## Proof map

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

## Remaining obligations

1. **Base counter resources.** Relate `totalWork` to actual bit operations on an explicit encoding of the input order. Bound the work of enumerating and testing each candidate, updating all degrees and computing binomials, products, sums and their intermediate operands. Account for the live iterator state, both child vectors, partial sums, temporaries and the depth-first stack. The active-chain and completed-entry lemmas alone do not bound peak allocation. No claim of verified running time for the Lean runtime or the Python implementation follows.
2. **Jump histogram and minimum in $O^*(2.4889^n)$.** Prove the tagged table and base invariants, occupied bump gaps, terminal tag counts, boundary comparisons and dual endpoint join. For $n>0$ convert bump index $b$ to jump index $n-1-b$ and recover the minimum from the largest occupied bump index. Handle the empty word at index zero. Prove the time and space bounds with the extra table dimensions and tag passes.
3. **Faster plain counting in $O^*(2.47144^n)$.** Prove the signed singleton and pair expansion over core orders, the strict gate at each prefix transition and exact integer recovery from the scaled path sum. Verify the four evaluators, their prices, the five product inequalities, and uniform bit-time and live-space bounds. This rate does not apply to the histogram. Ranking, sampling and marked-adjacency variants also lack end-to-end verification.

## Verification on 15 December 2026

The proof and manuscript are at `46a7f463f8547c53bb6bd09fd1b7154dd142feab`. The resume point was `47500ca96814346a7dac0e0a197d544b79ee4f03`. Master advanced during the work. Merge `3747202abc7144b516bc1c3efad5a60b3893b473` incorporates master `c6deddc7dcd84b5b1845a59a65c07b5e27277985` through PR #175. Both the catalogue and the Lean root retain the previous entries and add PR #176.

**Build scope.** The clean builds on nibbles used the exclusive host lock `/tmp/math-lean-build.lock`, checked the 100 GB disk floor and used elan with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine dependency heads matched the manifest. Only pinned package outputs and fresh output directories were on the Lean import path. I compiled this PR's Lean modules individually with warnings treated as errors and replayed them against their imports with `leanchecker -v` on one thread. The figures below cover the PR modules only. The unrelated repository-wide library was outside this check.

| Fresh Lean inputs | Modules | Declarations | Theorem entries | Named theorems |
| --- | ---: | ---: | ---: | ---: |
| Base counter | 17 | 429 | 291 | 116 |
| Earlier standalone companions | 6 | 81 | 47 | 22 |
| Total | 23 | 510 | 338 | 138 |

The table counts distinct declarations in the imported environment. The 17 counter files store 433 entries. Both `Counter` and `Work` serialize the same four generated theorems, `sweep.congr_simp`, `walk.eq_1`, `walk.eq_2` and `walk.eq_def`. The audit counts each once using its owning module. All 23 compiled module files were byte-identical before and after the master merge.

The sources and audit contain zero occurrences of `sorry`, `admit` and `native_decide`. The declaration audit uses `Lean.collectAxioms` and includes private and generated declarations. The union is `propext`, `Classical.choice`, `Quot.sound`, with zero other axioms. The [compiled-module audit](lean/PolyspacePosetAudit.lean) also prints the axiom sets for the main results. For all 99 public base-counter theorems, `#print axioms` gave all three for 94, just `propext` and `Quot.sound` for three, and no axioms for two. Of the 22 named companion theorems, 14 use all three, four use only `propext` and `Quot.sound`, one uses only `propext`, and three are axiom-free.

**Reproduction.** In `lean/`, with the pinned package libraries and a new empty output directory on `LEAN_PATH`, create the subdirectory `MathProofs/PolyspacePoset/` under the output directory. Compile the following stems in order, preserving the module paths under that directory, with `lean -DwarningAsError=true -o`. Run `lean -DwarningAsError=true PolyspacePosetAudit.lean` and `LEAN_NUM_THREADS=1 leanchecker -v MathProofs.PolyspacePoset` in the same pinned environment.

~~~text
Words Insertion Cut Bijection Recurrence Scan Traversal Counter Stack
Exact Matching Work Outer Residual Price Rate Main
~~~

**Finite comparison.** I compared the compiled Lean evaluator with direct enumeration of all permutations on all 408 transitively closed orders with labels in topological order through size five, including zero. Each vertex was represented by its principal down-set ordered by inclusion. I passed the labels in reverse order. All counts agreed, totalling 6,390 extensions. The six-label example with comparisons generated by $0<1<2$, $0<4$ and $1<5$ gave 48 and the optional vector $[1,9,33,48]$ on core $\{0,1,2\}$. These tests used independently generated fixtures. No fetched test scripts or hooks were run.

**Paper.** Pages 1, 3 and 6 describe the base cases, the explicit charge bound and the scope of the Lean theorem. The LaTeX source now uses the installed Tectonic 0.17.0 with the cached v33 bundle. [Reproduction instructions](preprints/polyspace-poset-algorithms/README.md) fix the timestamp. Two clean builds in separate directories with untrusted mode enabled gave byte-identical six-page PDFs matching the committed file.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `5d7cdf094f83a90f54c403e48a9285317aacadf245d775b5e904b0d217d6b5a5` |
| `paper.pdf` | `02666f05e9be5fd2ce5209f4332b9683a505a0f7edfff9d957790b0b63791e20` |

## Earlier standalone certificates

| File | Named theorems | Scope |
| --- | ---: | --- |
| [PolyspaceLinearExtensions](research/reports/2026-11-29-polyspace-poset-algorithms/PolyspaceLinearExtensions.lean) | 5 | Two rational comparisons at $m/n=7/64$, the pair fixed point, factorial cancellation, Pascal’s identity and a tag split. |
| [RankedJumpOrders](research/reports/2026-11-29-polyspace-poset-algorithms/RankedJumpOrders.lean) | 2 | Quotient and remainder in a product block, and the count of permutations ending away from the tag. |
| [MarkedJumpStreaming](research/reports/2026-11-29-polyspace-poset-algorithms/MarkedJumpStreaming.lean) | 6 | Local factors, a powerset expansion, and four relation lemmas about strict positions, consecutive edges and acyclicity. |
| [AntichainVolumeCount](research/reports/2026-11-29-polyspace-poset-algorithms/AntichainVolumeCount.lean) | 4 | Pair charge, the two $2.478$ cutoffs and distribution over a signed width. |
| [PairedResidualVolume](research/reports/2026-11-29-polyspace-poset-algorithms/PairedResidualVolume.lean) | 3 | Signed area polynomial, two unit factors and two slope inequalities. |
| [NestedMatchingVolume](research/reports/2026-11-29-polyspace-poset-algorithms/NestedMatchingVolume.lean) | 2 | Weights on two and four labels, two second-matching factors and the sum of the four integer weights. |

The statements match their local uses in the reports. For the histogram, the thresholds apply at matching density $7/64$ and the tag split counts the two possible final-label classes. For the faster counter the area identity is algebraic, with a free parameter for the gate. Identifying that parameter with the strict endpoint comparison on every core order is a separate proof.

The last file checks that the four weights add to 20,000. It does not prove the five product inequalities for the final rate or bound a computation on $n$ labels. The additional ranking, sampling and marked-adjacency algorithms likewise have no end-to-end certificate here.

## Earlier independent checks

The earlier verification used a separate [standard-library checker](preprints/polyspace-poset-algorithms/checks.py) from the mathematical descriptions. It imports no draft code. These tests check the formulas on finite inputs and provide no asymptotic guarantee.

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
  let targets := [`AntichainVolumeCount, `MarkedJumpStreaming, `NestedMatchingVolume, `PairedResidualVolume, `PolyspaceLinearExtensions, `RankedJumpOrders]
  let mut seen : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut checked := 0
  let mut theorems := 0
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless targets.contains m do continue
    seen := seen.insert m
    checked := checked + 1
    if let .thmInfo _ := ci then theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "unexpected axiom {a} in {n}"
      used := used.insert a
  IO.println s!"{seen.size} modules, {checked} declarations, {theorems} theorem entries"
  IO.println s!"Axiom union {used.toList.mergeSort (fun a b => a.toString < b.toString)}"
  unless seen.size == 6 && theorems ≥ 22 do throwError "incomplete audit"
  IO.println "Disallowed axioms 0"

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
