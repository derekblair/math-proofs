# Verification of PR #176

**PARTIAL** for exact poset counting and minimum jumps. The draft proves supporting identities in Lean. **No Lean theorem connects either algorithm on an arbitrary labelled poset to its exact answer, bit time and polynomial space bound.** This gap applies even to the original $O^*(2.4889^n)$ claim.

[Paper](preprints/polyspace-poset-algorithms/paper.pdf) · [TeX](preprints/polyspace-poset-algorithms/paper.tex) · [Independent checks](preprints/polyspace-poset-algorithms/checks.py) · [Draft reports](research/reports/2026-11-29-polyspace-poset-algorithms/)

## Statement fidelity

For a poset on $n$ explicitly given, distinct labels, write $H_j$ for the number of linear extensions with exactly $j$ adjacent incomparable pairs. There is one empty extension with zero jumps. For nonempty inputs the number of jumps equals $n-1$ minus the number of adjacent comparable pairs (bumps). The [reference helper](research/reports/2026-11-29-polyspace-poset-algorithms/jump-hist-polyspace.py) indexes by bumps. Thus for $n>0$ the minimum is $n-1$ minus the **largest** occupied bump index. For example, with only $a<b$ on three labels, the jump histogram is $2z+z^2$.

| Written claim, in deterministic bit time and polynomial space | What still needs to be proved in Lean |
| --- | --- |
| [Base counter](research/reports/2026-11-29-polyspace-poset-algorithms/linear-extensions-polyspace.md) gives $\sum_j H_j$ in $O^*(2.4889^n)$. | Prove that cutting before the first right core label and deleting the optional extras is a bijection. Sum its insertion multiplicities over all midpoint ideals and prove that every extension occurs once. |
| [Jump histogram](research/reports/2026-11-29-polyspace-poset-algorithms/jump-hist-polyspace.md) gives all $H_j$ and hence $\min\{j:H_j>0\}$ in $O^*(2.4889^n)$. | Prove the tagged table invariant, exact loss of occupied bump gaps, endpoint join with the dual half and conversion to jumps. Derive the minimum from the histogram, including the empty input. |
| [Nested matching](research/reports/2026-11-29-polyspace-poset-algorithms/linear-extensions-nested-matching.md) improves plain counting to $O^*(2.47144^n)$. | Prove the signed singleton and pair expansion over core orders, the strict gate at a prefix transition, and exact recovery from the scaled path sum. Justify the four evaluators, their prices and the uniform bound. |

All three need a resource argument for the actual recursion. This includes the weighted sums over ideals at each level, computing child tables once per split, polynomial integer sizes and the live storage of a depth-first evaluation. The earlier $2.478$ and $2.4749$ counting bounds lead to the final draft result. None of these faster counting bounds transfers to the jump histogram.

## What the six certificates establish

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

## Verification inputs

I merged master `41d9053bd0b1a5dca540707d52b6e35f491cf440` into the existing PR branch at `19993e739d928890d8bd1603d136a6f1a82516f1`. The merge `1b0acf07f8eb3c3b10df4e6399a1cc39aba20881` preserves master’s complete Lean import list and catalogue byte for byte. The 28-file research directory has the same Git tree on the draft and the merge. All six Lean sources are standalone companions in that directory.

## Local results, 15 December 2026

* **Fresh build passed.** I exported the six sources from the merge into a new directory with empty output, using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package revisions matched the manifest. Only pinned package outputs and the new output directory were on the import path. Each source compiled separately with `lean -DwarningAsError=true -o`. One-core `leanchecker -v` replayed each new module against its imports.
* **Trust checks passed.** The six sources contain zero occurrences of `sorry`, `admit` or `native_decide`. The audit below used `Lean.collectAxioms` on all 81 declarations, including 47 theorem entries after elaboration. The only axioms used were `propext`, `Classical.choice` and `Quot.sound`. Of the 22 named theorems, `#print axioms` reported all three for 14, only `propext` and `Quot.sound` for four, only `propext` for one, and no axioms for three.
* **Paper reproduced.** Two independent plain pdfTeX builds in separate directories with shell escape disabled gave byte-identical six-page PDFs. I compared both outputs with the committed file and inspected all six pages. [Build instructions](preprints/polyspace-poset-algorithms/README.md) use only the TeX source.
* The build, replay, independent checks and PDF runs used the exclusive Dominic Lean build lock. The lowest recorded free space on the root filesystem was 118,084,255,744 bytes.

| File | SHA-256 |
| --- | --- |
| `paper.tex` | `0d1670d981ccaee3e241ad1bda9e4c907b076d2f2499a072556f6966f0b5d549` |
| `paper.pdf` | `163d7d5243fd3ed98e43dfd2189bb230ff053b02a5f381640068298ea8d950e3` |

## Independent finite checks

I wrote a separate [standard-library checker](preprints/polyspace-poset-algorithms/checks.py) from the mathematical descriptions. It imports no draft code. These tests check the formulas on finite inputs and provide no asymptotic guarantee.

* The slot recurrence and outer join agreed with direct permutation histograms on all 408 transitively closed orders with labels in topological order on zero through five vertices. I also compared 375 full tagged tables on a four-label chain with three optional labels, varying their predecessor prefixes and tag.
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
