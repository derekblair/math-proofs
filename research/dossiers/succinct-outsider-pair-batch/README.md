# Batched outsider-pair numerators for a succinct chain

December 8, 2026. Independent follow-up to [#351](https://github.com/derekblair/math-proofs/pull/351), whose authored files and branch are unchanged.

**Claim.** In the binary-encoded chain-plus-r-outsider model of #351, the number of extensions and all r(r−1) ordered outsider-pair numerators are computable in O(r³ 2^r) integer operations and O(r 2^r) integer slots for r≥1, excluding input reading and endpoint sorting. This matches the arithmetic bound for one compressed count, not its O(2^r) space bound. For r=0, count=1. No general-poset bound or measured speedup is claimed.

An instance gives the binary chain length n, a precedence relation on the outsiders via predecessor masks, and an inclusive allowed gap interval in [0,n] for each outsider. An extension of the chain-plus-outsider poset corresponds to a compatible total order of the outsiders and a nondecreasing assignment of those outsiders to allowed gaps. The same counting method gives zero for a contradictory instance.

## Proof

Split the n+1 gaps at all interval starts and just after all interval ends. There are O(r) nonempty blocks. For a block of L gaps, T sends weight at mask I to each I+y with y ready under the predecessor masks, available in that block, and absent from I. If an ordered in-block run contains d outsiders, it has c_d = binom(L+d−1,d) nondecreasing gap assignments. Therefore the block acts by U = Σ_{d=0}^r c_d T^d. Its transpose acts in the opposite direction.

Let f be the extension-count vector coming into a block and g the suffix-count vector after it, obtained by U and U* sweeps from the empty and full masks, respectively. Define F_a=T^a f, G_b=(T*)^b g. For an admissible edge inserting y, I→J=I+y, mark y in a full extension. If a outsiders in that block precede y and b follow it, the partial ordered runs and the outside-block choices factor as F_a(I)G_b(J). The gap assignments do **not** factor at the marked edge. Apply the single multiplier c_{a+b+1} to the full block run, including runs in which the prefix and suffix share y’s gap. Conversely every pair of partial runs and a weak gap assignment concatenates to an extension through this edge. Thus its exact multiplicity is

    W(I,J) = Σ_{a+b+1≤r} c_{a+b+1} F_a(I) G_b(J).

Each full extension inserts y once, so adding W(I,J) to all counters x<y with x∈I counts precisely those ordered pairs, with no overcount from multiple blocks.

Precompute H_a = Σ_{b=0}^{r−a−1} c_{a+b+1} G_b. For every edge use Σ_a F_a(I)H_a(J), which costs O(r) per edge; updating the pair counters costs O(r) per edge as well. There are at most r 2^r edges per block and T applications take O(r 2^r) operations; both the O(r) powers and dense triangular suffix sums therefore take O(r² 2^r) operations per block. Across O(r) blocks total arithmetic is O(r³ 2^r). Store the block-boundary vectors and only one block’s powered/weighted vectors at a time, generate edges on demand, and retain r² output counters. This uses O(r 2^r) integer slots. All nonnegative intermediates have O(r log(n+r+1)) bits: bound ordered runs by permutations of subsets, gap assignments by products of at most r factors ≤ n+r, and the number of aggregated terms by 2^{O(r log(r+1))}. The bit bound is separate from the integer-operation count.

## Replay and scope

    node research/dossiers/succinct-outsider-pair-batch/replay.cjs

Exact JavaScript BigInt. The independent literal comparator enumerates chain and outsider moves directly, not compressed mask powers. It matched all 10,660 ordered numerators on 900 seeded profiles (102 infeasible); four explicit edge cases and a length-10^30 fixture passed, including the 241-digit total and all 56 ordered pair numerators at probability 1/2. The replay implementation limits r to 18 for finite bit masks and memory; the mathematical bound is not limited to that value.

A separate reviewer provided independent written verification of the marked-edge proof. This draft's new executable packet still needs independent numerical review. No Lean, general-poset claim, timing comparison, merge request, or priority claim. The general sum-product forward/backward technique is established (see [Eisner, 2016](https://aclanthology.org/W16-5901/)); this applies it to the block binomial weights of #351. Chain/outsider cutoff queries are separate.
