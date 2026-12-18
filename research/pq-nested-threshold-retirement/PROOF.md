# Optimal receipt selection for nested-threshold cryptographic retirement

**Result.** In the stated classical evidence model, one can compute a minimum-cost safe erasure certificate for any read-once tree of threshold custody groups, with arbitrary nonnegative receipt costs and unavailable or previously archived leaf positions. The optimization is exact and polynomial in the explicit number of leaf positions. This extends the flat count model; it does not introduce a new KEM or make physical erasure remotely provable.

## Custody and evidence model

Each key epoch has a custody tree. A k-of-r internal node is recoverable exactly when at least k of its r children are recoverable; each leaf is a distinct share position with one field word. Compose [Shamir threshold sharing](https://doi.org/10.1145/359168.359176) at each internal node, using independent fresh sharing randomness conditional on the input at that node. In an unauthorized child subtree, its transcript is independent of the input share, by induction. Authorized child subtrees expose at most their input shares and independent conditional transcripts. The parent privacy/reconstruction rule therefore is exactly its threshold rule. This is existing secret-sharing machinery; the result below is the optimization of evidence for retirement.

For the fixed epoch, conservatively treat every unreceipted leaf as potentially retained or recoverable later. The input specifies eligible, distinct leaf receipts and their costs. If a leaf's value was already archived, or it cannot presently certify erasure, treat that leaf as ineligible. Up to b of the submitted authenticated receipts may falsely attest to deletion, in any positions. Other submitted receipts are assumed to reflect actual irreversible deletion; the signature authenticates the evidence, not physical deletion. Budget b counts falsely certified **leaf positions**, not an unrestricted number of leaves behind one compromised credential. The tree must have no repeated leaf positions, no shared undeleted recovery seed that bypasses the tree, and no rollback. The guarantee concerns the custody shares for the fixed epoch and does not recover confidentiality after plaintext or a reconstructing old share set was previously exposed.

A certificate is safe exactly when the key cannot be reconstructed even after any b submitted leaf receipts are treated as false and those leaves restored as retained. This treats false evidence as a defensive fault model, not a live-endpoint attack test.

## Recurrence for one receipt set

For a fixed set of signed receipts, let d(v) be the minimum number of false receipts needed to make the subtree at v recoverable. At an unreceipted leaf d=0, at a receipted leaf d=1. For a k-of-r gate the optimum is the sum of the k smallest child deficits. A recovering witness must recover at least k children; on disjoint subtrees the costs add, and choosing the k cheapest witnesses is sufficient. Thus a certificate at the root is safe iff d(root)≥b+1. This lower bound includes receipts that can be false and leaves forced to stay; treating fewer receipts as false cannot hurt safety.

## Exact minimum-cost optimization

Put D=b+1. For each subtree store the minimum receipt cost to guarantee deficit at least d for every integer d from zero to D. Impossible profile entries cost infinity. At an eligible leaf, entries zero and one cost zero and the stated receipt cost; an ineligible leaf can achieve only zero. All entries above one are impossible. Deficits may be capped at D without changing whether a sum of any fixed number attains a target at most D.

For child deficiencies x_1,...,x_r, the sum of the k smallest is exactly
```
max over integer z between 0 and D:
    sum_i min(z,x_i) - (r-k)z
```
when all x_i are already capped at D. For any z the k smallest contributions are at most their sum and the other r-k at most z. Equality holds at the kth smallest child value.

For each z=1,...,D, perform a costed sum DP across the children. Child i can promise a capped contribution j between 0 and z at its profile cost for promising deficit at least j. The DP stores the cheapest choice at each total promised contribution. A total Q supports parent deficits up to min(D,Q−(r−k)z). Keep the minimum across all z. Zero deficit needs no receipts. Sufficiency follows because child promises imply the input inequality for the chosen z. For necessity, take any feasible receipt set and choose z as the kth smallest of its capped deficits: then the DP includes its choices and pays no more. Choices can be reconstructed by retaining predecessors. This is ordinary integer dynamic programming on a tree, not a cryptographic implementation.

For a gate of fanout r, each z uses O(r²z²) simple cost comparisons and additions and at most O(r z) cost cells apart from child profiles and optional predecessors. The bounded updates over parent deficits keep the overall arithmetic operation count O(r²D³) per gate. If D exceeds the number of leaves, no safe certificate exists. Thus the optimization is polynomial in explicitly listed positions and arithmetic costs have polynomial bit size. It also handles a read-once threshold tree of any depth, not only two levels.

## Closed form and a matched example

For r equal groups each containing m leaves with local threshold s and outer threshold t, suppose unit costs and every leaf is eligible. If u<t groups are left locally recoverable before restoration, let n=r−u and h=t−u. Each of the other n groups costs m−s+d_i receipts to attain a positive local deficit d_i≤s. Define M=max(h,b+1). The least possible sum of all positive deficits is
```
M + (n-h) ceil(M/h),
```
provided ceil(M/h)≤s. The h smallest deficits need sum at least M, so the hth is at least ceil(M/h), as are the remaining n-h. The balanced first h, followed by that ceiling for all other groups, attain equality. Add n(m−s), then minimize over u=0,...,t−1. A group that remains recoverable need not give a receipt, because additional receipts that leave its deficit at zero do not improve the guarantee.

In a **synthetic 24-position fixture** with six groups of four, local 2-of-4 and outer 3-of-6, any minimal valid read takes six positions (two from each of three groups). Twelve positions can nevertheless be unauthorized (all positions from two groups, one each from the other four). A single uniform identity threshold cannot both permit those six-position reads and hide the key from all such twelve-position sets. This is a matched named-access comparison, not protection against every size-twelve disclosure. With three potentially false leaf receipts, the exact optimum is 20: get all four receipts in five groups and leave one group recoverable. Three false reports can restore at most one of the five retired groups. Requiring all six groups to become locally unrecoverable before restoring false receipts costs at least 22. If only four of the six groups can provide any receipts, no safe certificate exists under that fault budget.

Run `python verify.py`. Controls include 2,400 weighted count cases, 150 literal receipt/false-position mask tests, 3,780 symmetric formula checks, 300 arbitrary depth tree truth-table cases, and exact share distributions for all 64 coalitions in a small field fixture. These are exact checks of the stated model, not Lean, physical-deletion validation, a deployed system, or stronger native encryption. Any PQ delivery layer can continue to use unchanged [ML-KEM](https://csrc.nist.gov/pubs/fips/203/final); quantum hardness of the KEM, endpoint protection, and operational proof of deletion are separate questions.
