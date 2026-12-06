# Adaptive gap in an ideal, rotating two-coordinate refresh model

This is a synthetic information-theoretic design check for refresh accounting. It concerns neither a KEM nor access to a real device. There is no implementation attack, practical security recommendation, post-quantum performance claim, or priority claim.

Consider a uniformly random binary secret (S,T). Two hypothetical holders have additive shares at times 0,1,2,3. The first coordinate is independently refreshed between times 1 and 2; the second is independently refreshed between 0 and 1 and again between 2 and 3. Every mask segment uses a fresh uniform bit; the second holder always has the bitwise sum of the same secret and the first holder mask. Exactly four scoped views may return one Boolean result each: second holder at time 0, first at time 1, second at time 2, first at time 3. Each local function can inspect only the two bits of its designated view. No observer sees actual refresh inputs, full storage, private communication, secret-dependent metadata, or a target system.

**Result.** Optimal whole-secret guessing probability is 5/8 with adaptive local functions, even in chronological order, and 1/2 with nonadaptive functions fixed before any results. This example shows why static per-coordinate analysis and a simple cut-rank upper bound need not determine the effective multi-epoch security budget. In r independent copies with trial-scoped local functions and no cross-copy raw-view access, the exact probabilities are (5/8)^r and (1/2)^r even if adaptive queries interleave the copies. This is an exponential gap in the specified product model, not a result about unrestricted joint queries across copies.

## Eight-world reduction

Let U,V be the first-coordinate masks before/after its refresh, and A,B,C the second-coordinate masks in its three successive segments, jointly independent of S,T. The chronological views are
```
(U xor S, A xor T),  (U,B),  (V xor S,B xor T),  (V,C).
```
Change independent coordinates to R=U xor S, Q=V, X=S, Y=B, Z=B xor T, D=A xor T, and C. This is an invertible change of seven uniform independent bits. The views become
```
(R,D),  (X xor R,Y),  (X xor Q,Z),  (Q,C),
```
and the target is (X,Y xor Z). Grant R,Q,C,D for an upper bound: the first and last response could then be simulated whether their functions are fixed or adaptive, leaving one Boolean function of (X,Y) and one of (X,Z) up to known row flips. Grants are independent of the target. We can condition on the grants for adaptive bounds and may allow either remaining query order; exchange Y and Z for symmetry.

## Exact adaptive probability

For the first Boolean truth table on (X,Y), it is enough to consider constant, balanced, and singleton/complement forms, up to its output complement. With a constant query, one remaining bit can correctly label at most four of eight equally likely worlds. If balanced and it reveals the X row, Y remains free, so parity remains unpredictable even after the second query. If it selects one entry per row, each first-answer branch fixes Y as a function of X and contains four different target values; one bit resolves at most two per branch.

In the singleton case, one answer fixes X,Y and leaves two worlds, both resolvable. The complement branch contains one complete row and one remaining point in the other row of (X,Y). In each second-answer bin, any target from the sparse row appears at most once. In the full row a target can appear twice only if the second Boolean function is constant in Z on that row; both Z values then belong to only one bin. Thus one bin has at most two correct worlds and the other at most one. At most five are correct in total.

This optimum is attainable in chronological order. The first view returns R. The second checks the singleton (X=0,Y=0), with X computed locally from the known row flip. In the singleton branch the third returns Z, identifying the parity. In the other branch it returns X xor Q and the fourth returns Q. Then X is identified; the optimal guess is correct in two of four full-row worlds and in one of two sparse-row worlds. The last view can also always return Q in the singleton branch; it provides no additional information in that branch.

## Exact nonadaptive probability

Grant R,Q at decoding, so the fixed first and second tables have a uniformly random relative row flip R xor Q when expressed using X. Mark each row of each table as split (bijective in its second bit) or constant. For a fixed row X, if both tables split, each of the four message bins has one world. If exactly one splits, two bins each contain one world per parity. If neither splits, one bin contains two worlds per parity. Because the target includes X, the best success count in a bin is the maximum over its two row contributions, not their sum.

If either table splits both rows, every bin contributes at most one. If either splits zero rows and the other at most one, the sum of each row's own contribution is at most four (and combining rows cannot increase it). The remaining case has exactly one split row per table. When aligned, one row occupies all four bins with one world per bin and the constant row raises one bin to two, yielding five. When misaligned, a horizontal pair of bins and a vertical pair meet once, giving three bins with one each. Uniform relative flip averages these values to four. This upper bound is attained by revealing one complete secret coordinate across a pair of views supported by the same mask segment, and guessing the other bit.

## Scoped repetitions and what the gap rules out

For r independent copies, after any fixed transcript the surviving worlds are a Cartesian product of copy-local worlds. A query in a copy splits only that factor. At a terminal transcript, successful world counts maximize independently over each copy's guessed secret. Induction on the total remaining query budget now gives multiplicativity: for a query in copy i the sum of the two continuation masses is at most its local optimal mass times the product of the other unchanged masses. Sequential optimal choices in each scope attain equality, and can also be interleaved chronologically by time. For fixed nonadaptive functions the same product law follows directly from independence.

Here coordinate routing can learn at most one coordinate: for the first coordinate its only eligible pairs are (A1,B0) and (A3,B2); for the second only (A1,B2), which intersects both choices. A rule that chooses one matching edge per learned coordinate therefore gives only 1/2. Even the simplest vertex-or-coordinate cut bound does not decide the optimum: a cut covering those three edges meets each either by one of its two endpoint views or by its coordinate color. The minimum cover cost is two because no single endpoint or color meets all three and both colors suffice. This only upper-bounds the two-bit secret by two bits. The exact result is strictly between the routing and cut predictions.

The paper proof was independently audited. A separate synthetic replay checks the 128 raw worlds with all Boolean truth tables, arbitrary or chronological response order, and fixed nonadaptive choices. Counts are 80/128, 80/128 and 64/128 respectively. The Lean companion kernel-checks the normalized finite truth-table optima; the modeling reduction and repeated-product argument are separate paper proofs. For related but stronger models see [equivocal secret sharing](https://doi.org/10.4230/LIPIcs.ITC.2022.3) and [continual leakage via matrix refreshing](https://arxiv.org/abs/2611.04876). No conclusion about their implementations, generic key recovery, or standardized encryption follows.

A separate [prime-field multipartite simulator bound](refresh-multipartite-simulator.md) gives total-variation privacy for ideal fixed-segment additive refresh with bounded adaptive local views. It does not describe or validate a real cryptographic implementation.

- [Chi-square transcript bound and chronological composition](refresh-chi-square-composition.md): no discarded bad-leaf term; for fully independent fresh stages with current-only reads, the per-stage second moments multiply. The theorem concerns ideal shares and pathwise budgets, not a cryptosystem.

- [Shannon leakage versus guessing](refresh-ideal-shannon.md): the ideal one-step Shannon bound is quadratic in the pad bias, but guessing amplification can be linear in the same model. Exact independent replay and Lean scalar aggregation included. No change to standardized encryption.

- [Exact noisy quantum parity readout](pq-quantum-parity-refresh.md): an ideal independent-epoch model reduces exactly to binary product state testing. Pure and commuting erasure readouts with the same single-epoch trace distance accumulate differently. Exact replay and scalar Lean accompany the written operator argument; no operational cryptography claim.
