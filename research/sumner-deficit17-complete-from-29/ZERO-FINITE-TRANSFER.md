# Transferring the deficit-17 pure-outward certificates below order 33

Write d=n−17. At zero inward excess the hub p has d incoming singleton leaves and 16 outgoing vertices, one reserved singleton plus a signed forest of spend fifteen. The exact host-63 stable proof divides 1,091,711,076 raw rooted words into 1,077,801,595 direct centered/positive-arm passes, 13,896,945 grouped adaptive passes, and 12,536 literal passes. This note uses the stable group evidence at its pinned source, and derives the smaller host certificates explicitly.

## All direct words transfer through order 30

The original centered and directed outward arm pass criteria on the right depend only on the outward forest, the selected path and its right width. An off-path inward branch of order b at depth i≥1 must have b+i≤15, because the branch and all i path vertices are disjoint from the reserved outward singleton. Under the verified universal cap U_b=2b−2 for b≥2, its cost U_b−b+ceil(i/2) is at most thirteen. For b=1 the zero surplus certainly also fits. With d≥13, all such remote left jobs can be placed before the p-inleaves. Using the original left queue, the width 2N_L−1 suffices for the left compatible size N_L. The right lane uses the original unchanged width. Thus every old conservative direct pass holds at actual hosts 57, 59 and 61.

## Every stable grouped certificate transfers through order 30

For every word missing the original direct test, take any outward-side node v lying on a directed path from p. The total mass M of its negatively attached children is at most ten. To prove this, suppose M≥11 and choose the positive path of depth i to v as a trial arm in the original direct test. Those M vertices are excluded from the right jobs, together with the i path vertices. Thus the right has at most 15−11−1=3 vertices besides the reserved p-outleaf. Every right job has order at most three, with surplus at most one. A positive-offset job leaves at least the reserve singleton's seat available, because the reserve has offset zero and is scheduled after the positive jobs. Its prefix requirement is at most 2(N_R−1)+2. A job of nonpositive offset satisfies the right inequality immediately. The arm therefore passes, contradicting membership in the original conservative misses.

Every non-p node chosen by the pinned grouped scout is such a positive reachable node; the other grouped selections are incoming p-leaves. Its negative aggregate is represented by one left job of order M and surplus at most max(0,M−2). The anchored group and refined group controls use widths h≤5 and h≤6 respectively. Use δ_v−δ_p≤2r+1 from the audited positive finite proof, where r=h−2−ℓ and ℓ is the number of p-inleaves among the other positions. The original exterior p job has order m=16−ℓ=18−h+r. The left jobs use the increasing prefix bound 2P+t−1, sorted by decreasing offset, with tied remote jobs before p. Deleting k leaves from the p job and shrinking the left width by 2k preserves the certificate whenever every preceding job has t_v−t_p≤2m−2k. For M≥2 this follows from M+h≤19−k, using t_v−t_p≤2(M−2)+2r+1 and integral orders. For M=1, use zero surplus, which is smaller than the bound with M replaced by two. Since M≤10 and h≤6, this applies for k=1,2,3. Right jobs and the central block are identical to the stable certificate. The same width split works across all patterns at each smaller host.

## The small literal check

The stable remainder contains only 12,536 signed words. The original shape labels exclude the reserve vertex. For the 2,697 in 4+11, any off-core left job has order at most ten. For the 285 in 5+10 and 230 in 6+9, it has order at most nine. Every literal has a stable anchored core of width at most seven. The same job inequality proves 5+10 and 6+9 through order 30. It also proves 4+11 through order 31, but order 30 can require a literal check. The largest residual is the 9,324 sole-order-15 words. Independently regenerate their exact profiles, expand the hidden signed children up to mass eight, and replay these 9,324 plus all 2,697 of 4+11 at the actual smaller hosts. An actual host-57 pass automatically lifts to host 59 and 61 by inserting one or two indistinguishable p-inleaves into the left queue at unchanged offset, increasing its width by two for each insertion. Exact results will appear below.

[Stable grouped and literal archive](https://github.com/derekblair/math-proofs/tree/d69fa8636d697f8ac7052eac9fee4d2c34e565db/research/sumner-deficit17-stable-zero-excess). [Audited positive finite transfer](https://github.com/derekblair/math-proofs/tree/252c8730f06128292c49316e5a1fb4c426b2d0c3/research/sumner-deficit17-positive-finite).


## Exact host-57 result and the full bridge from order 30

The selected groups were regenerated from the pinned baseline source. It reproduced 49,253 total direct-miss groups and every signed forest count. The two ledger shapes contain 9,664 groups of weight 2,106,108 for the sole branch and 2,464 groups of weight 4,330,010 for 4+11. The archived grouped tests independently recovered the exact stable literal remainders: 196 groups of total weight 9,324 and 45 groups of total weight 2,697, respectively. The signed expansion verified the exact individual group weights, unique signed rooted words and the order-30 marked center. Actual host-57 replay finished with zero open.

| Shape | Literal words | Widths 3, 4, 5, 6, 7 | Exact comparisons |
| --- | ---: | --- | ---: |
| Sole order 15 | 9,324 | 2,231 / 4,078 / 1,245 / 1,487 / 283 | 582,604 |
| 4+11 | 2,697 | 1,490 / 99 / 644 / 193 / 271 | 399,121 |
| Total | 12,021 | | 981,725 |

The 515 other literal words transfer by the written inequality. All pure-outward words therefore embed at orders 30, 31 and 32. Join the [already audited high order-16 row at n≥30](https://github.com/derekblair/math-proofs/blob/997dcecbebe357ce7e42a6f2bb39b1f80106cf94/research/sumner-order16-host31-independent/HIGH-ROW.md), the [complete positive low-excess finite roster](https://github.com/derekblair/math-proofs/tree/252c8730f06128292c49316e5a1fb4c426b2d0c3/research/sumner-deficit17-positive-five-down), centered partitions and p-preserving predecessors, and the separate order-30 incoming proof in `INCOMING-30.md`. The joined finite census is 29,261,249,530 reversal classes at order 30, 29,261,249,763 at order 31, and 29,261,249,797 at order 32. The already verified stable statement supplies all larger orders.

To cold replay the exact literals, extract the pinned stable zero-excess source. Regenerate GROUPS.ndjson, REFINE-ALL.ndjson and LITERALS.ndjson with its existing replay script, or run just the three entrypoints from that script. Run `node zero-finite-literals.js literal63.js LITERALS.ndjson 30`. This source reindexes each graph by removing only its three incoming p-leaves and checks all finite witnesses in the actual host, with the signed root form and unique exact roster validated independently. Orders 29, 31 and 32 are also accepted by the wrapper when needed. Its inputs are from the existing capsule and contain 12,536 exact stable literal words. [Pinned source capsule](https://github.com/derekblair/math-proofs/tree/d69fa8636d697f8ac7052eac9fee4d2c34e565db/research/sumner-deficit17-stable-zero-excess).

## Exact host-55 result and the full bridge from order 29

Ordinary directed arms at d=12 now have only one possible left overflow, b=14 at depth one. Its component and its attachment consume all fifteen outward excess vertices. The tree thus has one reserved outgoing singleton and the branch p→v←root(B14). The extended last-three argument applies with a=12, b=14 and U_14=26=a+b. All old conservative direct words are therefore covered at order 29.

For the grouped part the deletion criterion becomes M+h≤15. Only M=10 at h=6 could fail it. For such a negative aggregate, its anchor v must be at depth one, and all four remaining extras must form a single outward size-four job either at p or at v. Otherwise at most three nonreserve right vertices remain, or the four vertices divide into jobs of size at most three and at most one surplus-one job. The old right test then succeeds with its reserve slack. Hence the only possible exception profiles are shape 15 with one positive child of order four at the branch root, or shape 4+11 with no positive child at its order-11 root. The pinned rooted profile generator recovers exactly 64 initial misses with a mass-ten root. All pass the actual host-55 strengthened groups check at width four, using four model comparisons each and accounting for 3,194,280 raw rooted weights. The reproducible runner is `node zero-host55-groups.js path/to/extracted-stable-source`. It verifies the stable solver, group roster, and capacity source hashes before loading them.

The 230 stable 6+9 literals have b≤8, so the transfer inequality suffices through width seven. Independently regenerated exact stable signed groups supply the remaining 12,306 literal words. The actual host-55 replay results are as follows.

| Shape | Literal words | Widths 3, 4, 5, 6, 7 | Exact comparisons |
| --- | ---: | --- | ---: |
| Sole order 15 | 9,324 | 2,231 / 4,078 / 1,245 / 1,487 / 283 | 582,604 |
| 4+11 | 2,697 | 1,490 / 99 / 644 / 193 / 271 | 399,121 |
| 5+10 | 285 | 0 / 34 / 217 / 10 / 24 | 37,137 |
| Total | 12,306 | | 1,018,862 |

All passed with zero unresolved. The host-55 run is independent of its host-57 counterpart even though the shared shape receipts coincide. Use `node zero-finite-literals.js literal63.js LITERALS.ndjson 29` to reproduce. All direct, grouped and literal cases therefore pass at order 29. The accompanying `INCOMING-29.md` joins the positive, high and structural sectors, retaining every marked center before correction. The exact census is **29,261,247,988** at order 29. Together with the already joined orders and stable proof, this yields the complete scoped deficit-17 theorem from order 29.
