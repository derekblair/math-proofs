# Three incomparable anchors: 1/3–2/3 through order thirty

**Computer-assisted bound.** Let a finite poset on at most 30 elements have three pairwise incomparable anchors such that deleting them from the undirected Hasse graph leaves components of size at most three. It has a pair whose relative order occurs with probability in [1/3, 2/3] in a uniform linear extension. The [lower-order report](../integrity-six-three-antichain-low/) and the known order-14 census cover the sizes through 20. This report completes 21–30 for the same anchor shape. It does not cover larger orders in this shape, other integrity-six splits, or the unrestricted conjecture.

Normalize the anchor labels by the total strict two-thirds majority order of a hypothetical counterexample and use the exact 558-type pair-signature universe and hereditary gluing of the lower-order reports. All retained candidate families are checked by the six integer chamber polynomials: the retained anchor direction is impossible, an actual balanced pair is found, or a hereditary very-good-pair certificate applies. The use of a floating number is limited to choosing the order of trial local pairs; no decision uses it. No successful check in the credited streams needed a cross-component pair probe.

## Coverage and checkpoint audit

The released input identifiers are the SHA-256 checks in the lower-order replay. All credited drivers used the same `major0` and `signature0` bytes. The following streams together cover the type-root range. Ordinals are local to each stream and must not be added as though they were disjoint exact profile counts.

| Stream | Final checked state |
|---|---|
| Raw type-0 and type-1 second ID below 34 | The raw DFS reached ordinal 109,000,000 at path `1 34 49 174 300 382 510`. The first 71,000,000 nodes and continuation used identical traversal, with the latter test skipping the already-certified ordinal prefix only. All root-0 and root-1 second-ID-below-34 subtrees precede the displayed node. The raw bound 33 includes the target 21–30; files above 30, if any, are not claimed. |
| Original envelope roots [1,25), omitting the already-covered root-1 second IDs below 34 | Uncapped terminal ordinal 1,807,262,059. |
| New floor roots [25,34) | Uncapped terminal ordinal 392,428,363. |
| New floor roots [34,50) | Uncapped terminal ordinal 420,714,890. |
| New floor roots [50,558) | Uncapped terminal ordinal 593,233,707. |

The envelope and later floor drivers intentionally sweep root 1 from second ID 34, not after it. The old raw stream overlaps that boundary and leaves no gap. Increasing type IDs and the root filter permit an uncovered upper suffix to be split without changing the already counted orders of the selected roots. The floor guard is used only below the target size. First it sums all currently allowed candidate weights. Then it greedily groups future type vertices into independent classes in the pair-compatibility graph. A feasible extension is a clique, so it can select at most one vertex per class; the sum of class maxima is a valid upper bound on attainable added order. A valid future assignment is never discarded by either guard.

The stable-pair envelope requires exact equality on the common side against all future candidates and that every allowed extra neighbor on the asymmetric side can join its required chain. Previously chosen vertex relations cannot change when a later component is added: any new path through it between anchors would force an existing comparison between those shared anchors, absent here. The criterion is sufficient, never assumed necessary. The independent audit checked those conditions, verified the old raw seam and the distinct floor streams, and compared resume parameter changes against the invariant root bounds. Linux exit status, terminal flags, and count lines are retained in [evidence.txt](evidence.txt); final counters for resumed streams are suffix-only, while their reported ordinals are absolute within that stream.

## Reproduction and limits

`bash replay-high.sh` copies the earlier verified generators and common C++ sources into a scratch directory, regenerates the hashed input files, then runs all five streams uninterrupted. The raw cutoff is intentional and must exhibit the recorded path; every other stream must exit uncapped at the recorded terminal. This is a large CPU replay. The actual credited run consists of the archived exact contiguous intervals, not a second full uninterrupted replay. Source compilation, independent checkpoint audit, and exact terminal receipts are included; computations and the graph reduction are not formalized end to end in Lean. No priority claim.
