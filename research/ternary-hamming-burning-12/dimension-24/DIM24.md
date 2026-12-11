# The ternary Hamming burning number in dimension 24

**The burning number is 18.** The lower bound is an exact computer-assisted result, independently replayed from the certificate. It is not a Lean proof. The published [HB13 catalogue](https://ideosphere.ai/papers/hamming-burn) ends at dimension 22; no priority claim is made.

Write (H(24,3)={0,1,2}^{24}), with Hamming distance. A burning schedule of length (t) covers it by a ball of radius (t-i) at each step (i=1,…,t). Conversely, such a cover gives a burning schedule: if a proposed center is already burned at its designated step, choose an unburned vertex instead; the earlier fire that reached the proposed center also covers all vertices that it would have covered by time (t). If no unburned vertex remains, the schedule is already complete.

The constant words (0^{24},1^{24},2^{24}) with radii (17,16,15) give the upper bound 18. Missing them all would force at most (6,7,8) appearances of the respective symbols, a sum below 24.

## Reducing a hypothetical length-17 cover

Apply arbitrary independent alphabet permutations in each coordinate, then permute coordinates. The first three centers have the five column types (000,001,010,011,012). Their nonnegative multiplicities sum to 24, giving 20,475 cases. A word misses the first three balls of radii (16,15,14) precisely when it has at most (7,8,9) matches with the respective centers. The verifier counts this set by summing across a capped three-index array, adding the three possible letters in each column. If the residual has more than 70,840,520,254 words, the 14 remaining balls cannot cover it: the latter number is the sum of the sizes of balls of radii (13,12,…,0), allowing overlap.

Each other case is assigned a nonempty subset (S) of its residual. On the ordinary coordinate blocks (any blocks not marked as joint), the certificate fixes the tested word's three symbol counts. In a joint block, it instead permits all small-block words satisfying the remaining three match caps, obtained by subtracting the fixed contributions of the ordinary blocks. This makes (S) a Cartesian product of the ordinary blocks' word sets and, when used, one joint block's word set. The three initial radii are therefore excluded on all of (S).

## Counting how much a later ball can cover

For each possible center histogram on each ordinary block, enumerate all 3-by-3 tables with prescribed tested-word column sums and center-symbol row sums. Weight a table by the product of multinomials over its rows, placing letters on the given center's positions. The diagonal sum is the match count. A joint block has at most eight positions. Test its residual words directly against one canonical center for each histogram tuple over its original column types. The tested set is invariant under permutations within these types, so this exhausts its match distributions.

For a fixed choice of local distributions, convolution gives the full match distribution because (S) is a Cartesian product. A radius-(r) ball covers exactly the tail starting at (24-r). Certificates use one of two bounds:

* **Exact:** maximize each tail independently over the bank of convolutions. This allows the centers for different radii to be different.
* **Envelope:** maximize each tail on each block independently. These maxima give a nonincreasing tail sequence with the same total mass as the block; successive differences give a dominating distribution. Convolve the dominating distributions. Stochastic dominance of sums follows by replacing one independent block at a time, averaging its tail bound over the independent sum of the others.

Either mode bounds the combined capacity on (S) by the sum of the tails at match thresholds 11 through 24. The certificate requires this bound to be strictly below (|S|). No conclusion requires trusting the witness search, a runtime cap, or a floating-point approximation. In the independent replay, every count is a nonnegative integer and all intermediate arithmetic fits below (14cdot3^{24}<2^{53}). The replay passed all 20,475 profiles: 4,681 by total volume alone, 2,585 by ordinary envelopes, 11,757 by exact ordinary products, and 1,452 by mixed products. It requires a row for every non-volume case and rejects extra or duplicate rows.

## Reproduce

Run `sh REPLAY24.sh` with Node.js, gzip, and sha256sum. This checks the compressed source and the exact decoded TSV, then executes the independent verifier. H24-COLD-REPLAY.log records a clean run with only the verifier and certificate; the search implementation is not needed for verification.
