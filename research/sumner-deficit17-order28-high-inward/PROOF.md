# All exceptional inward partitions at deficit 17 and order 28

Mark p with eleven inward branches and one reserved outward leaf. The combined excess is fifteen. Using all verified U_b=2b−2 for b=2 through 15 and U_1=1, 669 allowable inward size partitions with maximum branch order fifteen remain. The centered left queue fails only the five in the arithmetic control. All five now have direct proofs at actual host 53. The remaining lone B16 high row also has a direct proof using the independently verified 31-seat cap. This exhausts the high-inward obstacles at order 28. It is separate from the pure-outward and structural threshold work.

## Five smaller high partitions

For each row write b for the largest inward branch and a for the total number of outward vertices. Any a correctly directed p-out seats suffice for these small outward jobs. In the largest case a=4, the only job of size at least three has order three and cap at most four, so put it first. The others are singletons. A sufficient p has at least U_b incoming and at least a outgoing seats. Otherwise the vertices with indegree at least U_b each have outdegree at most a−1. By their internal average outdegree their number is at most 2a−1. Delete them and work in the remaining N-vertex tournament with maximum indegree m≤U_b−1. If a center has indegree m, at most K=floor((Nm−N(N−1)/2)/(m−b+2)) of its in-neighbors have indegree at most b−2. Exclude them, trim k distinct original nonroot leaves and embed the reduced B in the remaining safe predecessor set. Greedy reinsertion works because each image of a parent has at least b−1 predecessors and sufficient successors. The hub cannot be one of the predecessors of a rootward job placed in the p-in-neighborhood. Counting the remaining unused in- and out-seats supplies the rest.

| e | Inward branches of size ≥2 | Outward order a | Small repair |
| ---:| --- | ---: | --- |
| 12 | 13 | 4 | N=46 or 47, m=23; exclude at most one. Delete one leaf, use U_12=22. |
| 13 | 14 | 3 | N=48 through 51, m=24 or 25; delete at most three, using caps 24, 22, 20. If B has at most three leaves it fits directly. |
| 14 | 2+14 | 2 | N=50 or 51, m=25; exclude at most one. Delete one, use U_13=24. |
| 14 | 15 | 2 | N=50 through 53, m=25 through 27. Delete at most five. Four-leaf branches fit directly if m≥26, otherwise at most three deletions suffice. For five leaves, the only row needing five deletions can use four and the verified 19-seat, order-11 cap. |
| 15 | 2+15 | 1 | N=52 or 53, m=26 or 27; delete at most three, using caps 28, 26, 24, 22 as appropriate. For at most three leaves use the direct cap. |

Here and below the Dross–Havet bound for fixed leaf count ℓ may be taken with floor, as the proof of Theorem 4 uses the integer n+ℓ−1+γ with γ≤floor((n+ℓ)/2−1). In particular order 15 with four leaves has cap26. All arithmetic rows and required incoming margins are checked in `arithmetic.js`.

## Order-16 branch and a protected low block

The remaining high row has only B16 and ten ordinary incoming leaves at p, and one outgoing leaf. If a nonsink has at least 31 in-neighbors, use the verified U_16. Otherwise delete the possible sink. Now N=52 or 53 and 26≤m≤30. Let the low vertices be those of indegree at most fourteen. Keep the last r positions of a median order of the low set and exclude its initial K−r vertices. Any retained low vertex has at least floor(K/2)−r+1 predecessors within the excluded prefix. Indeed its prior interval feedback gives at least ceil(i/2) predecessors at position i, and at most i−(K−r) of them lie in the retained block. Thus the minimum occurs at the block end. To protect k unused predecessors choose r=max(0,floor(K/2)+1−k). Any included low has the necessary k unused predecessors even after embedding the reduced branch; every non-low has them by the previous degree argument. The number excluded is nondecreasing in K, so the upper bound on K suffices for computing guaranteed seats.

Use direct Dross–Havet caps 28 or 29 at ℓ=4 or 5 whenever available, and the ordinary path/three-leaf bounds for ℓ≤3. In each remaining case delete k=min(ℓ−1,7) nonroot leaves. For ℓ=4,5,6 the paired verified capacities are respectively order 13 in 22 seats (≤4 leaves), order 12 in 20 (≤5), and order 11 in 19 (≤6). For ℓ=7 use the universal order-10 cap18. For ℓ≥8 use the universal order-nine cap16. The exact protected-seat table certifies every working (N,m). Greedy reinsertion and the original root arc are preserved. At most sixteen of the m≥26 predecessors of p were used, leaving ten for its incoming singletons. The working minimum outdegree is at least 21, enough for the outgoing singleton after at most seven leaf extensions. This proves the high order-16 row at order28 without using an external order-16/30 claim.

## Independent small-capacity receipts

The n=13, leaf≤4, host22 cap leaves 28,048 exact words after the weighted mask scan of the four-leaf row. Of these, 5,592 pass spines and 22,456 pass exact adaptive checks through width six, in 72,058 comparisons, zero unresolved. At n=12, leaf≤5, host20, the four- and five-leaf rows leave 33,977 words. Of these, 5,069 pass spines and 28,907 pass through width six, in 103,967 comparisons. The sole width-seven word passes 1,343 exact checks. At n=11, leaf≤6, host19, the four- through six-leaf rows leave 2,312 words. Of these, 669 pass spines and 1,642 pass through width six, in 8,763 comparisons. The sole width-seven word passes 1,343 further checks. At two and three leaves use the standard cap n+1.

Run `sh replay.sh` on Node.js 24 and Python 3. The supplied
`mask-cap.js` and `refine-cap.js` have the audited capacity tables
already installed. The exact replay regenerates the weighted rosters,
uses literal median widths through six, and checks the one remaining
word at width seven for each of the two indicated orders. The replay
uses named input files and disables JIT optimization to avoid a native
Node runtime failure observed in a piped run. The source proofs and
completed exact ledgers are independent of that runtime choice.

No claim is made here about other order-28 families, unrestricted
Sumner, priority, or end-to-end Lean verification.

[Dross–Havet](https://arxiv.org/pdf/1812.05167#page=8), [independent order-16/31 atlas](https://github.com/derekblair/math-proofs/tree/997dcecbebe357ce7e42a6f2bb39b1f80106cf94/research/sumner-order16-host31-independent).
