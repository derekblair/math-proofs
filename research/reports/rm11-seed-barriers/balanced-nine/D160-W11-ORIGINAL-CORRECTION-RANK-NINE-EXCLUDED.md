# Eleven corrections of affine rank nine are impossible at half-distance 160

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the eleven-correction branch at half-distance 160 has **original correction affine rank at most eight**. This is an exact computer-assisted exclusion of the entire rank-nine branch. It is not Lean-verified and does not settle the lower correction ranks, the half-distance 160 endpoint, or the original conjecture.

## Closing the last two groups

The [rank-nine low-pair reduction](D160-W11-RANK-NINE-FORCES-LOW-PAIR-TEN-CUT.md) forces a ten-site spectral side with at most one collapsed correction pair. Rank nine also excludes any smaller side of size nine. The ten sites have full affine rank seven in their side: otherwise a nonzero tangent form would be constant on the ten sites, and one lift could split the remaining nineteen sites to give an ambient smaller side at most nine. The signed ten-site census for this full-rank chart has 54 groups; the [preceding exclusions](D160-W11-RANK-NINE-ONE-SIGNED-TEN-TYPE-REMAINS.md) left only centered weight 74, normalized extras 63+, 71−, with eight or ten local corrections.

For each group run all allowed positive quotas at the fixed Walsh peak. Both values of the collapsed pair count are screened, always with the rank-nine projection and ambient minimum ten. Budgets count necessary opposite checks before reuse of signed orbit equivalents, not distinct Boolean functions:

| Local corrections | Positive quota | Zero-pair budgets | One-pair budgets | Signed mean evaluations | Surviving means |
|---:|---:|---:|---:|---:|---:|
| 8 | 0 | 181 | 247 | 46 | 0 |
| 8 | 2 | 1,029 | 2,065 | 426 | 0 |
| 8 | 4 | 914 | 1,771 | 426 | 0 |
| 10 | 1 | 2,589 | 4,851 | 1,899 | 0 |
| 10 | 3 | 8,896 | 23,264 | 19,511 | 0 |
| 10 | 5 | 5,905 | 15,223 | 14,295 | 0 |

These terminal runs complete the bank. No timeout or incomplete shard enters the exclusion.

## Exact meet-in-the-middle for the opposite mean search

The final two groups were slow with simple branching. For a pair of mean cuts with negative-position masks C and D, count selected points in the four cells of C and D. If the cut counts are a and b and their selected intersection is x, the count on their symmetric difference is a+b−2x. The four cell capacities give exact lower and upper bounds on x. Intersect the resulting count domains for all pairs with the same symmetric-difference mask, taking the complement when needed.

Select a useful such mask G to divide the available sites into two parts. For fixed count k in G, a pair with C xor D = G determines the counts in C restricted to the parts: the count in C outside G is (a+b−k)/2, and the count in C inside G is a−(a+b−k)/2. For C xor D equal to the complement use the same formula with the parts exchanged. Retain all possible splits satisfying the integer four-cell capacities, and intersect duplicate constraints. Independent half enumeration with these necessary domains, then exact bitset intersection and all original mean cuts, covers every fixed-size subset. The original opposite-mean leaf checks finish the test. Outside the small meet-in-the-middle parameter range, or if its index would exceed the allocation cutoff, the complete branching solver is used. No resource cutoff is treated as infeasibility.

Independent controls check 900 four-cell images, 1,500 projected half-count cases, 250 indexed subset problems, and every signed affine map used on the chart. Decode [the exact final replay bundle](w11-w74-final-1652.tar.gz.b64), unpack it and run `bash replay.sh` with Python 3 and C++20. The replay independently derives the six allowed peak quotas and checks both pair counts for each.
