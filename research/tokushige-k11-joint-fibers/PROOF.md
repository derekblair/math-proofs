# Tokushige dimension 34: joint row-fiber certificates cover over half the profiles

The new certificate covers 12,873,330 labelled normalized nine-part profiles on 1,118 additional size shapes (39 wholly covered) beyond the 1,423 fully covered shapes in the [pinned preceding expansion](../tokushige-k11-residue-merges/PROOF.md). The disjoint certified union therefore covers 61,602,489 of 118,030,185 profiles. This is an exact finite lower bound, not a proof of the full dimension-34 case, a claim of historical priority, or a Lean verification of this atlas. It does not assert disjointness from earlier unpublished or per-label pilots outside the specified baseline.

## A general merge criterion

Take disjoint groups of at least two positive normalized size slots, each group of total size divisible by three. Replace each group by one balanced block, leaving the remaining homogeneous type blocks unchanged. Require the resulting sorted shape among the same 626 positive ordinary tails. For either later prefix row i=2,3, designate a majority symbol separately within each merged group. If all its positions had that row's majority signature the group's contribution would be exactly one third of the size to every count. Correcting the other positions changes any count in magnitude by at most their number. Summing these minority sizes over merged groups gives deviations D2,D3. Row one has no deviation, since normalization makes all signatures zero there. The remaining unmerged blocks are still at their original normalized type indices.

The earlier exact residue census proves a sufficient residual prefix with bands (1,1,2) on any fixed occupancy of the nine type slots of total remainder one modulo three. By swapping rows two and three it also proves (1,2,1), and proves (1,1,1) when the sum of remainders is not four. Removing complete merged groups preserves this residue congruence. The original prefix tolerances are (1,2,3). Consequently the strict ordinary tail envelope survives if any of:
- D2≤1 and D3≤1;
- D2=0 and D3≤2;
- D2≤1 and D3≤2 and the remaining residue sum is not four.

The same witness residual phases work for every word in the balanced pool of the merged block. Thus the bound is uniform over arbitrary later centers, not based on sampling or a typical prefix ordering.

For a merged group of total size b, the sum of its two minority counts is at least b minus its largest slot. To see this, intersect its two chosen majority fibers: they intersect in at most one normalized type. All the other positions occur in at least one minority count. Thus the sum over groups of b minus their maximum slot can safely be pruned above three. This also bounds the number of actual merged groups by three.

## Exact label counting

Adjoin zeros to each ascending shape to form nine indexed slots. Since the only label dependence in the criterion is the two row fibers, the decision is invariant under independent relabeling of the three colors in each of rows two and three. For distinct indexed slots the action of their 36 combinations is free. The program checks exactly one grid per orbit: put slot zero at the first grid position, then order the two other entries in its row and the two other entries in its column. Rotation is not assumed; this is arbitrary relabeling for the fiber-count predicate only. There are 9!/36 = 10,080 representatives. If c_s are equal-size multiplicities including zero, each labelled vector occurs in exactly product(c_s!) indexed assignments. The exact count is therefore 36 times accepted representatives divided by product(c_s!). No phase search or statistical weighting goes into the new count beyond the separate universal residue certificate.

The replay reconstructs the 1,423 baseline shapes and 626 ordinary targets using the pinned preceding exact census. It enumerates all disjoint candidate groups satisfying the loss bound, and checks the 10,080 representatives for each remaining shape with a candidate. The result is 14,973 candidate plans and 12,873,330 additional labelled profiles. A separate validator directly examines all 9! assignments on 40 fixed shapes and recalculates minority counts by trying all three reference symbols instead of computing majority histograms. The last two numerical columns per line in the census are the total labelled count of the shape and the number of eligible target plans.
