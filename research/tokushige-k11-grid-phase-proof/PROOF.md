# Tokushige's ternary band problem in dimension 34

The dimension-34 case (k=11) of [Tokushige's Problem 12](https://arxiv.org/abs/2406.19945) is certified by this packet together with the preceding atlas. The earlier exact ledger covers 118,030,176 of all 118,030,185 normalized prefix profiles. This packet covers the final nine, all of size shape (2,4,4,4,4,4,4,4,4). This is a computer-assisted result for dimension 34, not a proof for all dimensions and not a Lean formalization of the atlas.

## The last prefix profile

Translate the first center to zero on every coordinate. Each coordinate then receives a signature (b,c) in F3×F3 from the second and third centers. The first three tests count residues of x, x−b, and x−c; for rank i each color count is in [12−i,11+i]. Indeed a count a corresponds to Hamming distance 34−a for one shift of the witness, so the strict discrepancy inequality is |a−34/3|<i; taking integer endpoints gives the stated band. In the remaining size shape one signature has two coordinates and the other eight each have four. Recenter the names of b,c so the short signature is (0,0); this only permutes the color names in the second and third tests.

Group the signatures by b into three independent pools. In each ordinary b-row, choose p from F3 and, in the four coordinates of the c-slot, put two copies of color p+2c and one copy of each other color. The multiset of p+2c, as c varies, is a permutation. Subtracting b preserves that property; subtracting c gives p+c, again a permutation. Thus the ordinary b-row gives exactly (4,4,4) in each of the three prefix tests.

In the b=0 row, use that same rule in the two four-coordinate slots and put one copy of each color except e in the two-coordinate slot, where e≠p. Relative to the hypothetical ordinary row, this removes one copy of p and one copy of e in each test, because the short slot has b=c=0. The row therefore gives a permutation of (3,3,4) in each test. Altogether the three rows give a permutation of (11,11,12) in every test, so every assignment in this pool passes all three prefix tests. The explicit census in `prefix.py` checks all 486 phase/location combinations independently.

An ordinary row has 3×12³=5,184 assignments. The exceptional row has 6×2×12²=1,728. These count each assignment once, because the duplicated color in a four-coordinate slot and the omitted color in the short slot uniquely identify the selected phases. The total mass is 46,438,023,168.

## Every later center is covered by the exact distribution calculation

For a fixed later center, its histogram inside each of the nine slots is sufficient: permutations of positions inside any one slot preserve the pool. For each histogram of a slot and each allowed phase, calculate the exact distribution of the three residue counts. Combine the slots, summing over the allowed phase choices, to get one row distribution. There are 238 distinct exceptional-row distributions and 215 distinct ordinary-row distributions. All histograms are included. Both ordinary rows have the same distribution bank, so their unordered pair suffices. The two independent programs enumerate all 238×215×216/2=5,526,360 combinations.

For one candidate assignment, a tuple of residue counts (a,b,c) with a+b+c=34 passes rank i exactly when
`max(1,12−a,12−b,12−c,a−11,b−11,c−11) ≤ i`.
The programs maximize the failures independently for each rank from 4 through 22. Their exact maxima agree at each rank. Their sum is 37,264,661,322, strictly below the 46,438,023,168 assignments in the pool. The union bound therefore leaves at least 9,173,361,846 assignments satisfying every later test for **any** choice of the later centers. Rank 23 and higher place no nontrivial restriction. The two counters build the same distributions differently: one uses multinomial allocations between center categories, the other enumerates literal ternary assignments in the original slots.

This proves every one of the final nine profiles. The preceding ledger and this disjoint last cohort total `binom(42,8) = 118,030,185`, all weak compositions of 34 into the nine normalized signature counts. The enumeration is deterministic and exact; there is no floating point, cutoff, or probabilistic assumption about the adversarial centers.

Run `bash REPLAY.sh` with Python 3 and a C++17 compiler. It verifies only this final cohort and its disjoint link to the previous ledger; the preceding atlas packets contain separate replay commands for their profile cohorts.
