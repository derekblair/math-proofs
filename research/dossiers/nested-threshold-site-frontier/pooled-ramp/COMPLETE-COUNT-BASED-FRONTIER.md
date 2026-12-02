# Complete four-domain count-based outage frontier

Fix 130 occupied physical sites, each with one or two slots in distinct domains; each of the four rosters has at most 63 slots. An adversary learns an entire domain and all slots at any 63 physical sites. A whole-domain outage removes only that roster; each additional physical loss removes all slots at the site. A scheme is count-based if the subsets that can recover the nonconstant secret depend only on the number of observed slots in each roster. A slot is a logical position and may hold multiple field elements unless a share-size bound is explicitly given.

**Theorem.** For recovery after one arbitrary domain outage and f additional arbitrary physical losses, the exact minimum slot count is:
- f = 0: 130; f = 1: 132.
- 2 ≤ f ≤ 18: ceil((254 + 9f)/2), except f = 12 and 16 where it is one larger.
- f = 19: 223; f = 20: 238.
- f ≥ 21: impossible.

For 2 ≤ f ≤ 10, the construction uses **one local evaluation per slot**, and also withstands floor((3f+1)/2) physical losses when no whole domain is down. In particular f = 7 is attained with **159 slots and 7/11 faults**, with the same perfect privacy. For f outside 2–10 the generic existence construction specified here uses six independently labelled field evaluations per slot. The high-f part measures positions, **not bytes**, and isn't claimed to outperform a lower-f design in wire size.

## A necessary and sufficient test

Write M for the slot count, n_i for each roster size, and c_ij for its pair overlaps. In addition to placement feasibility, the following six inequalities are necessary and sufficient:
```
n_i + n_j ≥ 64 + f + c_ij + min(c_ij,f).
```
Necessity: after losing a third roster, erase f locations from the i,j union, using as much of its overlap as possible. If the union has fewer than f locations we could erase it entirely, contradicting privacy of a single full roster. Grant the fourth roster g fully and let a,b be the two surviving counts. Recovery transfers to any arrangement with those counts, by monotonicity and the count-based assumption. With g already exposed, the minimum number of locations needed for at least a,b is max(a,b,a+b−c_ij): use as many shared sites as possible without exceeding either target, and then fill the residual quotas. The first two terms are at most 63, so the third is at least 64. Substituting the exact loss of f+min(c_ij,f) slots proves necessity.

Sufficiency: for each triple, share the secret as the sum of three pads, uniformly conditioned on the sum; one pad per pair within that triple. Encode each pad independently by its own Shamir threshold sharing over the slots of its two domains, with threshold 64+c_ij, using distinct evaluation positions. Use fresh randomness for all four triples with the same secret. Any surviving triple has each of its pair slot sums at least this threshold, since f sites can remove at most f+min(c_ij,f) slots of any pair. Against a whole known domain g and 63 sites, for any triple choose a pair omitting g. At most 63+c_ij slots of that pair are exposed, so its pad remains perfectly hidden. Consequently the full transcript for that triple has a distribution independent of the secret. The four transcripts are independent conditional on the secret, establishing privacy jointly. Authorized count profiles are exactly those where some triple passes every pair threshold. If no triple passes, the same missing-pad argument gives perfect privacy for that profile. A given slot belongs to three triples, and to two pair gates per triple, yielding six field evaluations per slot.

## Lower bounds

At f=0 disjoint rosters of sizes 32,32,33,33 meet the test and no scheme can occupy 130 sites with fewer than 130 slots. At f=1 a 130-slot placement has no overlaps and would need all pair sums ≥65. Opposite sums then force every pair to equal the odd number 65, impossible. At 131 slots there is one pair overlap. That pair needs at least 67 slots and its opposite at least 65, a contradiction. The 132-slot row attains the bound.

Since C = Σ c_ij = M−130, one of the three opposite-edge pairings has total overlap v ≥ C/3. Adding the necessary conditions of its two pairs, and using min(c,f)+min(c',f) ≥ min(v,f), gives M ≥ 128+2f+v+min(v,f). If v≤f this gives M≥124+6f; if v≥f it gives M≥127+9f/2. Thus for f≥2 the common lower bound is L = ceil((254+9f)/2).

At f=12 and 16 suppose M=L. Then C is a multiple of three and the three opposite sums are exactly v=3f/2−1: none can be larger by the last inequality. Equality requires each opposite pairing to have all its mass on one edge because v>f and two positive overlaps give min(c,f)+min(c',f)>f. Choosing one edge from each of the three opposite pairs forms a star or a triangle (every two chosen edges meet). All large-overlap edges must exactly satisfy pair sum 64+2f+v, and their opposite edges must exactly satisfy 64+f. For a triangle this forces the three upper rosters to have equal half of 64+2f+v, which is odd for f=12 and 16. For a star it forces each outside roster to 32+f/2 and the center to 31+3f, above 63. Thus L+1 is necessary.

For f=19,20 the roster cap gives c_ij≤U=62−2f (respectively 24,22): for c≥f this follows directly by comparing the test with 126, and for c≤f it is automatic here. The coarse bound already gives v≥(M−130)/3≥U. With fixed v and the individual cap, concavity of x↦min(x,f) says the minimum of min(c,f)+min(v−c,f) is f+min(v−U,f). We have (M−130)/3≤(252−130)/3 < U+f, so monotonicity yields
```
M ≥ 128+3f−U + 2(M−130)/3,
M ≥ 124+9f−3U.
```
This is 223 and 238 for the two cases.

For f=21 the roster cap excludes c≥21, since 64+21+2×21=127>126; all c≤20. Summing the pair inequalities gives M≥124+6f=250; but C≤120 gives M≤250. Every overlap must therefore be 20, and each pair sum at least 125. Opposite pairs add to exactly 250, so all six pair sums equal the odd number 125. This cannot hold for four integral roster sizes. The impossibility persists for larger budgets by monotonicity.

## Attainers and small-star single-evaluation variant

Order each overlap tuple as 01,02,03,12,13,23. All attainers in the table have exactly 130 physical sites; create c_ij distinct pair sites and then the remaining nonnegative singleton counts at each roster. The table verifies all six pair inequalities, the roster cap, and the slot totals.

| f | Slots | Rosters | Overlaps |
|--:|--:|:--|:--|
| 0 | 130 | 32, 32, 33, 33 | 0, 0, 0, 0, 0, 0 |
| 1 | 132 | 34, 33, 33, 32 | 1, 1, 0, 0, 0, 0 |
| 2 | 136 | 37, 33, 33, 33 | 2, 2, 2, 0, 0, 0 |
| 3 | 141 | 40, 33, 34, 34 | 3, 4, 4, 0, 0, 0 |
| 4 | 145 | 43, 34, 34, 34 | 5, 5, 5, 0, 0, 0 |
| 5 | 150 | 46, 34, 35, 35 | 6, 7, 7, 0, 0, 0 |
| 6 | 154 | 49, 35, 35, 35 | 8, 8, 8, 0, 0, 0 |
| 7 | 159 | 52, 35, 36, 36 | 9, 10, 10, 0, 0, 0 |
| 8 | 163 | 55, 36, 36, 36 | 11, 11, 11, 0, 0, 0 |
| 9 | 168 | 58, 36, 37, 37 | 12, 13, 13, 0, 0, 0 |
| 10 | 172 | 61, 37, 37, 37 | 14, 14, 14, 0, 0, 0 |
| 11 | 177 | 24, 51, 51, 51 | 0, 0, 0, 15, 16, 16 |
| 12 | 182 | 24, 53, 53, 52 | 0, 0, 0, 18, 17, 17 |
| 13 | 186 | 23, 54, 54, 55 | 0, 0, 0, 18, 19, 19 |
| 14 | 190 | 22, 56, 56, 56 | 0, 0, 0, 20, 20, 20 |
| 15 | 195 | 21, 58, 58, 58 | 0, 0, 0, 21, 22, 22 |
| 16 | 200 | 21, 60, 60, 59 | 0, 0, 0, 24, 23, 23 |
| 17 | 204 | 20, 61, 61, 62 | 0, 0, 0, 24, 25, 25 |
| 18 | 208 | 19, 63, 63, 63 | 0, 0, 0, 26, 26, 26 |
| 19 | 223 | 34, 63, 63, 63 | 7, 7, 7, 24, 24, 24 |
| 20 | 238 | 49, 63, 63, 63 | 14, 14, 14, 22, 22, 22 |

For the stars through ten, use the same algebraic outer realization as the [wide-star proof](WIDE-STAR-OUTAGE-FRONTIER.md). Set w=f+1, R=3w−f. The center is full at n_0−f observations; the leaves are full at their own n_i. Each local rank is its observed count minus its mask count, clipped to [0,w]. One loss hits at most one leaf; after f sites the center is still full and the surviving three rosters give rank at least R. With all four rosters and b=floor((3f+1)/2) faults the lost rank is at most b+max(0,b−f)≤2f+1=4w−R.

For privacy, condition on a whole roster. The maximum extra rank over any one other positive roster is w. For two positive remaining rosters, put T_i=n_i on leaves and T_0=n_0−f on the center. The table always gives T_i+T_j−c_ij ≥ 64+f, hence their total positive rank is at most 63+c_ij−(T_i−w)−(T_j−w)≤w. If there are three positive remaining leaves, the total mask count is at least 3 floor((62−f)/2) ≥78, impossible in 63 sites. If there are two leaves and the center, their mask counts sum to at least 92 while the exposed slots are at most 63+2 ceil((3f−2)/2)≤91. Thus total exposed rank is at most 2w=R−1. Over a field admitting the Moore map, the rank conditions prove recovery and perfect privacy with one local evaluation per slot. The exact next all-online failure uses b+1 losses split across the two larger center–leaf overlaps, with at most w hits on each; this is possible for these table rows and loses (b+1)+(b+1−f)>4w−R.

## Status

Written proof and direct integer checks of all 21 attainers, not Lean verified or independently reviewed. This resolves the stated count-based positions objective only. It gives no lower bound for identity-dependent access, triple colocations, larger rosters or other site budgets; no cryptographic primitive replacement, deployment claim, or active-envelope security reduction. Share size and proof loss remain separate optimization objectives.
