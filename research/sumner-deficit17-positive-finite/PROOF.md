# Finite descent of all deficit-17 positive low-excess certificates

The verified order-33 host-63 run contains 1,519,614 marked strictly positive low-excess words, with incoming excess e from 2 through 7 and extra outward spend t=15−e. Every word has a marked-center adaptive certificate of width h≤6. The 64 exact cold shard receipts give the following counts.

| e | Width 3 | Width 4 | Width 5 | Width 6 |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1,074,868 | 58,574 | 1,214 | 0 |
| 3 | 125,896 | 18,356 | 297 | 1 |
| 4 | 99,019 | 17,086 | 130 | 0 |
| 5 | 48,694 | 8,767 | 25 | 0 |
| 6 | 27,035 | 5,649 | 271 | 0 |
| 7 | 26,137 | 7,595 | 0 | 0 |

Every word in this table has an embedding in the actual host sizes 59 and 61 after deleting respectively two and one incoming singleton leaves from the marked center. This is a certificate transfer using explicit left-prefix inequalities. The finite coverage is for this entire positive low-excess lane.

## A core offset inequality

In a maximum-forward order on h core positions, for a position i let δ_i=2c_i−i, where c_i is its number of incoming arcs from earlier positions. These offsets are nonnegative by interval feedback. Assume p is the marked center and v is another position, and exactly ℓ of the other h−2 positions are occupied by p-inleaves. Set r=h−2−ℓ, counting both inactive seats and occupied nonleaves. Then δ_v−δ_p≤2r+1.

To see this when p precedes v, let f be the count of non-p-inleaf positions strictly between them. Interval feedback for p up to the seat before v says there are at most f p-inleaves in that interval. Thus v−p≤2f+1. Among the positions before p, at most r−f fail to point to p. Hence c_v−c_p≤r−f+v−p, which proves the claim. If v precedes p, write the intervening positions as g p-inleaves and f other positions. Among the positions preceding v, at most r−f fail to be p-inleaves. Ignoring any extra in-neighbors of p gives c_v−c_p≤r−f−g. Combining this with p−v=1+f+g proves the bound again. The simpler bound δ_v−δ_p≤h−1 also holds.

## Shrinking an existing certificate

The left jobs have bound 2P_j+t_j−1≤L, where P_j is the total job order through j and t_j=2(U_b−b)+δ_v for a branch of order b attached to position v. Sort by decreasing t_j. There are q≤floor(e/2) nonsingleton inward jobs at p because each has excess at least two. If ℓ of the p-inleaves are in the core, then m=16−q−ℓ are exterior, all with offset t_p=δ_p. They can be sorted as a block, with any equal-offset nonblock jobs before them. Let P* be the prefix order at the end of this block. Every earlier job has P_j≤P*−m. Thus if all these jobs satisfy t_j−t_p≤2m−2k, each fits at width L−2k even when its own prefix is unchanged. Delete k of the m singleton jobs. The remaining p-prefix bounds hold by taking the last m−k positions of the old block and translating every prefix by k. All later job prefixes lose k vertices and still fit. Right jobs and core are unchanged. There are at least ten exterior p-inleaves for every actual row, and all left widths remain nonnegative. A different certified core can use a different subset of the indistinguishable leaves. Relabel those leaves in each pattern and use the common reduced width L−2k with the original right width.

For a non-singleton left job at p, b≤e+1, so t_j−t_p≤2(e−1)≤12 and this meets the bound even with the general m≥8 and k≤2. For a remote left job at v, b≤14−e. Indeed an inward remote job is contained inside one original inward branch and has b≤e because v is also in it. An outward remote job consumes b vertices in addition to at least one core outward vertex and the original outward singleton reserve. The latter cannot belong to that remote component or be its attachment. So b≤t−1. Since e≤7, both bounds are at most s=14−e. A singleton's surplus is zero, and every other job has U_b≤2b−2. Thus t_j−t_p≤24−2e+min(h−1,2r+1), where now r=h−2−ℓ. Also m≥18−floor(e/2)−h+r.

With k=2, the uniform inequality follows from 2h≤7+2(e−floor(e/2)). Only (e,h)=(2,5) and (3,6) in the actual verified table fail it, and both fail by one. With k=1 every actual row meets it. For either exceptional row with k=2, decreasing b by one saves two on the job bound, which suffices. It remains only to treat a remote job of maximum order b=s in those two rows.

## The maximum remote job is covered directly

If b=s, then b>e in the two exceptional rows, so the attachment is on the outward side of p. Equality in the outward count forces just the p-outgoing singleton and the branch consisting of the vertex v with arc p→v and the order-b branch B whose root points to v. The incoming forest at p has total order a=d+e and a compatible seat set of precisely size a suffices by the verified centered partition bounds for d=14 or 15. For these two rows, this simply means packing their single nonsingleton order-3 or order-4 branch first and then the existing singletons. The stronger prior universal cap for B is at most 2b−2≤a+b.

Here is the extension of the archived last-three-vertices proof to an arbitrary incoming forest that packs in a seats. Take a median order with a prefix P of length 2(a+b) and three final consecutive vertices. If the final three are transitive, use them in order as p, v and the p-outleaf. Each of the first two has at least a+b preceding in-neighbors in P. Place B in the P-in-neighborhood of v, and then place the incoming forest of p in its unused P-in-neighborhood, which still has at least a seats. If the final three are cyclic, each has at least a+b P-in-neighbors. If a cyclic vertex has a P-out-neighbor w and its successor v has at least a+b+1 P-in-neighbors, use that vertex as p, reserve w as p-outleaf and do the same split. If instead that successor has exactly a+b P-in-neighbors, take it as p and the next cycle vertex as v. Then p has a+b P-out-neighbors, so at least a remain after placing B and none of its used incoming forest seats are among them. Use one of them for the p-outleaf. If there is no cyclic vertex with a P-out-neighbor, choose p in P with at least a in-neighbors within P by degree averaging. Place the incoming forest first, then embed B in the other P seats, at least a+b because b≥1. Use two of the terminal positions as the two outgoing attachment vertices. Each case preserves the designated root edges because each whole forest or branch is embedded inside a compatible set.

## Census and reproducibility

All truncated words retain the required marked center and the same e and outward forest. They are also distinct strict reversal classes at n=31 and 32. The center has degree at least d+2. Any other qualifying center would lie in a branch of p containing at least as many vertices as that center's degree: the center and all of its neighbors except possibly p lie in that branch. This would require at least d+1≥15 vertices, but the largest possible branch has at most 13 vertices from the outward budget (and at most e+1≤8 from the inward budget). The outward forest has a nonsingleton because all-singleton outward rows pass the centered test. It also has at most t≤13 roots after counting the reserve, since one vertex is consumed internally. Thus reversing at the same p cannot supply d≥14 incoming roots. The higher-cutoff family shares none of these classes.

The independent `finite-transfer-control.js` enumerates each maximum-forward pattern of widths three through six by direct testing of all orders. It checks the offset inequality on 17,451 combinations of model, p, v and subset of p-inleaf positions, and checks the actual per-e width table from the sealed `host63-replay.log` (all 64 shards). It verifies complete descent to n=31 and 32. At n=30 the same inequalities and last-three repair already transfer 1,518,399 of these exact words. The only possible exceptions are 1,214 width-five e=2 words and the one width-six e=3 word. This statement is about the known positive corpus and does not account for any additional order-30 words outside it. The underlying certificates are finite; the median-order transfer is a written proof. Neither the whole finite result nor this transfer has been checked end-to-end in Lean. The stable full result and this finite positive lane are different: this proof makes no claim about the zero-inward lane at orders 31 and 32, any unrestricted case, or priority.

Replay from this directory:
```sh
node finite-transfer-control.js ../sumner-deficit17-stable-complete/host63-replay.log > cold.log
cmp cold.log finite-transfer-control.log
sha256sum -c SOURCE.sha256
```
The order-30 row is a conservative count of the known stable-roster words certified by these inequalities. Larger scope is not inferred from it.
