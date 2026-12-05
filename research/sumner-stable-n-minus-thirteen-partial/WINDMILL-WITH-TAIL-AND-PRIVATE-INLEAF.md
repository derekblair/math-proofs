# Sink windmills with both a sink-outleaf and a private in-leaf

Let r≥3, let s_1,…,s_r be positive, and put S=Σs_i. The oriented tree has r centers c_i pointing to a common sink p, s_i private out-leaves at c_i, an additional private in-leaf z→c_1, and another leaf x with p→x. Its order is n=S+r+3. It is (2n−3)-unavoidable for even r and (2n−2)-unavoidable for odd r. The reversed tree has the same bound. This extends the preceding private-inleaf Hall argument by combining it with a tail while charging exactly one additional vertex exclusion per center.

Put D=S+floor((r+1)/2)+2 and N=2D+r−1, so N has the asserted parity formulas. Let H be the vertices of outdegree at least D in an N-vertex tournament, X the rest, h=|H|, m=|X|. Internal averaging gives m≤2D−1 and h≥r.

1. If h=r, X has order 2D−1 and is regular with outdegree D−1. All of H points to X. Pick an arc z→c_1 in H, use H minus z for r−1 centers, and choose c'→p→x entirely in X. Then c' serves as the remaining center.
2. If h>r and m≥3, the number of H-to-X arcs is at least
   hm−m(D−1)+binom(m,2)=m(h+r)/2.
   Each vertex of X except a possible unique sink has an out-neighbor within X. If there is no sink, averaging gives a p with at least r+1 high predecessors. If there is a sink, discard it and at most h such arcs. The remaining total is ≥r(m−1)+(h−r)(m/2−1)>r(m−1), yielding a p with the same predecessor property and an out-neighbor x in X. From r+1 high predecessors of p use any arc z→c_1 and the other r−1 vertices as remaining centers.
3. If h>r and m≤2, h≥2r+4, using S≥r and whichever parity of N is relevant. Inside H remove a potential sink. The remaining set has ≥2r+3 vertices, hence by indegree averaging has a p with at least r+1 high predecessors. It still has a high successor x (possibly the discarded sink). Use r+1 predecessors for z and the centers as above.

Across the cases every k chosen centers have total outdegree at least kD−1; only the low center in case 1 may be deficient by one. Suppose k centers have total private-leaf demand b and their available outneighbor pools, excluding all core vertices including x, have union at most b−1. Then their degree sum is at most
[
 k(b-1)+inom k2+k(r-k)+3k
 =k(b+r+1-(k-1)/2).
]
The degree lower bound is strictly larger. In fact the omitted demands give S−b≥r−k and D−S−(r+1)/2−1≥1/2, so the gap is at least k(r+1−k)/2−1≥r/2−1>0. Hall's theorem assigns distinct private leaves. It suffices to check whole center subsets, because all demand copies of one center have the same candidate pool and enlarging a demand subset to all copies at its supported centers does not shrink the union.

The proof uses the same degree-Hall structure as the [published private-inleaf windmill](https://github.com/derekblair/math-proofs/blob/b58f544421b5d51437d249a72925f51f36c3be41/research/sumner-stable-n-minus-eleven/sumner-windmill-private-inleaf.md), not any exhaustive scan. No historical-priority, Lean, or full stable n−13 claim.
