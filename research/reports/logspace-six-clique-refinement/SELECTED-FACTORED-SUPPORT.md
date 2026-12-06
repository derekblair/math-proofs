# The factored branch only pays for small swap sets

**Written refinement, not Lean-verified or independently reviewed.** The unequal-part algorithm in this draft runs in O(1.9876^N) time and polynomial workspace for exact unweighted Max Cut, and O*(1.9876^N) for explicitly listed unweighted Boolean pairwise CSPs (including Max-2-SAT). This improves the same draft's 1.988 base. No priority or empirical runtime claim.

The improvement is not a new equality gadget: it counts only the subsets actually sent to the factored branch, which permits one auxiliary block to be narrower while preserving the two-branch runtime. The algebra, bit-space bound, weights, and witness reconstruction are unchanged. See [unequal Max Cut](UNBALANCED-MAX-CUT.md) and [pairwise objectives](PAIRWISE-BOOLEAN-CSP.md) for the underlying reduction.

## Count the relevant subsets instead of paying for all of them

Keep q=2^11, t digits per each of the four wide roles, M=q^t, and let E,F be the remaining domain sizes. Use the exact factored and direct formulas inherited from [Ameli–Mohrin–Nederlof](https://arxiv.org/html/2611.24750v1#S3) and split their operation counts as in the earlier draft. For a set of swapped positions S, put s=s_1+s_2 and choose factored exactly when
```
A = 2^(s−t)(2^(−s_1)+2^(−s_2)) ≤ q^(−s) = B.
```
On such a subset, A≥2^(s/2−t), since one of s_1,s_2 is at most s/2. Hence s≤2t/23. The number of factored subsets is therefore at most
```
Σ_(s≤2t/23) binom(2t,s)
 ≤ (16)^(2t/23) (1+1/16)^(2t)
 < 2^(9t/16)   for t>0.
```
The first inequality weights the terms by (1/16)^s and uses that this is at least (1/16)^(2t/23) in the relevant range. The last follows from 17^11<2·16^11 and 2/11+8/23<9/16. No estimate on the distribution of chosen sets inside this range is required.

The factored preliminary term E M^4 per subset now pays for that count, not for 4^t. For the direct preliminary term F M^4 2^(2t−s), summation over all subsets still safely gives F M^4 9^t. The combined smaller second terms still cost at most C E F M^4 2^(−7t/16), using the [simpler half-digit certificate](PAIRWISE-BOOLEAN-CSP.md). Thus the total operation count is
```
soft-O(E M^4 2^(9t/16) + F M^4 9^t + E F M^4 2^(−7t/16)).
```

## The 389-way proportions

Let t=8u with u=floor(N/389). Use widths 88u,88u,88u,88u,29u,8u. Put the less than 389 leftover bits in the e block. Then relative to E F M^4, the first term saves at least (1−9/16)t=7t/16 bits; the second saves at least (29/8−127/40)t=0.45t bits by 9^40<2^127. The third saves 7t/16 itself. The time including polynomial reductions and all implicit adjacency predicates is poly(input length) times
```
2^((389−3.5)u) ≤ 2^((771/778)N).
```
Exact certificates:
```js
if (17n**11n >= 2n*16n**11n) throw Error("small-subset estimate");
if ((2n*23n+8n*11n)*16n >= 9n*11n*23n) throw Error("subset exponent");
if (9n**40n >= 2n**127n) throw Error("direct overhead");
if (19876n**778n <= 10000n**778n*2n**771n) throw Error("target base");
```
The last strict gap absorbs all polynomial factors for polynomial-size input. At larger explicit input sizes retain soft notation in the input length. The bit-space proof remains unchanged: the method choice stores only constant many counters and integers with O(t) bits and materializes neither assignment tables nor adjacency matrices.
