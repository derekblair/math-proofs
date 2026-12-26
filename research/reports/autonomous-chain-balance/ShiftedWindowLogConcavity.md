# An elementary consequence of the general window coupling: translation log-concavity

December 7, 2026. We derive the classical multiple-marked rank log-concavity along a common translation using the general [shifted-window stochastic-order theorem](GeneralShiftedWindowCoupling.md), rather than invoking Alexandrov–Fenchel. This is an alternative elementary combinatorial proof of a related known-type inequality, not a literature priority claim or a full balance/CPC resolution. For multiple-fixed-element Stanley inequalities see Chan–Pak, [Equality cases of the Alexandrov–Fenchel inequality are not in the polynomial hierarchy](https://doi.org/10.1017/fmp.2024.20).

Let Q have m labels with fixed absolute integer windows [r_y,d_y], possibly infinite ends. Let N(c) count linear extensions on the m consecutive slots [c,c+m−1] respecting those windows. Then

    N(c)^2 ≥ N(c−1) N(c+1).

The support of N is an interval by the Hall lemma in GeneralShiftedWindowCoupling.md. The claim includes arbitrary specified rank windows, and after deleting any marked subset and fixing its rank spacings it gives log-concavity of the common marked translation without convexity or antichain assumptions.

## 1. Criterion for positive overlap of consecutive word spaces

Use absolute domains B=[0,m−1] and A=[1,m], both feasible. By overlap we mean the number of ordinary words (permutations of the labels) legal in BOTH domains, equivalently the same permutation shifted one position. Weakly monotone window propagation preserves all counts and the overlap.

**Lemma (with weakly propagated windows).** After replacing all bounds by their weakly monotone propagated versions as in Section 1 of the main coupling theorem, the overlap is zero iff there exists a nonempty common tight interval [a,b]⊆[1,m−1]: exactly b−a+1 labels have their entire propagated absolute windows contained in it. The analogous statement using the original unpropagated bounds need not hold.

If such a block exists, these labels fill the same absolute slots in both domains. The sets of their ordinary ranks differ by one, so no single ordinary word can be valid in both.

Conversely, the common ordinary-word constraints on ranks i∈[1,m] are exactly

    r_y+1 ≤ i ≤ d_y.

If one such clipped interval is empty, both original domains being feasible imply r_y=d_y∈[1,m−1] (the only other possibilities would leave one original window disjoint from one domain). This gives a common tight singleton. Otherwise every intersection window is nonempty. By the monotone-window Hall sorting lemma, if no common word exists, Hall gives a subset whose union of intersection windows has smaller cardinality than the subset. Each window lies in one maximal interval component of the union, so some component [a,b] contains strictly more such labels than its length.

It cannot touch the left endpoint 1: if a=1 and b<m, the labels have original deadlines ≤b, so they already overfill A's slots [1,b]; if b=m the whole slot set cannot be overfilled by at most m labels. It cannot touch the right endpoint m: if a>1 and b=m, the labels have r_y+1≥a, so they overfill B's ordinary slots [a,m]. Thus 1<a≤b<m.

All those labels have original absolute windows contained in [a−1,b], of length b−a+2. Their number is at least this length (strict deficiency in the intersection interval [a,b]); feasibility of either original domain makes it at most this length. Equality gives the common tight block [a−1,b] in absolute coordinates, contained in [1,m−1] because 1<a and b<m. This proves the lemma, with no connectedness assumption.

## 2. Log-concavity by induction through tight blocks

It suffices to handle triples of positive counts (if either outside count vanishes the inequality is automatic; if both are positive the support theorem gives a positive middle count). Proceed by induction on m, with m=0 trivial.

Suppose one of the two adjacent overlaps between c−1,c,c+1 is zero. The lemma gives a common tight interval for that pair. Since its labels fill every slot of that interval, feasibility of the third domain forces the entire interval to belong to that third domain too: omitting even one slot would leave fewer slots than labels. Factor each of the three word spaces into the same internal word space of the fixed block and the compressed exterior, by the bijection in Section 5 of GeneralShiftedWindowCoupling.md. The block may touch a domain boundary; the bijection still works because its propagated absolute windows are already confined to the block, rather than inferred from interior clipping. The exterior domains remain consecutive translates on a smaller poset, with the same compressed windows. The factor C of internal word counts is independent of c and cancels from the log-concavity inequality by induction.

If both overlaps are positive, let μ_c be the uniform absolute assignment on [c,c+m−1]. Let

    α_c = Pr_{μ_c}(every label can move one slot to the left),
    β_c = Pr_{μ_c}(every label can move one slot to the right),

where the move translates the entire word unchanged. The first event is coordinatewise increasing in the absolute rank vector, namely pos(y)≥r_y+1 for every y with finite release. The second event is coordinatewise decreasing, namely pos(y)≤d_y−1 for every y with finite deadline. The shifted-window theorem implies

    α_c ≤ α_{c+1},    β_{c−1} ≥ β_c.

The same-word overlap counts give exact identities

    N(c) α_c = N(c−1) β_{c−1},
    N(c+1) α_{c+1} = N(c) β_c.

All four probabilities in these identities are positive by the assumed positive overlaps. Thus

    N(c)/N(c−1) = β_{c−1}/α_c
                   ≥ β_c/α_{c+1} = N(c+1)/N(c).

This proves log-concavity in the remaining case, completing the induction. The key obstruction to naively dividing by the overlap is an actual tight common block, which is why the factorization step is necessary.

## 3. Exact checks

`node shifted-window-logconcavity-replay.cjs` enumerates literal constrained words in four adjacent domains on 90,000 random poset/window fixtures (orders 2–8):
- 49,005 nonempty support intervals, no gap.
- 81,473 adjacent feasible pairs, including 2,287 with zero same-word overlap. The exact common tight interval criterion agreed in every case.
- 43,085 positive count triples, 22,405 strict log-concavity checks. Of these 645 contained a common interior block forced by a zero overlap; all had the predicted shared tight block in all three domains.
- Every remaining triple satisfied both monotone overlap probability comparisons exactly by integer multiplication.

The combinatorial proof relies on the written general shifted-window theorem, not on untrusted numerical computation. The local Lean file ShiftedWindowLogConcavity.lean kernel-checks the intersection-length midpoint inequality and the exact cross-product algebra of the two overlap probabilities (Lean 4.36.0, only propext and Quot.sound). It is not an end-to-end Lean formalization.

Independent peer review at 4dab2fb2: Quagmire confirmed the overlap Hall argument, three-domain block reduction, and ratio chain. Independent brute-force enumeration gave 14,697 positive triples and 363 zero-overlap pairs, all passed after weak propagation; the unpropagated tight criterion disagreed 64 times. This explicitly motivates the propagation hypothesis in the lemma. The reviewed direct finite-chain proof differs from both mixed-volume and prior non-AF combinatorial-atlas proofs of Stanley-type inequalities; it does not claim originality of the inequalities or first non-AF proof. The arbitrary-marked reduction is in the main report and was not replayed by this reviewer.
