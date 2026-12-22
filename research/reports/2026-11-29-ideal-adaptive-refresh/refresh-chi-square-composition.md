# Second-moment transcript simulation with fully refreshed stages

We strengthen the [ideal finite-field transcript simulator](refresh-multipartite-simulator.md) under explicit pathwise query caps. The new conclusion is a finite-model chi-square bound, which composes multiplicatively across fresh stages even with adaptively chosen queries. This is a defensive probability theorem about ideal shares, not a KEM, a real-world measurement, or a deployment guarantee.

## Model and result

Fix m=L+2 holders with L≥1, a prime p, and D segment coordinates of an ideal share trajectory over F_p. The reference distribution Q uses independent uniform holder vectors in F_p^D. The real fixed-secret distribution P_x is Q conditioned on the sum vector being the fixed prescribed trajectory x. This covers arbitrary fixed repetitions of secret coordinates under a public refresh schedule. The model does not expose refresh randomness, transport, or other implementation outputs.

A finite adaptive binary decision tree asks one holder's local trajectory at a time. Every query node declares the set of segment coordinates it can read; its answer is a Boolean function of those coordinates only. For i≥3 and each segment e, at most b queries to holder i reading e occur on **every root-to-leaf path**, not just in average or on typical transcripts. The two reserve holders can read their entire trajectory but have pathwise query counts B₁ and B₂. Fixed terminal paths are public behavior of the tree. Inconsistent branches may be retained with these caps or pruned as a function of the transcript prefix; the statements below assume the caps on all retained paths. Independent public randomness can be fixed and then included in the transcript. Classical data only.

Let p≥9·2^b, γ=(10/243)2^(-2b), c=1−γ, and λ=2/3+c²/3. Then uniformly in x,
```
χ²(P_x || Q) ≤ 2^(B₁+B₂) D λ^L.
```
The distance in total variation is bounded by half the square root of the right side, capped by one. We use χ²(P||Q)=Σ_π Q(π)(P(π)/Q(π)−1)² and omit zero-Q leaves (P is absolutely continuous). Unlike the prior total-variation proof, there is no discarded bad-leaf event in this expression. The field-size hypothesis and ideal-model limitations remain substantive.

## Posterior fibers on one tape

Set δ=(4/9)2^(−b) and θ=2/3. Any leaf π describes a rectangle ∏_i A_i(π), with α_i=|A_i|/p^D. The same is true for the nonreserve holders when reserve replies are fixed to a tape, independent of whether the tape is consistent with any actual reserve vector. For segment e and i≥3 define β_i(π,e) as the probability under a uniform draw from A_i that its fiber over e, with its other coordinates fixed, has fewer than δp values. Given a leaf, these fiber events are independent across different holders. Write B_e for the number of nonreserve parties with β_i≥θ.

Fix a reserve tape, a segment e, and a k-subset S of nonreserve holders. Freeze all nonreserve variables except the coordinate e for those k holders. Once the query prefix is fixed, only replies reading a freed coordinate of these holders can still branch. The pathwise cap leaves at most 2^{kb} nonempty leaves after deterministic nodes are suppressed. A leaf on which all k actual fibers are small occupies at most δ^k of the conditional product measure. Averaging gives probability at most (2^bδ)^k. Conditional independence in the leaf gives probability at least θ^k for all these events when all k posterior probabilities are at least θ. Therefore
```
Pr_tape[β_i(π,e)≥θ for all i∈S] ≤ (2^bδ/θ)^k = (2/3)^k.
```
For any fixed tape, expanding the product over the k-subsets now gives
```
E_tape[c^(2(L−B_e))]
= c^(2L) E_tape[∏_(i≥3) (1+(c^(−2)−1)·1_(β_i≥θ))]
≤ [2/3+c²/3]^L.
```

## Uniform Fourier contraction and the second moment

A subset of F_p of size at least δp, where δp≥4 and δ≤1/2, has normalized mean of any nontrivial character of magnitude at most 1−5δ²/8. To see this, for fixed size l the maximal modulus is attained by l consecutive p-th roots: project onto the direction of the resultant and choose the l largest projections. The consecutive normalized modulus is sin(πl/p)/(l sin(π/p)), nonincreasing in l because sin z/z decreases on (0,π]. Thus use l=ceil(δp). At that l, all differences of indices have absolute value ≤p/2. If μ is the normalized modulus and I,J are independent uniform choices of their indices, then
```
1−μ² = E[1−cos(2π(I−J)/p)]
     ≥ 8 E[(I−J)²]/p² = (4/3)(l²−1)/p².
```
The inequality uses sin y≥2y/π on [0,π/2]. Since 1+μ≤2 and l≥4, the deficit 1−μ is at least (5/8)δ².

For a joint nonzero character choose an active segment e. A nonreserve holder with β_i<θ has normalized Fourier magnitude at most 1−(1−θ)(5/8)δ²=c, by averaging its fibers and applying the triangle inequality. The other holders trivially have magnitude at most one. Fourier inversion for the sum experiment, plus Parseval and Cauchy–Schwarz on the two reserves, bounds the likelihood ratio of each positive-Q leaf:
```
|P_x(π)/Q(π)−1| ≤ (max_e c^(L−B_e(π))) / sqrt(α₁α₂).
```
The phases depending on x have unit magnitude, so the bound is uniform. Squaring and bounding max by sum leaves a reciprocal reserve density. Crucially,
```
Q(π)/(α₁α₂) = ∏_(i≥3) α_i.
```
Assign π a canonical reserve tape by padding each sequence of replies with zeros to its cap. In the corresponding forced tree the probability of this exact transcript is precisely the right side: nonreserve variables are uniform independent and must satisfy the same nonreserve rectangle, while the forced replies run through exactly the chosen branch. Positive-Q leaves thus embed into the full set of leaf/tape pairs. We may sum all tapes and all their leaves for an upper bound because the squared moment contributions are nonnegative. The previous tape moment estimate now gives 2^(B₁+B₂) D λ^L. This argument does not assume that the two reserve densities are independent.

## Chronological composition

Suppose each stage freshly and independently samples an entire share trajectory given the same fixed secret, and queries during that stage read **only** its current trajectory. Strategies may otherwise adapt arbitrarily using the preceding public transcript. For both the real fixed-secret process and the independent simulator, at every shared history the next-stage conditional kernel is another instance of the theorem, with uniform parameter bound η_j=2^(B₁,j+B₂,j) D_j λ_j^{L_j}. Write R_j for the likelihood ratio up to stage j. Then
```
E_Q R_j²
= E_Q[R_(j−1)² E_Q[(conditional stage ratio)² | history]]
≤ (1+η_j) E_Q R_(j−1)².
```
Histories with zero real prefix probability contribute zero. Induction gives 1+χ²≤∏_j(1+η_j)≤exp(Ση_j). Thus total-variation target ε follows from Ση_j≤log(1+4ε²). With homogeneous fixed budgets the number of nonreserve holders sufficient for this bound is logarithmic in the number of fully refreshed stages. This composition does not reset reserve budgets across overlapping refresh stages that can read earlier values; use the single-trajectory theorem in that distinct setting.

## Verification and comparison

The mathematical proof was independently reviewed, including pathwise scopes, virtual reserve tapes, angular contraction, and conditional composition. The Lean companion checks the optimized constant and the weighted second-moment composition step; the paper's full finite-Fourier proof is not formalized. The Python replay checks 3,317 compatible leaves, 288 forced tapes, 3,456 exact subset moments, 364 incompatible virtual-tape leaves, 15,022 exact likelihood cells in the numeric field regime, and an exact two-stage chain example. The tiny fields are used only to test the combinatorial identities.

[Benhamouda, Degwekar, Ishai and Rabin](https://eprint.iacr.org/2019/653.pdf) and [Tight estimates for additive sharing](https://doi.org/10.4230/LIPIcs.ITC.2022.16) concern related static local Fourier leakage. [Equivocal secret sharing](https://doi.org/10.1007/s00145-024-09524-3) handles a broader adaptive interface through different constructions. These references do not assert a priority comparison for the present forced-tape finite model. Direct Google exact-query access was unavailable on Nov 29, 2026. No deployment or general encryption claim is made.
