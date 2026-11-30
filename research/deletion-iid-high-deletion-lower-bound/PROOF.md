# Two rigorous lower-bound improvements for ordinary iid binary deletion

Let C(d) be the binary iid deletion channel's operational capacity, in bits per transmitted input bit, with independent deletion probability d and no synchronization side information. This note gives two separately scoped results:

1. **Known-result composition, pointwise:** at d=19/20, C(d)>0.0064073213085. It improves the 0.00634 lower endpoint in Khodaiemehr–Feng–Duman Table IV, and the explicit Nov 26 composition bounds using their two original source coefficients. This does not require the new argument below.
2. **New disjoint-tail contribution for the same source:** C(d)≥0.125150810101(1−d) for every 0≤d≤1. This increases the prior verified universal coefficient by 0.00000024, not by the pointwise percentage. Combining this increment with the transfer gives C(19/20)>0.0064073335. There is no new upper or exact capacity result.

These are capacity lower bounds in the ordinary iid model, not fixed-survivor quantities. The replay uses exact rational arithmetic for the new increments and transfers. It imports the earlier paper's established Poisson source certificate rather than re-running that source's large computation. Neither new calculation is Lean-formalized. The comparison is to named checked primary publications; no absolute literature-wide record or priority claim is made.

## 1. Pointwise consequence of combining two primary theorems

[Papailiopoulos, arXiv:2609.19412v1](https://arxiv.org/html/2609.19412v1), Corollary 9.8 and Table 8, exhibit a source for the Poisson-repeat channel at intensity λ=19/100 whose rate divided by λ is at least α=125150570101/10^12. This stronger fact about the source precedes its statement as a uniform deletion bound. [Aghajan–Duman, arXiv:2611.36585v1](https://arxiv.org/html/2611.36585v1), Corollary 4, uses an integer m≥1 and p=1−exp(−λ/m) to obtain
```
C(d)/(1−d) ≥ C_Pois(λ)/(m p)  whenever d ≤ exp(−λ/m).
```
Equivalently the chosen source guarantees
```
C(d) ≥ (1−d) α (λ/m)/(1−exp(−λ/m)).
```
This applies to the original unsegmented channel. In the underlying construction, repeat each source symbol a binomially random number of times (mean mp/(1−d)) before transmission through the physical deletion channel. The number of surviving copies is then Bin(m,p). Independently replace each surviving bit by a positive Poisson(λ/m)-distributed count conditional on positivity. Since p=1−exp(−λ/m), the resulting count at each of the m potential copies is exactly Poisson(λ/m), and their sum per source symbol is Poisson(λ). These are independent across input symbols. This postprocessing only sees the received sequence, not hidden boundaries. The random expansion cost is converted to a fixed-length operational rate by the published repetition-before-channel lemma, or equivalently by concentration and padding of the input (with vanishing overflow).

For d=19/20, m=4 is feasible and m=3 is not; the exact replay verifies both through alternating series bounds on the exponentials. The resulting lower-bound expression is approximately 0.00640732130852842. The Nov 26 paper evaluated its same formula using (λ,α)=(0.19,0.1221) and (1.79,0.1185), which yield values below 0.006252 and 0.00608 respectively at this d. The [Khodaiemehr–Feng–Duman arXiv:2609.24908v2](https://arxiv.org/html/2609.24908v2) Table IV pointwise lower bound is 0.00634; the new value is above 0.00635 as well, so rounding down in that table cannot erase the strict comparison. Relative to the displayed endpoint the improvement is about 1.06%. At d=.90 the same transfer with λ=.19 does not beat that table's .01322. More generally the formula improves the original α(1−d) line whenever d<1 by choosing m=max(1,ceil(λ/(−ln d))) for 0<d<1, but is not claimed to improve the entire combined pointwise envelope. The extra factor tends to 1 as d tends to 1; this composition alone does not improve the limiting slope.

[Soysal, arXiv:2609.13351v1](https://arxiv.org/abs/2609.13351) gives a separate Lean-certified upper C(d)≤(1−d)/4 for d≥13/20. Papailiopoulos's uniform midpoint error <0.0095 and source enclosures are different claims, not an alternative normalization or an implication of the bound here.

## 2. Extra entropy from disjoint omitted anchor blocks

Use exactly the same rational run source and intensity λ as Papailiopoulos §9.8. Its run-length support is (12,36,71,120,187,277,397), with respective masses
```
(137637854,68537725,38773509,16606658,5499720,1215838,164152)/2^28.
```
All lengths except 12 are anchors. Write a=P(12), b=1−a, μ=E L, M=λμ, t=12λ=57/25, v=e^(−t). The input-defined partition ends a block at each anchor. Its fresh prefix consists of a geometric number of length-12 runs followed by one anchor; the probability of at least j nonanchor runs is a^j. The normalized block density is b/M. Lemma 9.7 and Corollary 9.8 retain only anchor blocks of total run counts 3–8 and 9–16 for the start-entropy correction. The event of at least 16 nonanchor runs (total ≥17) is therefore a disjoint additional class, with the same partition and the same baseline.

Fix any such block and its entire raw length list. Write c for the preceding global output bit. Split its nonanchor prefix into consecutive, disjoint triples of complete runs, leaving a final suffix. Reveal each triple's output length and the suffix output length. Given the block's concatenated output and these lengths one knows each segment's output, even for an empty segment. Earlier segments' outputs and c then determine the preceding bit of every segment. For fixed input and fixed initial c, Poisson count vectors in disjoint segments are independent. Conditioning on their individual outputs still gives a product of within-segment posteriors, and fixing those outputs and c also fixes all the preceding bits. The global-start set restricted to a segment is a function of its count vector and that segment's preceding bit; it marks the first contributing run only when its bit differs from the preceding output bit. Hence the conditional entropy after this reveal is the sum of the segment start entropies; the suffix contributes a nonnegative amount that we discard. Revealing information can only lower the conditional entropy of the original global-start variable. This does not disclose any segment's first positive raw-run index.

For a triple with symbols x,1−x,x and preceding output bit 1−x, retain only segment outputs x^k with k≥1. The opposite run then contributes zero. There are exactly two distinct global-start alternatives: first run positive, or only the third positive. Their respective original joint masses are (2^k−1)B_k and B_k, with B_k=e^(−3t)t^k/k!. Let u=2^k−1≥1. The contribution to conditional entropy in bits is
```
B_k [(u+1) log₂(u+1) − u log₂ u]
 = B_k [k + u log₂(1+1/u)] ≥ (k+1) B_k.
```
The last inequality follows from the binomial theorem (1+1/u)^u≥2 for integer u. Thus this triple contributes at least `v²(t+1−v)` in expectation, summing the exponential series. We retain the probability of the observed traces; no renormalization.

For the first triple, the preceding bit is opposite with probability at least 1−v³: the preceding anchor length is at least 36, so with probability at least 1−e^(−36λ) it produces a positive count, in which case its bit is opposite. The past Poisson counts are independent of fresh block counts given raw lengths and phase, and the previous anchor distribution does not change when conditioning on the new block's run lengths. For every later triple its immediately previous raw run has length 12 and opposite bit; success of that previous run alone gives preceding-opposite probability at least 1−v, independently of this triple's fresh channel counts. This reasoning is before conditioning on the traces; the entropy lower contribution for each fixed preceding bit is then averaged under its true law. In particular it does not assume that adjacent triples' preceding bits are independent.

On the event of ≥16 nonanchors the first five triples all exist; their unconditional weights restricted to this event are a^16. Index triples starting at zero. A triple indexed j≥5 exists when there are at least 3(j+1) nonanchors; these events all imply the selected tail class. Sum the geometric weights a^18/(1−a³) for these additional triples. Nonnegative summation is justified by their finite geometric expectation. Multiplying by density b/M yields an added normalized rate at least
```
(b/M) v²(t+1−v) [
   a^16(1−v³+4(1−v)) + (1−v)a^18/(1−a³)
].
```
This is strictly above 24/10^8 by exact rational exponential enclosure; approximately 2.467068118245×10^(−7). The first two alignment corrections, the new one, and the run-group baseline all use the same input law and partition, with disjoint block-length classes for the alignment terms. Thus adding the new lower increment to the published exact component-assembly coefficient is allowed without any double count or optimistic conditioning. The enhanced source rate divided by λ is at least 125150810101/10^12. The original Poisson→iid deletion transfer gives the all-d claim, and the more recent binomial comparison gives the enhanced pointwise claim.

## Replay and limits

Run `python3 check.py` using only the Python standard library. All assertions use exact fractions or integers. For feasible-case exponentials the alternating partial sums at orders 11 and 12 bound exp(−x); all involved x are in (0,1), so successive terms decrease. For t=57/25, take fourth powers of the brackets at t/4. The checker validates source normalization, exact density, geometric weights, 14 independent finite posterior and entropy inequality controls, and the stated pointwise comparisons. Its displayed decimals are explanatory, not inputs to any strict inequality.
