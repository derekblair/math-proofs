# A 25,000 ground-label cutoff for minimum height-six Frankl counterexamples

**Theorem.** Any smallest empty-set-free strict-majority Frankl counterexample
of inclusion height at most six has fewer than **25,000 ground labels**.
This improves the [26,000 cutoff](frankl-26000-cutoff.md) and leaves a finite
range unsearched. The number measures ground labels, not the number of sets
in the family.

Use the same minimum complement normalization, trace transfer, rank geometry,
and projected counting inequalities as in the 26,000 proof. Let n≥25,000 and
|G|=2t. The geometric high-mass bridge in §1 of that proof already applies
on n≥25,000, so t≤20.5n. Below are the changes needed at the smaller cutoff.

## Ambient lines at n≥25,000

For t<15.9n use the [third-intersection line guarantee](frankl-ambient-third-intersection.md)
of .02607n, already valid at n≥25,000. For t≥15.9n the previous .02946n
line guarantee extends with slightly weaker star-count constants. In the
notation of the old proof, M=2t≥795,000, and the same .03145 upper bound for
g(R)/M and .258 upper bound for |R|/n follow from rank-four disjoint excess
and trace marginal propagation. Threshold the large rank-four stars at
g(R)≥M/500. If q such stars have total incidence D, pairwise overlap at most
one gives D²/M−D≤q(q−1), while D≥qM/500. Already q=729 is impossible because

    729 (M/250000 − 1) > M/500 − 1

at M=795,000, and the resulting margin increases with larger M or q.
Thus q≤728 and D/M<1.46 by the same quadratic. The upper bound on expected
triple intersection, if all sets of rank ≤3 have size at most .1245n, is

    [.1245+(.258−.1245)(.03145²·1.46+.002)] n < .12499n.

The lower bound from sampling without replacement exceeds .12499n.
At t≥397,500, the old plane-occupancy error (2+2√(2t))/t is still below
.0045, so a rank-three plane occupies less than .69t. The resulting
line threshold is again .02946n.

## Exact projected certificate

In each regime let K be the ambient line-length fraction lower bound
(.02607 or .02946), T the t/n upper bound (15.9 or 20.5), and N=25,000.
For projected blocks retain the endpoint bounds

    B = 1−K,
    S = 1 − [1+T(1+1/(KN−1))]/(KN).

Here b≤Bn, projected marginal s≥Sn, and S>B exactly. Both strict inequalities
needed for normalized point-closure transfer hold at N and continue for
larger n. Over a quartic cell with b/n∈[l,u], set

    H(u) = min_{2≤j≤19} [jT/(j−1)+ju/2].

Each allowed j is ≤b in this regime, so the old overlap inequality gives
h≤H(u)n. This improvement over fixing j=7 is valid for every cell.
Use the old absolute length cap A and scaled cap Jn/N with

    A = floor((H(u)−l)/(S−u)),
    J = least positive j with j(S−u)+(j−1)²/N ≥ H(u)−l.

The absolute and scaled bounds are used separately as before; the scaled
arithmetic is monotone in n. This time remove stars of all heavy lines,
defined at length **300** rather than 400. Retain the threshold 40 for long
lines. With H(B), Bonferroni excludes respectively 25 and 51 heavy/long
lines in the low regime, and 31 and 94 in the high regime. So the pairwise
overlap correction for residual long stars is at most C(50,2)/N in the low
regime and C(93,2)/N in the high regime. The rank-three quartic proof is
unchanged other than these cutoffs, using residual line cap min(A,299).

One high cell, l=.970 and q=30 removed lines, needs a separate cover argument.
Its nominal residual support fraction l−qJ/N is negative, so it cannot be
discarded by assuming an outside point. The exact remaining-family upper is

    H' = H(u) − q[S−(H(u)−S)/299] + C(q,2)/N < S−q/N.

If a point lies outside the removed lines, the original residual frequency
lower ≥s−q contradicts this. If instead the lines cover all projected
blocks, for every removed line its other 29 companions cover at most
29Jn/N=29·810n/N points, so its size is at least

    b−29·810n/N ≥ (.970−29·810/N)n ≥ 760.

Using 759 in the line-star lower denominator and Bonferroni on these 30
stars now forces their union to exceed the whole h by at least .7509n.
Thus both cases fail. No other cell needs a cover argument.

For the cubic regime .02n≤b<.12n take j=19 as in the previous proof; for
b<.02n use j=47 and b>220 from b²≥2s≥2SN. The same exact falling-factorial
lower bound and overlap upper produce a contradiction in both regimes.

## Reproduction and scope

The rational replay checks 2,450 low and 3,403 high surviving quartic
comparisons; 84 and 87 residual-size contradictions; the separate cover case;
and 101 cubic inequalities per regime. Separate local audit confirmed the
cover proof and the ambient star-count boundaries. The Lean file checks the
changed high-ambient and cover arithmetic; the rank geometry and soundness
of the numerical reduction are written proofs, not a formal proof of the
full conjecture. No novelty or exhaustive search of the remaining range
is claimed.
