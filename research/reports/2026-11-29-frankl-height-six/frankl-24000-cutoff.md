# A 24,000 ground-label cutoff for minimum height-six Frankl counterexamples

**Theorem.** Every smallest empty-set-free strict-majority Frankl
counterexample of inclusion height at most six has fewer than 24,000
ground labels. This improves the [25,000 cutoff](frankl-25000-cutoff.md).
It is a bound on ground labels, not on the number of member sets, and
the remaining range has not been searched.

Use the same minimum complement normalization: the ground has n labels;
the intersection-closed family has 2t members with t≥2n−1, includes
the empty set, has rank at most five, and every label appears at least
t times. Assume n≥24,000. The [high-mass bridge](frankl-24000-high-mass.md)
rules out t>19.75n. It first uses long lines of length 251 to get a
large seed, then changes to threshold 71 inside seeded triples.

## Ambient lines in three mass regimes

The low regime t≤12n uses the previous [third-intersection method](frankl-ambient-third-intersection.md).
All its estimates extend to n≥24,000: at t≥47,999 the normed
rank-four star cap is .222, rank-four sizes are <.29n, and 106 stars of
size ≥.01·2t cannot fit by Bonferroni. The cap on total large-star sum is
2t+5,460, which preserves the strict triple-intersection contradiction
to rank-at-most-three size ≤.113n. The plane occupancy error becomes
<.013 rather than <.0128, still giving occupancy <.70t. Thus a line
longer than .02607n exists.

For 12n≤t≤15.9n and 15.9n≤t≤19.75n, use the same high-regime proof as
the prior cutoffs, with these exact constants:

    lower t/n   M_min    α       δ        R      q_max   D/M upper   plane cap   K
    12           576000   .1242   .0365    .259    882     1.77       .691        .02925
    15.9         763200   .1245   .03145   .258    743     1.49       .690        .02946

If all rank-at-most-three closed sets have at most αn points, only
rank-four sets larger than αn can contribute extra to the triple moment.
For their stars, g/M≤δ by the disjoint excess bound (in the middle regime
use g≤(1−α)n+1). Marginal trace propagation gives size <Rn since
α(2−2δ)/(1−2δ)<R. Threshold large stars at g≥M/500. The quadratic
incidence argument from the 25,000 proof rules out q_max+1 and bounds the
total incidence D/M as displayed; each of its boundary margins improves
as M grows. Thus the expected size of a triple intersection is at most

    n [α+(R−α)(δ²·(D/M upper)+.002)] < .12499n,

where the small stars use their pair mass as before. The marginal lower
bound strictly exceeds .12499n. At the left endpoints of the middle and
high regimes the occupancy errors are below .0053 and .0046, respectively,
giving the plane caps shown. In each regime
1−K/(α−K) exceeds the plane cap, so the trace inequality transfers the
large low-rank member into a line longer than Kn. If it is itself a
line, it is already large enough; singleton normalization covers rank one.

## Projected contradiction

Run the same optimized projection as at 25,000 with N=24,000 and
(T,K) = (12,.02607), (15.9,.02925), or (19.75,.02946).
In each case the exact transfer inequalities hold at N and remain true
for larger n. The projected b/n upper and marginal lower are
B=1−K and S=1−[1+T(1+1/(KN−1))]/(KN), with S>B.
Use the same heavy threshold 300, long threshold 40, and minimized
allowed j from 2 through 19 in each quartic cell. The impossible
heavy/long counts are respectively (19,31), (25,51), and (30,84).
Every quartic cell has strictly positive residual support under its
allowed heavy count; no special cover case is needed at these three
regime boundaries. The cubic end uses b>215, which follows in each
regime from b²≥2s≥2SN, so the j=47 parameter remains admissible.

The exact rational replay checks 1,687 / 2,322 / 3,231 surviving quartic
comparisons, 49 / 89 / 85 residual-size contradictions and 101 cubic
inequalities in each regime. The geometry and monotonicity are the same
written reductions as at 25,000. The Lean companion checks the low,
middle and high ambient arithmetic. The full cutoff is not formalized
in Lean, and is not a proof of the unrestricted Frankl conjecture.
