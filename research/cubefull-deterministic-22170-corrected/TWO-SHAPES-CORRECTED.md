# Squarefree-class-gated nonminimal toric cusps in the deterministic listing dispatcher

Scope: this changes only the high-component opposite original-axis events,
for the three unordered pairs (3,4), (3,5), (4,5), in the pinned .22180
consecutive-cubefull listing dispatcher. The determinant extraction, low
rank caps, equal/general high continuation, minimal high continuation,
global sieve budget, and signed final membership checks are unchanged.

The two-shape algebra below is conditional on the recovered w-base
being canonically squarefree. The corrected permitted pairs and the p=3
ordinary fallback are described in CLASS-GATE-AUDIT.md. The transpose
is only run for (4,5); no selected cusp recovers a class-3 w-base.

## Two exact bidegrees instead of a one-shape fallback

Let p<q and d=2pq. A high component has A=p+i, B=q+j, i,j>=0,
so its intersection degree is d+qi+pj. For these pairs p<q<2p.
The only excess degrees strictly between zero and 2p are p and q,
realized solely by (i,j)=(0,1) and (1,0), respectively. Charge the
general opposite-event continuation denominator d+2p to all larger
high shapes when p=4, and denominator d+q when p=3, where the
transposed shape is not separately promoted. For each promoted shape choose
(u,w)=(p,q) or (q,p) respectively, so the shape is (u,w+1) in
its own active-coordinate order and degree j0=d+u. All bookkeeping
(in particular the sign picking which actual endpoint contains the
recovered w-base) follows the first-axis sign IN THAT order. There
is no new orientation case; the old opposite sign gates are kept.

## Below full contact

At the selected common cusp the primitive toric branch has a
normalization with local ring A=C[[z^p,z^q]] in B=C[[z]]. For the
nonzero restriction g of the retained component, the snake lemma
for multiplication by g on A, B and the finite dimensional B/A
gives len(A/gA)=len(B/gB)=ord_z(g): the finite-dimensional quotient
contributes kernel and cokernel of the same dimension. Thus the
actual intersection length at the cusp, not a separately normalized
projection length, is the first nonvanishing weight of the
restricted coefficient polynomial. In the selected shape those
weights are w*i+u*j for 0<=i<=u, 0<=j<=w+1. The unique top
weight is j0, and every lower weight differs from it by at least
min(u,w)=p. Cancellation among lower weights cannot insert a new
weight. Thus if contact is not full, there are at least p units of
intersection mass off the common cusp. In the opposite-axis event
both individual short-zero fibers hit only this same cusp. Both
projection lengths may therefore use the inherited short-range
discount with p/j0, without assuming independence between the
projections. Keep the inherited axis/nonaxis branches unchanged
outside this particular common-cusp event.

## Full contact

The weight-collision proof for the original shape also holds for
the reversed numerical order: a collision differs by k(u,-w),
k!=0, and |k|=1 by the range of the first coordinate. There are
exactly two such pairs, with smaller first index 0 and second
indices w,w+1; each is a gap binomial times one w-axis coordinate.
Full contact consequently leaves exactly

    G = F0(alpha a_w + gamma b_w) + beta b_u^u a_w^(w+1)

up to swapping endpoints. This depends on gcd(u,w)=1 and w>=3,
not u<w. In particular beta!=0 for an irreducible full-contact
component. On a signed gap, the pinned p-adic proof now applies
with (p,q) replaced by (u,w). In the nonzero-gamma case enumerate
the presieved squarefree divisors a_w of gamma. For each prime
ell|a_w outside ell|u*w*(w+1), the two normalized gap polynomials
have unit roots of multiplicity <=2. The proof by differentiation
is unchanged for reordered exponents; all finite discarded primes
still have bounded product owing to squarefreeness. The exact
recursive cover gives b_u classes mod a_w^ceil(w/2) up to that
bounded factor. The old literal b_u scan is also available and can
be faster. In the zero-gamma case the valuation-q criterion in
the previous proof becomes valuation w: u does not divide w,
so it still separates squarefree a_w from b_u^u. The known
fixed-exponent CRT continuation becomes the w-root one.

In the affine dispatcher with common overhead c=f+h and relevant
coordinate logs x=log_X(a_w), y=log_X(b_u), z=log_X(b_w),
the nonzero branch costs min(c+y, c+max(x,y-ceil(w/2)x,0))
under the same explicit global sieve gate x<R, and the zero
branch costs c+max(z-w*x-r*log_X(a_r),0) with r=12-u-w.
Their exact failure rows are the inherited hybrid rows with the
swapped coordinate wiring recorded in the source. No new factoring
oracle is used.

## Scope of validation

The class-gated degree thresholds and those reordered p-adic rules
are analytic. The exponent is justified only after all 12 exact
rational dispatch replays pass; SciPy merely proposes multipliers.
This is not a Lean proof, a priority claim, or a solution of the
existence question.
