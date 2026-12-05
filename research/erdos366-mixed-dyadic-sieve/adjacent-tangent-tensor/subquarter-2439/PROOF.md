# Refining the cubefull exponent using a jet-rank restriction

The exact finite listing theorem of [the 0.244 draft](../subquarter-244/PROOF.md)
improves to expected O_epsilon(X^(2439/10000+epsilon)) under the same
model (each fixed nonzero signed gap, checked output). This is a small
numerical improvement, but it uses more of the algebraic structure of the
interval determinant. It is not a literature priority assertion, an
unbounded existence result, an end-to-end implementation, or a Lean proof.

## Rank of jets with bounded transverse order

Use the real auxiliary construction of [the 0.247 draft](../subquarter-proof/PROOF.md),
now with square bidegree (L,L) for this optional branch. There are
r=(L+1)^2 tensor monomials. Work in variables (s,e), where
t=lambda*s^(-q/p)+e, with the same compact normalizations as that proof.
The polynomial Q=s^q t^p-lambda^p has bidegree (p,q) in (t,s) and
vanishes to at least order one in e. For each integer k>=0 the vector
space of polynomials divisible by Q^(k+1) within the rectangle contains
an injective copy of the rectangle of bidegree
(L-p(k+1),L-q(k+1)), using the zero space when either bound is negative.
Every Taylor column of transverse order v<=k vanishes on this subspace.
Their rank, even with no restriction on the tangential order u, is
therefore at most
r - max(0,L-p(k+1)+1)*max(0,L-q(k+1)+1).

Scale u and v by L, and give a Taylor column normalized weight
(h*u+v)/L. Let C(z) be the number of columns of weight <=z in any
independent basis, divided by r. The ordinary triangle count gives
C(z)<=z^2/(2h)+o(1). For x in [0,min(z,1/max(p,q))], count the columns
with v<=xL by the rank bound and all remaining columns by lattice point
counting in the shifted triangle:
C(z) <= (p+q)*x - p*q*x^2 + (z-x)^2/(2h) + o(1).
Each O(L) counting remainder becomes o(1), uniformly on bounded z
and the fixed bounded x interval. This does not presume that the retained
Taylor columns behave as if independent of their bidegree.

Let s0=p+q, D=1-2hpq, and choose any rational w<=sqrt(2h).
When D>0, w>h*s0, and
(w-h*s0)/D <= min(w,1/max(p,q)), use
x=(z-h*s0)/D for z in [h*s0,w]. The endpoint inequalities imply the
required x range throughout that interval. The bound improves on the
ordinary triangle count by (z-h*s0)^2/(2hD). Integrating the lower bound
for 1-C(z) from zero to sqrt(2h), and only using the improvement on the
specified subinterval, shows the mean normalized weight is at least
B+o(1), where the certified rational lower bound is
B = 2w/3 + (w-h*s0)^3/(6hD).
Indeed, for any finite set of normalized weights the integral of 1-C(z)
over nonnegative z is their mean. Values beyond sqrt(2h) only add
nonnegative contribution. For square bidegrees the height term per
column, scaled by L, is (p_log+q_log)/2. Hence B>(p_log+q_log)/2
suffices, with L a fixed sufficiently large constant and the same
Taylor basis, compactness and exact recovery argument as before.
An allowed rational example has p=3,q=4,h=4/125 and 2B>0.3384.

## Exact dispatch

Retain the all-nine modular choices and three orientations of the
0.244 draft. An orientation keeps the ordinary McCormick upper plane
unless a rational table from the rank bound supplies a valid smaller
constant option. An entry is used only if the closed cell's upper
sum of the two log scales is **strictly** below 2B. The rational w is
an integer-square-root lower bound on sqrt(2h). Thus selection and replay
do not trust floating point. At the chosen h, use the one-linear degree
lower bound p+q from the 0.244 draft; the higher bidegree branch and the
tail estimates are unchanged. All affine entries are still nondecreasing
in the supplied h. Any fixed slack can be absorbed into epsilon.

Run `python3 certificate.py --read certificate2439.json` using only
the Python standard library. This checks all 12 root cases, 178
adaptive cells, depth at most 31, 10,667 transcript calls and 7,366
exact strict infeasibility certificates. A missing witness never
constitutes a prune. Generated LPs at thresholds <=0.2438 did not
close using this dispatcher and these table choices; that failure
does not rule out faster algorithms.
