# A 0.244 exact dispatcher for consecutive cubefull pairs

Under the same bit-complexity model and fixed-gap scope as
[the preceding 0.247 proof](../subquarter-proof/PROOF.md), for every
fixed positive epsilon there is a Las Vegas algorithm enumerating all
positive n with n and n+1 cubefull and n+1 <= X in expected
O_epsilon(X^(61/250+epsilon)) bit operations. The analytic stages
are the same fixed-dimensional auxiliary and exact enumeration
algorithms; the dispatcher below is stronger. This is a proof and
an exact dispatcher replay, not an end-to-end implementation,
a claim of literature priority, or a proof that an adjacent pair
exists. The fixed nonzero signed-gap variant inherits the earlier
local gap changes for each constant gap, not uniformly growing gaps.

## Additional branches

1. **Use all nine modular pairs.** For each endpoint pick any of its
   three bases, not necessarily the largest, and fix the remaining
   four. With selected logarithms u,v and exponents p,q, invoke the
   modular branch from Section 2 of the preceding proof. The exponent
   is m-u-v+min((u-W2+qv)_+,(v-W1+pu)_+). For threshold R its failure
   is precisely the union of two closed sets:
   (m-u-v >= R), or (m-W1+(p-1)u >= R and m-W2+(q-1)v >= R).
   Selecting the cheapest candidate from this fixed list changes
   no exponent overhead. It is sound to first branch on the largest
   pair for symmetry and apply the other eight failure unions only
   when needed.

2. **Use every fixed-exponent class.** Leave any of (3,4), (3,5),
   (4,5) unknown, and fix both bases of the remaining exponent.
   For the two varying classes denote the totals p_log, q_log
   and the fixed one f. Section 3 uses the slope curve s^(-q/p).
   Its mixed jets, determinant lower bound, compactness and
   normalization work for all of these fixed pairs; the interval
   exponent is h = 9 p_log q_log / 8 plus an arbitrarily small
   fixed slack. Section 4's Hilbert-function degree is
   q*alpha+p*beta for a component of bidegree (alpha,beta), so
   both at least two give degree at least 2(p+q).
   The one-linear branch applies in either order since the two
   exponents are distinct and coprime. The rank-two tails in
   Section 5 are unchanged. The exponent is
   f+h+max(ell/3,tau/3,(p*ell+q*tau)/(2(p+q)));
   ell and tau are the respective maxima of the balanced and
   dominant-coordinate logs from Section 5. At true h,
   0 <= h <= min(p_log,q_log) because the class totals are at
   most 2/3, so the omitted optional zero in ell,tau is dominated.
   Every expanded affine entry is nondecreasing in h, hence
   its cell-wise upper plane can safely replace h for certification.

The dispatcher requires one failed term from each of the three
orientations, then tests both sides of every remaining modular-failure
union. A valid rational point satisfying all failure conditions
survives one branch at each union; if any cell is undecided, the
algorithm subdivides it and certifies both children. A nonnegative
exact Farkas vector is the only basis for an infeasibility decision.
A missing witness is never accepted as infeasible. Each root case
exhausts at the stated threshold.

Run `python3 certificate.py --read certificate244.json`. The exact
replay uses only the Python standard library: 12 root cases,
102 adaptive cells, depth 13, 6,231 transcript entries and 3,475
infeasibility decisions with strictly positive exact rational margins.
The 0.244 claim uses the conservative degree-three lower bound;
it does not need the stronger lemma below.

## Sharper degree for the one-linear component

For ordered distinct p,q in {3,4,5}, let P,Q be coprime homogeneous
binary forms of degree J>=1, and take independent B1,B2 and nonzero
constants. In the one-linear elimination, the homogeneous form
F = K P^p B1^q - L Q^p B2^q has degree D=pJ+q. For any nonzero constant
c, every geometric component of F=c has degree at least p+q.
Use t=B1/B2 and the rational map (K/L)(P/Q)^p t^q. Its valuations
at the marked endpoints cannot vanish since p does not divide q.
Only these endpoints can cancel between the two homogeneous
summands of F. Write e for gcd(D, all projective root multiplicities
of F); the Kummer argument in the preceding proof gives degree D/e
for every component of F=c.

If there is no cancellation, the map has degree D and at most
2J+2 distinct zeros and poles. The ramification already spent on
zero and pole fibers is at least 2D-(2J+2); Riemann--Hurwitz leaves
at least (p-2)J+q distinct roots in the value-one fiber. Thus
D/e is already at least p+q except possibly J<=2 for p=3 or J=1
for p=4,5. For J=1 a proper divisor of D=p+q is below this root
lower bound. For p=3,J=2 the two possibilities D=10,11 likewise
have no divisor d between the lower bound and p+q-1.

If at a canceled endpoint the canceled order is less than q, it
equals p (because 2p>q). The resulting root of F has multiplicity p:
the other residual valuation is nonzero. Hence e divides p and
pJ+q, giving e=1. Otherwise all m canceled endpoints (m=1 or 2)
contribute multiplicity q. Then e divides q and J. Write J=e n;
if e=1 or p*n+q/e>=p+q the result is immediate. In the remaining
finite cases, each canceled endpoint requires a root of multiplicity
at least k=ceil(q/p) in P or Q. Counting distinct roots with this
multiplicity and then adding the two marked endpoints gives at most
2J+2-m*k distinct zeros or poles of the reduced map. Its degree is
D-m*q. Riemann--Hurwitz therefore gives at least
(D-m*q)-(2J+2-m*k)+2 distinct value-one roots. But every such root
has multiplicity divisible by e, so there are at most (D-m*q)/e.
The former is strictly larger in all 18 exceptional rows; this
short arithmetic enumeration is reproduced by `python3 degree_bound.py`.
The optional `--examples` additionally checks exact homogeneous
examples with a separate factorization implementation (SymPy).
