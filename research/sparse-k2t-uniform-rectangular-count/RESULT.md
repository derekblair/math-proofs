# Uniform exponent savings for exact sparse K₂,t counting

Put c★=2√2−3/2=1.3284271247… . For every fixed integer t≥64
and every ε>0, both the role-weighted K₂,t homomorphism scalar
and the ordinary simple non-induced K₂,t subgraph count, including
signed O(log m)-bit integer weights, admit the deterministic bound

    O(m^(2−c★/t+11/(20t²)+ε)).

Here m is total sparse input edge support, and explicit isolates
add O(n) processing if needed. The auxiliary homomorphism bound
2−c★/t+3/(5t²) holds already for t≥32, used for proper
injectivity quotients. All constants may depend on fixed t,ε.
This beats the elementary 2−1/t threshold bound in the same
weighted scalar model. It is not a priority claim or a comparison
to practical biclique enumeration or average-case hypotheses.

## Five exact weighted plans

Give the two hub roles and t leaf roles separate tags; each of the
2t sparse relations can have its own signed weights. Dyadic degree
classes are disjoint; with t fixed there are polylogarithmically
many profiles. Let a≤b be the two hub degree exponents and d be
the minimum leaf degree exponent. As usual a role with degree
exponent x has O(m^(1−x)) vertices and O(m^x) max degree.
Put p0=floor(t/2) and q0=ceil(t/2). The exact weighted scalar
can choose the smallest of the following certified charges:

    2−b
    1+(t−1)b
    1+d+a
    W(1−a,1−d,1−b)
    max{1+(t−1)a, 1+(q0−1)b,
        W(p0(1−d),1−b,q0(1−d))}.

1. Fix each vertex of hub role b. For each leaf compute a two-step
   weighted path row to the opposite hub in O(m) by scanning its
   incident relations. Multiply the t entries for each opposite
   hub vertex, then sum.
2. At each hub separately, enumerate and aggregate the weighted
   stars keyed by the ordered t-leaf tuple. Sum products of the
   two aggregations on common keys. The total enumeration from a
   hub family of degree exponent x is O(m·m^((t−1)x)).
3. Enumerate two-step paths through a leaf class of degree d,
   aggregating at most O(m^(1+d)) wanted hub pairs. For each pair,
   compute the other weighted path sums by scanning the smaller
   hub neighbor list and testing the corresponding edge. The
   resulting product sum is exact over the specified pairs.
4. Evaluate all t weighted 2-path tables by rectangular
   multiplication. All mid-layer sizes are bounded by m^(1−d).
   Pair-size scanning costs are included in W.
5. Aggregate the t-stars from the lower-degree hub as in plan 2.
   From the larger hub, separately enumerate p0-stars and q0-stars,
   thereby constructing a weighted ordered-p0-tuple-by-hub table
   and a hub-by-ordered-q0-tuple table. Multiply these once:
   each entry is the larger hub's t-star sum for that whole leaf
   tuple. Pair the result with the first hub's sparse dictionary.
   There is no need to enumerate the larger hub's entire t-stars.
   Outer dimensions are at most m^(p0(1−d)),m^(q0(1−d)).
   All stars and path tables allow repeated host labels across
   distinct assigned roles, as required for homomorphism counts.
   Omitted zero-weight paths may instead be kept as structural
   records, so the worst-case guarantee is independent of signs.

Here W is the all-field ordinary rectangular upper curve in
[Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1):
for x≥y≥z it is x+y if z(x+y)≤xy, otherwise
(xy+xz+yz)²/(4xyz). It is nondecreasing in each axis (differentiate
in the curved region where x>yz/(y+z), and use continuity).
The rational expression is always at least the flat value when
all dimensions are positive, by the square identity
(xy+xz+yz)²−4xyz(x+y)=(z(x+y)−xy)².
We do not need a lower bound for the true rectangular exponent.

The first two options alone correspond to the elementary
high/low threshold Δ=m^(1/t) and bound 2−1/t.
For practical and distinct models, see [Yang et al.,
exact (p,q)-biclique counting/enumeration](https://pmc.ncbi.nlm.nih.gov/articles/PMC10008723/)
and [Hirahara–Shimizu, average-case biclique counting under SETH](https://arxiv.org/abs/2010.05822).
Neither comparison is needed for the claim about the above
elementary worst-case guarantee.

## Explicit upper bound

Fix λ=11/20 for t≥64, or λ=3/5 for t≥32, and let c=c★−λ/t.
Target the weighted scalar exponent 2−c/t. If b≥c/t, the
first plan works. If b≤(1−c/t)/(t−1), plan 2 works. In the
remaining interval put η=(c−1)/(t−1), so tb>1−η and b<c/t.
If d+a≤1−c/t, use plan 3. Otherwise z=1−d<c/t+a≤2c/t.
The wedge axes x=1−a and y=1−b are ≥1−c/t; since t≥32 and
c<4/3, z<2c/t is smaller than min(x,y)/2, hence the wedge
product is on the flat branch. It works if a+b≥c/t.
The only remaining case has

    ta<c−1+η,
    tz<2c−1+η,
    1−b<1−(1−η)/t.

The lower-hub t-star construction has exponent
1+(t−1)a < 1+(c−1+η) < 1.35. The larger-hub partial star
construction has exponent 1+(q0−1)b ≤1+c/2<5/3.
Both are safely below the target; only the paired product matters.

Let r=2√2−2, such that 1+r+r²/4=2 and c★=r+1/2.
Use the following caps for the remaining rectangle. The two outer
axes are at most p(1−σ) and p(1+σ), where σ=0 for even t and
σ=1/t for odd t. Capturing their asymmetry avoids padding both
axes to the larger one.

| Case | η upper bound | p | inner cap Y | slope bound ∂f/∂y |
|---|---|---|---|---|
| λ=11/20, t≥64 | (34/100)/t | r−(38/100)/t | 1−(99/100)/t | 821/1000 |
| λ=3/5, t≥32 | (35/100)/t | r−(425/1000)/t | 1−(98/100)/t | 81/100 |

Indeed c−1<1/3, so the η bounds follow from t/(t−1) at the
respective minimum t. Then tz/2<r−λ/t+η/2, giving p, and
η≤.01 or ≤.02 respectively gives Y.
Writing f(y,p)=y+p+p²/(4y), the curved formula on these
possibly uneven outer axes gives
Y/(1−σ²)+p+p²(1−σ²)/(4Y). Thus W is no larger than
f(Y,p)+1/(t²−1). This expression remains an upper bound
if the cap shape were flat, by the square identity above.

At fixed y=1, decreasing the width from r to p improves f
by at least 1.4(r−p), because p≥.8 and
∂f/∂p=1+p/2. At fixed p, lowering y from 1 to Y improves f
by at least the stated slope times 1−Y:
∂f/∂y=1−p²/(4y²), p≤.83, and
Y≥.984 or Y≥.969 in the respective cases.
Therefore the reduction below 2, multiplied by t, is at least

    .38·1.4 + .99·.821 − 64/4095  > 1.329 > c★
    .425·1.4 + .98·.81 − 32/1023 > 1.329 > c★,

since t/(t²−1) decreases. This proves both stated weighted
homomorphism bounds, including all profiles. The C8 kernel
work already provides a sharper special bound for t=4,
which is unrelated to these large-t constants.

## Simple subgraphs and sharp leading constant of this plan menu

For ordinary simple non-induced subgraphs, include all injective
assignments and divide by 2!t! when t≥3. Use Möbius inversion
over label partitions with coefficient
∏_blocks (−1)^(|block|−1)(|block|−1)!. Loop-free
identifications cannot mix hub and leaf roles, since every hub
is adjacent to every leaf. Their only proper supports are
weighted stars (linear time) or weighted K₂,q with q<t.
Signed powers of original weights handle all multiplicities.
Even q=1,2 use the elementary plan.
For q≥64 the stronger weighted exponent is increasing in q
and stays below the target when q<t. For q from 32 to 63
the auxiliary exponent is also increasing; even its value at
63 is strictly less than the main bound at t=64
(use c★/(63·64)>.6/63²). Finally q≤31 has elementary
exponent ≤2−1/31, below the main bound at t=64.
Thus both simple and homomorphism statements hold for all t≥64.

The constant c★ is the leading limit for the five-plan
**certification menu**, not a complexity lower bound.
For t≥64 consider a single valid continuous profile with
b=1/t, a=(c★−1)/t, and d=1−(2c★−1)/t.
Both elementary plans give 2−1/t. The mask and flat
wedge product both give exactly 2−c★/t. The paired
axes are r(1−σ), 1−1/t, r(1+σ), in the curved regime.
Compared with symmetric axes (r,1−1/t,r), the odd
perturbation only increases the curved value:
the difference equals
σ²[(1−1/t)/(1−σ²)−r²/(4(1−1/t))]≥0.
The symmetric value is at least 2−1/t because losing
1/t on y changes f(y,r) by at most 1/t. Hence the
minimum plan score at this profile is exactly 2−c★/t.
Together with the upper bound this pins the menu's worst
score to 2−c★/t+O(t⁻²), without claiming all algorithms
or even all implementations of these primitives need it.

### Exact corner characterization and second-order term

For t≥64 the menu's worst certificate score is exactly the unique
root F(T)=T in [2−c★/t, 2−c★/t+11/(20t²)], where

    b₀(T)=(T−1)/(t−1), z₀(T)=2(2−T)−b₀(T),
    F(T)=W(floor(t/2) z₀(T), 1−b₀(T), ceil(t/2) z₀(T)).

Indeed, put v=2−T. In this interval all elementary inequalities
from the upper proof hold. If the anchor and stars miss T then
b₀<b<v. If the minimum-leaf mask and flat wedge also miss T,
then z<v+a, and a+b<v, so z<2v−b≤z₀. Both paired outer axes
and the paired inner axis are bounded by the displayed corner;
the paired construction charges remain safely below T.
Conversely at b=b₀, a=v−b₀, d=1−z₀, this is a feasible profile:
tv is between 1.319 and 1.329 and tb₀ between .99 and 1,
so a∈[0,b₀], z₀∈[0,1]. Stars, mask and flat wedge each
equal T and the anchor exceeds T. If F(T)=T this profile
attains T exactly. F is continuous and nonincreasing, since
the inner size and both outer sizes decrease with T. At the
upper endpoint F(T)<T by the explicit paired-axis bound
above, which also holds when the corner inequalities are
nonstrict. At the lower endpoint the earlier adversarial profile
has b=1/t≥b₀, a=v−1/t, z=2v−1/t≤z₀, so F is at least
its paired score, which strictly exceeds T. This proves existence,
uniqueness and the exact menu value, not a general lower bound.

Write the resulting root as T=2−c★/t+λ_t/t² with λ_t uniformly
bounded by the interval. At its corner y=1−b₀=1−1/t+O(t⁻²),
and the average paired outer exponent is

    p=tz₀/2 = r+((c★−1)/2−λ_t)/t+O(t⁻²).

The odd perturbation changes the curved value by only O(t⁻²).
The curve is strictly in its curved branch near (1,r,r),
where the derivative of f(1,r) in y is r and in p is √2.
Hence F(T)=2+[-r+√2((c★−1)/2−λ_t)]/t+O(t⁻²).
Equating F(T)=T yields
λ_t=(5/4)(√2−1)+O(1/t). In particular the exact menu score is

    2−(2√2−3/2)/t + 5(√2−1)/(4t²) + O(t⁻³).

The explicit 11/20 coefficient gives a clean uniform bound instead
of requiring computation of the root for each fixed t.

## Exact implementation model

For fixed t and ε, a finite grid rounds all profile dimensions
outwards, using continuity and slack. The all-field rectangular
bound supplies a finite set of rational bilinear base schemes
for those rounded shapes. Evaluate those fixed identities modulo
a power of one fixed prime avoiding their coefficient denominators,
large enough to decode polynomial-magnitude integer answers.
For fixed t the weight magnitudes, products, and scalar counts
are polynomial in m, so this uses O(log m)-bit words up to
fixed constants and polylog overhead. Sparse dictionaries can
be deterministic. No Lean or open-conjecture resolution is
claimed. Independent controls check the exact constants and
literal weighted factorizations; they are not evidence that
only sampled profiles work.
