# Exact uniform leading constant for the one-sided binomial KL moment

Let K∼Bin(n,p), let D=d(K/n||p) be Bernoulli relative entropy, and let D₋ be D when K<np and zero otherwise. Reflection makes the positive branch equivalent. Write a=1−x, and take suprema over n≥1 and 0<p<1. Define the Poisson divergence g(y,z)=y log(y/z)−y+z, with g(0,z)=z. Put
`L(r)=sqrt(2/pi) integral_0^r exp(−g(s²,r²)) ds` and `C*=max_(r>0) L(r)`.
Then
`lim_(a→0+) sqrt(a) sup_(n,p) E exp((1−a)n D₋) = C*`.
The maximizer is unique. An integer interval certificate gives `0.57129<C*<0.5725`; numerical estimates put the maximizing r near 1.422 and C* near 0.57205, not exact decimal values. The finite upper bounds are
- one-sided: `2+sqrt(pi)+C*/sqrt(a)`;
- two-sided: `2+sqrt(pi)+2C*/sqrt(a)`.
Thus [Agrawal's conjectured inequalities](https://arxiv.org/pdf/1904.02291) hold for x≥77/78 one-sided and x≥31/32 two-sided. These ranges improve the earlier x≥168/169 and x≥80/81 in the adjacent report; they do not resolve either conjecture at smaller x.

## Angular comparison and the grid

Put θ=arcsin sqrt(q), b=arcsin sqrt(p). For θ≤b, differentiating d(sin²θ||sin²b) in θ and integrating from the zero at θ=b gives
`D(q||p)=4 integral_θ^b integral_t^b sin(2t)/sin(2u) du dt`.
The function sin z/z decreases on (0,pi), so the ratio is at least t/u. Integrating this lower kernel gives `g(θ²,b²)`. Endpoints follow by continuity. The other side is reflected by replacing p,q by 1−p,1−q.

Use the disjoint outward angular cells for the interior count frequencies from the preceding report. Let T=sqrt(an), scale the angle variable by T, and write δ=pi sqrt(a)/(2 sqrt(2)). At n≥2 the centered frequency angle and any point in its cell are within δ after scaling. The exact tilted self-mode identity and self-mode bound from the preceding report upper bound √a times each interior coefficient by √(2/pi) times its scaled cell length times the exponential evaluated at its frequency angle.

For the lower branch, set r=Tb. The comparison kernel exp(−g(s²,r²)) increases for s∈[0,r]. Thus on each cell at coordinate s, the shifted value at min(s+δ,r) dominates its frequency value. All such cells lie in [0,r+δ]. The integral of this envelope is at most the original integral on [0,r] plus 2δ, including when r<δ, by shifting and adjoining a plateau at its maximum 1. After applying √(2/pi), the overhead is √pi sqrt(a). One tilted endpoint and the entire untilted probability add at most 2 sqrt(a).

For the full moment, the exact angular kernel, scaled by T, is increasing up to Tb and decreasing afterwards. Shift toward its mode by δ on both sides, adding just one central plateau of width at most 2δ. This bounds the normalized full moment by
`B(T,p)+(2+sqrt(pi))sqrt(a)`,
where `B(T,p)=sqrt(2/pi) T integral_0^(pi/2) exp[−T² D(sin²θ||p)] dθ`.
The two halves of B are at most L(Tb) and L(T(pi/2−b)), so B≤2C*. The n=1 cases are covered by the endpoint estimates. The claimed cutoffs follow since √pi<1.773 and C*<0.5725: after multiplying by sqrt(a), use the rational squared comparisons in the replay and Lean cutoff lemmas.

## Matching lower limits

For the one-sided lower limit fix r>0, take n=ceil(a^(−2)), p=sin²(r/sqrt(an)), and put y=ak. Uniformly when y is in a compact subinterval of (0,r²), the exact tilted exponent `an D(k/n||p)` tends to g(y,r²), by the Taylor expansions of log(1−z) and sin z at zero. In the same compact interval, k and n−k grow and the self-mode probability is asymptotic to sqrt(a)/sqrt(2 pi y) uniformly by Stirling. For sufficiently small a the compact interval is inside k<np. The normalized sum there is a Riemann sum with mesh a. Exhaust (0,r²) using nonnegativity and let y=s². This gives a lower limit at least L(r). The uniform upper bound gives equality after maximizing in r.

The two-sided uniform limiting coefficient is exactly `sup_(T>0, 0<p<1) B(T,p)`: its upper bound was proved above, while for fixed T,p and n chosen with an→T², the analogous Riemann sum in q on compact subintervals of (0,1) converges to the angular integral B. Positivity again lets the compact subintervals exhaust (0,1). The coefficient is strictly greater than 1. To see this take p=1/2: the centered angular divergence at θ=pi/4+z is `2z²−(4/3)z⁴+O(z⁶)`. For some fixed δ₀,c₀>0 this is at most `2z²−c₀z⁴` on |z|≤δ₀. Substitute u=Tz. Using exp(v)≥1+v, the positive correction on |u|≤1 alone is at least a positive constant times T^(−2), whereas the omitted Gaussian tail |u|>δ₀T is exponentially small. The leading Gaussian coefficient is 1. This does not identify a maximizing T,p.

## Unique maximum and replay

Set H(v)=1−v²+2v² log v, A=r². Differentiation first at fixed s (with boundary value 1), then s=rv, gives
`L'(r)/sqrt(2/pi) = 1−2A integral_0^1 (1−v²) exp(−AH(v)) dv`.
Use u=H(v). The new density is f(u)=(1−v²)/(−H'(v))=sinh(w)/(2w), w=−log v; it is strictly greater than 1/2 on the open interval and is integrable. Subtracting 1/2 explicitly shows the sign of L' is the sign of
`1−2A integral_0^1 (f(u)−1/2) exp(A(1−u)) du`.
This is continuous, strictly decreasing from 1 to negative infinity, giving exactly one maximum.

Run `node replay.js`. With scale 10^15, outward rounding, and 4,000 rectangles, it checks opposite derivative signs at r=1.40,1.45, and encloses the value at r=1.422. The log is evaluated using range reduction and 18 terms of the atanh series with a geometric tail; the exponential uses 32 terms on [0,3] with its geometric tail. Monotone factors bound each rectangle. Since exp(r²)L'(r) decreases, the largest absolute derivative on the bracket is bounded by 6/5 times the larger endpoint bound, using exp(1.45²−1.40²)<6/5. This controls the value at the unique maximum by the midpoint estimate plus the maximum variation. Everything used to certify the displayed rational decimal enclosure is integer interval arithmetic; float conversion is for the printed output only. It is not used for certification.

The Lean files check the sinc comparison and the cutoff arithmetic conditional on the numerical bound. Run `bash path/to/Verify.sh` from a configured Mathlib checkout. In this version, the variational proof, exact interval calculation and probability assembly are not all mechanized. Primary references are in the adjacent report. Targeted index queries did not establish priority; direct Google results could not be inspected.
