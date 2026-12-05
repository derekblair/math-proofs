# Sparse halves from an independent-slice exchange, without periods

A written continuation of [the order-eight quotient reduction](ORDER-EIGHT-QUOTIENT.md).
The full exponent-eight case remains open; this note and its replay have no
end-to-end Lean or independent verification.

Let G=C₈×K, S symmetric and sum-free, with the previous fiber
densities a,b,c,d,e. Put N=|G|, k=|K|. The original consecutive
half H consists of fibers 0,1,2,3, with edge numerator
A=4a+6b+4c+2d over denominator 128. Inside H, the number
of neighbors of any vertex of fiber 0 is (a+b+c+d)k; any vertex
of fiber 4 has (e+b+c+d)k neighbors in H.

Use S₃ as a subset T of K, by subtracting the first coordinate.
Because T−T avoids S₀, T is independent in a fiber. Remove
U={0}×T from H, and add V_t={4}×(T+t), t∈K. These sets
have the same size dk and are both independent. The exact edge
difference equals

    d(e−a) k² − e(U,V_t).

For each pair x,y∈T, the difference y+t−x is uniform in K as
t varies, so the average cross-edge count is d²e k². Hence
some t gives an exact half with edge numerator at most

    A − 2d [a−(1−d)e].

This gives a concrete alternative not based on period detection:
under the previous spectral input L≤28/25, the residual
A>64/25 is closed whenever
d[a−(1−d)e]≥(√2−1)(d−b−g), g=4(1+√2)/25.
In general one can use any kernel set T whose difference
avoids S₀, and replace d by its relative size in the gain
term. Neither quotient half nor a new frequency has to be
available; this construction splits two quotient fibers.

## The small-doubling threshold cannot be assumed

Here is a quantitative region where the swap succeeds even with
(2d+a≤1) and (2d+c≤1), so the basic Kneser lower bounds
need not force any period in S₃±S₃.

Assume the original least eigenvalue has order eight, use
the [7/50 spectral bound](https://arxiv.org/abs/2610.14503),
and suppose the consecutive cut fails. Put t=d−b, so t>g.
Failure gives a+c>16/25−2d+(3/2)t. If a and c are both
at most 1−2d, the latter bound gives
2d+(3/2)t<34/25; in particular t<68/175.
The bound on c also gives a>(3/2)t−9/25.
Using √2>1131/800, it follows that t,d>1931/5000 and
a>2193/10000.

If e≤353/1000 the guaranteed numerator gain is strictly
larger than

    2(1931/5000) [2193/10000 − (3069/5000)(353/1000)].

The original numerator can exceed 64/25 by at most
(2√2−2)(t−g), strictly smaller than
(83/100)(68/175−1931/5000) using √2<283/200.
The first rational number exceeds the second.
This proves the 1/50 bound on this entire region.

The replay checks the exact averaging identity on 223 actual
symmetric sum-free generating sets in C₈×F₂³, totaling 1,784
exchanges. Some swap strictly improves the consecutive cut
on 183 of the 223 test cases. The strict arithmetic margin is
checked with integers. Run `node check-order-eight-slice-exchange.mjs`.

This leaves, among other cases, the large-e side of the same
region. A potential next input there is to use S₄−S₄ avoiding
S₀, or couple several fiber exchanges instead of assuming
that the averaged cross term is sufficient for every profile.
