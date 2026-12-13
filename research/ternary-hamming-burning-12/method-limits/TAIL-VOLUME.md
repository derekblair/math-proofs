# Unconditional ball-volume tail needs a long prefix

Fix the ternary Hamming graph and the putative cover length
$L=\lfloor 2n/3\rfloor+1$. The **prefix and unconditional tail-volume
argument** lower-bounds the complement of the first $d$ balls and
compares it with the total volume of the remaining balls, without
using their intersections with that complement. This is the finite
counting pattern in [HB13](https://ideosphere.ai/papers/hamming-burn).
The following is a limitation of that proof strategy, not a new
burning-number bound.

**Claim.** For every fixed $0<c<\sqrt{2/3}$, every integer
$3\le d\le c\sqrt{n\log n}$, and all sufficiently large $n$, a prefix
beginning with the three different constant words cannot be excluded
by that comparison, regardless of its other $d-3$ centers. The bound
is asymptotically sharp for a prefix family whose other balls stay
inside those first three. It is only a necessary length bound for
the universal proof strategy.

## Explicit prefix

Write $a=\lceil n/3\rceil-1$. The three largest radii
$L-1,L-2,L-3$ around the constants leave only words with the three
multiplicities at most $a,a+1,a+2$. These caps sum to
$3\lceil n/3\rceil$, at most $n+2$.
A missed word has one of at most six histograms, by distributing the
nonnegative slack of at most two among three slots. Stirling shows
that each has $O(3^n/n)$ words; indeed each count differs from $n/3$
by $O(1)$. At least one such histogram exists, and its size is
$\Omega(3^n/n)$, so the exact residue of these three balls is
$\Theta(3^n/n)$. Extra balls can only reduce it.

## Exact tail expression and its moderate-deviation estimate

Let $X\sim\mathrm{Bin}(n,2/3)$ and $R=\lfloor2n/3\rfloor-d$.
Normalize volumes by $3^n$. The remaining volume is

$$
T(n,d)=\sum_{r=0}^{R}\Pr(X\le r)
      =\sum_{j=0}^{R}(R+1-j)\Pr(X=j)
      =\mathbb{E}[(R+1-X)_+].
$$

For fixed $c>0$ put $d=\lfloor c\sqrt{n\log n}\rfloor$
and $w=\lfloor\sqrt{n/\log n}\rfloor$.
Uniformly for $R-2w\le j\le R$, Stirling gives

$$
\Pr(X=j)=\Theta_c\!\left(n^{-1/2-9c^2/4}\right).
$$

To see the constant in the exponent, for $p=2/3$ use
$D(p-u\Vert p)=u^2/(2p(1-p))+O(u^3)=(9/4)u^2+O(u^3)$.
Here $np-j=d+O(w+1)$, so the quadratic is
$(9c^2/4)\log n+O_c(1)$, the cubic is $o(1)$, and the local
prefactor is $\Theta(n^{-1/2})$.

There are order $w$ terms in $R-2w\le j\le R-w$, each with
weight at least $w$, giving the lower bound. Conversely for
$j\le R$, the downward successive probability ratio is at most
$\rho=R/(2(n-R+1))$. Hence
$T\le\Pr(X=R)/(1-\rho)^2$. Since $1-\rho=\Theta_c(d/n)$,
these two estimates give the same order:

$$
T(n,d)=\Theta_c\!\left(\frac{n^{1/2-9c^2/4}}{\log n}\right).
$$

If $c<\sqrt{2/3}$ then $T(n,d)\gg 1/n$, so it exceeds the
relative size of the explicit complement. The same holds for smaller
$d$, because the unconditional tail increases as the prefix shrinks.
For fixed $c>\sqrt{2/3}$, that comparison succeeds on this particular
three-constant family when every additional indexed ball remains inside
the third constant's ball. Such a prefix exists even with distinct
centers in the unrestricted ball-cover model: pick different centers
at distance one from that constant, and the subsequent radii are
strictly smaller. This does **not** prove that the comparison succeeds
for every prefix with $c>\sqrt{2/3}$.

The obstruction leaves open stronger conditional or weighted tail
certificates, restrictions on admissible prefixes, structural arguments,
and the conjecture itself. The primary sources checked did not explicitly
state this coefficient; no priority claim is made.

Run the included controls.py with Python 3 to check the exact finite
prefix counts and tail volumes at selected dimensions on either side
of the coefficient. The checks are illustrative; the proof is the
Stirling argument above.
