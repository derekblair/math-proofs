# Exactly where the unconditional three-ball test succeeds

For ternary Hamming dimension $n\ge3$, ask whether the following particular proof can rule out a cover of length $\lfloor2n/3\rfloor+1$: minimize the number missed by the first three balls over all centers, then compare that minimum with the *unconditional total volume* of the remaining balls. This is a determination of one method, not a claim about the actual burning number when the test fails.

The exact success sets by residue class are:

| n modulo 3 | dimensions where this test rules out the cover |
|---|---|
| 0 | 3, 6, 9 |
| 1 | 4, 7, 10, 13, 16, 19, 22, 25 |
| 2 | 5, 8, 11, 14, 17 |

In particular the positive margin in dimension 25 is the last success in any of the three residue classes.

## Exact minimum and normalized tail

Let $r=\lfloor2n/3\rfloor$ and $a=n-r-1$. The missed-word caps for the first three centers at radii $r,r-1,r-2$ are $a,a+1,a+2$. The [coarsening argument](../dimension-25/PROOF.md) shows that the exact minimum is attained by the three constant centers. Thus $U_n$ is a sum of multinomials over $x+y+z=n$ with these caps, and there are at most six terms. The normalized unconditional tail is

$$
T_n=3^{-n}\sum_{j=0}^{r-3}(r-2-j)\binom nj2^j
    =\mathbb{E}[(r-2-X_n)_+],\qquad X_n\sim\mathrm{Bin}(n,2/3).
$$

The sum is zero when the upper index is negative. The test succeeds exactly when $3^{-n}U_n>T_n$; equality does not certify anything.

## One-way transition along each residue class

Let $Y\sim\mathrm{Bin}(3,2/3)$ be independent of $X_n$. The floor radius increases by two from $n$ to $n+3$, and $\mathbb{E}Y=2$. Since the positive-part function is convex, conditional Jensen implies

$$
T_{n+3}=\mathbb{E}[(r-X_n-Y)_+]\ \ge\ \mathbb{E}[(r-2-X_n)_+]=T_n .
$$

For $n=3k+e$, enumerate the fixed offsets $(u,v,w)$ for the histograms $(k+u,k+v,k+w)$. At $n+3$ each histogram simply increments every count by one. Its normalized multinomial mass changes by the factor

$$
\frac{(n+1)(n+2)(n+3)}
 {27(k+u+1)(k+v+1)(k+w+1)}.
$$

To check that this is at most one, subtract the numerator from the denominator. In each row, the offsets are the cap offsets with nonnegative total slack of $0,2,1$ respectively subtracted; the smallest difference over the possible offset triples is:

| e | minimum difference for $k\ge4$ |
|---|---|
| 0 | $27k^2+21k-6$ |
| 1 | $27k^2-51k-186$ |
| 2 | $27k^2+21k-60$ |

All are positive for $k\ge4$ and increasing thereafter. Consequently $3^{-n}U_n$ is nonincreasing along each residue class for $k\ge4$ while $T_n$ is nondecreasing. The three first negative margins after the listed successes are at $n=12,28,20$, all with $k\ge4$. The included exact-integer replay checks every earlier case and the small polynomial table; the monotonicities prove there are no later successes. This does not preclude much stronger conditional or weighted volume bounds.
