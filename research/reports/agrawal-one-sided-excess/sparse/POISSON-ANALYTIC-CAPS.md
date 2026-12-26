# Analytical replacement for most adaptive Poisson guards

**Status:** Written argument with an exact rational check of 34 scalar premises, not Lean-verified. This is an alternative to replaying much of the Poisson table in the proof of Agrawal IV.2. It does not replace the finite binomial census. The signed deviance coordinate is standard; see [Harremoës, Bounds on tail probabilities for negative binomial distributions](https://www.kybernetika.cz/content/2016/6/943/paper.pdf) for related signed-likelihood Gaussian comparisons. The inequalities below use a direct density change and a separate discrete error bound.

For residual rate \(0<a<1\), let \(g(d)=e^{-ad}-e^{-d}\), \(C=a^{-1/2}-1\), \(D(x)=x\log(x/q)-x+q\) and \(W(x)=(2\pi x)^{-1/2}\). Set \(D(0)=q\). The Poisson self-mode mass \(m(k)=e^{-k}k^k/k!\) satisfies \(m(k)\le W(k)\) for \(k\ge1\) by Stirling's lower bound and \(m(0)=1\). The two quantities to bound are the sums of \(m(k)g(D(k))\) over \(k>q\) and \(k<q\). A bound also holds after truncating either sum at 32,768 since all summands are nonnegative.

## Lattice correction

On either half-line, \(D\) is monotone and \(g\) first increases then decreases as a function of \(d\), by the sign of \(e^{-d}-ae^{-ad}\). For a central part of either sign starting at \(L>0\), extend \(H=g\circ D\) by zero outside that interval and extend \(W\) as the constant \(W(L)\) before \(L\). Then \(H\ge0\) increases then decreases, including any initial jump. The total positive variation of \(WH\) is at most \(W(L)\sup g\): an increase of the product between ordered points is at most \(W(L)\) times the positive part of the increase of \(H\), since \(W\) is decreasing. On each unit interval \([k-1,k]\), \(WH(k)\) is at most its integral over that interval plus its positive variation there. Sum these bounds over the desired integer points and majorize the integrals by the entire nonnegative integral. This argument allows noninteger endpoints and includes clipping jumps. The error is at most \(W(L)\sup g\).

## Upper sign, q ≥ 1

In the integral put \(z=\sqrt{2D(x)}\). The density multiplier relative to \(1/\sqrt{2\pi}\) is \(\sqrt{2D(x)/(x\log^2(x/q))}\). For \(t=\log(x/q)>0\) the multiplier is at most one: the difference \(e^t t^2-2(e^t t-e^t+1)\) starts at zero and has derivative \(e^t t^2\). By the Gaussian integral the transformed integral is at most \(C/2\). At \(x=q\) take a one-sided limit, or apply substitution away from the endpoint and take the limit.

The maximum of \(g\) is \((1-a)a^{a/(1-a)}\), from setting its derivative to zero. Since \(-\log a\ge1-a\), this is at most \((1-a)e^{-a}\), then at most \((1-a)/(1+a+a^2/2)\). Also \(g(d)\le(1-a)d e^{-ad}\le (1-a)/(ae)\). With \(\pi>25/8\), \(e>27/10\), and \(q\ge1\), the entire upper signed sum is at most
```
C/2 + (2/5)(1-a) min(1/(1+a+a²/2), 10/(27a)).
```

## Lower sign, q ≥ 900

On \([q/6,q]\), put \(s=\log(q/x)\). The same change of variables with the absolute Jacobian has squared multiplier \(2(e^s-1-s)/s^2=2\int_0^1(1-v)e^{sv}dv\), increasing in \(s\). At \(s=\log6>7/4\) it is at most \(104/49 <9/4\). The transformed central integral is thus at most \(3C/4\). Since \(\pi>3\), \(W(q/6)\le1/\sqrt q\), and \(\sup g\le1-a\), the lattice correction is at most \((1-a)/30\).

For the remaining counts \(k<q/6\), \(D(k)\ge D(q/6)=(5-\log6)q/6 \ge (8/15)q\), as \(\log6<9/5\). The log brackets follow from the positive exponential series: at \(7/4\), terms after index 8 sum to at most \(5/4\) times term 9, and at \(9/5\) the partial sum through index 6 is greater than 6. Since \(m(k)\le k^{-1/2}\) for positive counts, the sum of their mode masses plus the zero atom is at most \(1+2\sqrt{q/6}\le 1+(5/6)\sqrt q\), integrating the decreasing function \(x^{-1/2}\) from zero. Use \(g(d)\le e^{-ad}\). For \(a\ge1/169\) the product \((1+(5/6)\sqrt q)e^{-(8a/15)q}\) decreases for \(q\ge900\): its logarithmic derivative is at most \(1/(2q)-8a/15<0\). The full lower sign is therefore bounded by
```
3C/4 + (1-a)/30 + 26 exp(-480a).
```

## Exact scalar replay and scope

Run `python3 poisson-analytic-caps.py poisson-reduced-rates.tsv poisson-adaptive-block-cover.tsv` in this directory. A six-place rational lower bound for each \(\sqrt a\), proved by an integer square, upper-bounds \(C\). The positive Taylor sum through degree 20 lower-bounds \(e^{480a}\). All 17 upper and all 17 lower allowances pass using exact rationals, with margins greater than 0.00056 and 0.00029, respectively. This does not rely on floating-point evaluation of an acceptance test.

On the existing 1,071-cell adaptive grid, at most 11 upper and 265 lower cells remain needed, counting cells that cross a cutoff. This would remove 1,866 of the 2,142 signed cell checks once the analysis and scalar inequalities are integrated in Lean. These are obligation counts, not measured runtime. The written full proof still has the original exact external replay independent of this shortcut.
