# Signed pin mass rules out two low-cut, low-rank cases

In the 31-point, affine-rank-eight, weight-136, half-distance-158
reduction of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the minimum-eight short side cannot have tangent rank three, and the
minimum-nine short side cannot have tangent rank four. These are
restricted exclusions, not a solution of the open problem.

Let $f$ be the signed local corrections with count $k$, $T=Hf$
their integer Walsh transform, $A$ the lifted centered spectrum of
the short side, and $s$ the inferred quadratic phase sign row.
The prior local reductions for [eight](RANK-EIGHT-D158-THIRTY-THREE-POINTS-MINIMUM-AT-LEAST-NINE.md) and [nine](RANK-EIGHT-D158-THIRTY-THREE-POINTS-MINIMUM-AT-LEAST-TEN.md) cuts at size 33
supply the local palette `s(y)(A(y)-3T(y)) in {6,-2,-10,-18}`
and the local character-count congruence. Here the global budget is
12 rather than 10. In particular the count of corrections on
zero-centered sites satisfies $0\le q\le\min(k,12-k)$.

In coordinates with short tangent dimension $r$, enumerate the
triples of energy, cross sum and signed mass across the $2^r$
frequencies in that tangent-frequency subspace. At each of the
remaining $L=128-2^r$ frequencies, $A=0$; the palette and congruence
allow only `(energy, cross, mass) = (4,0,-2) or (36,0,6)`.
Allow any count $c$ of the second type. This is a necessary
relaxation; it does not require that individual counts come from
a Walsh spectrum. The resulting full energy must be $128k$, the
cross sum $128(k-q)$, and the signed mass $B=\langle T,s\rangle$.

The decisive extra requirement is that $B=\langle f,Hs\rangle$
by symmetry of the unnormalized Walsh transform. At a correction
site the signed pin condition says `Hs(x) = 0 or 16*f(x)`.
Thus each summand is either 0 or 16, and the sum must be nonnegative.

| Minimum cut | Short tangent rank | Normalized short signings | Relaxed live correction profiles | Signed-pin compatible |
| --- | --- | --- | --- | --- |
| 8 | 3 | 16 | One row at $k=8$, $q=2,3,4$; all $B=-128$ | 0 |
| 9 | 4 | 5,280 | Four histograms at $k=12$, $q=0$; all $B=-96$ | 0 |

Normalize an ordered affine basis and make its signs positive by
an affine character. At rank three the eight sites fill the flat,
leaving four free signs. At rank four, choose four of the 11
nonbasis sites and choose their four signs: $\binom{11}{4}16=5280$.
The direct-character Python check sees 36 distinct signed histograms;
a scalar test leaves precisely four histograms of centered weight
48, covering 190 normalized rows. It then computes the triples
independently of the adapted C++ intake and moment scan.

Run `python3 rank3-flat-moment.py` and
`python3 rank4-nine-moment.py`. Lean 4.34.1 independently checks
the mass sign argument pointwise, the complete flat arithmetic
for 16 signings and 7 even correction counts, and the mass
contradiction for all four listed nine-cut histograms. The chart
intake for rank four and the reduction from the original Boolean
function remain outside Lean. The rest of the cut-eight and
cut-nine cases, and the full conjecture, remain open.
