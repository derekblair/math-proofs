# At least seven singletons at restricted polar rank two

In the 33-site, minimum-cut-twelve branch of the weight-136,
rank-eight, half-distance-158 reduction for
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
assume that the minimum directions span a seven-space U and
that the digit restricted to U has polar rank two. Projection
along its annihilator line leaves at least seven singleton
cells. This is an unsigned finite exclusion, not an end-to-end
Lean proof or an exclusion of the whole polar rank.

The projected physical occupancy at x is n_x in {0,1,2}.
The inner signed row X has |X_x|=1 exactly at singleton
cells, and X_0=2z−n_0 for the ambient-origin flag z.
Write s for the singleton count. Then
`sum n_x^2=66−s`, and s is odd. The exact scalar table uses
the allowed spectra inside and outside U, the first and
second projected moments, the third/fourth congruences for
integer multiplicities, and ordinary MacWilliams positivity
with and without the n_0 zero columns. It has no row at
s≤3. There are 17 rows with s=5, all requiring X_0=0.

The exterior digit has the same polar rank two as on U:
only its affine part changes. Its sign sigma has normalized
Walsh coefficients ±1/2 on an affine two-flat and zero
elsewhere. If W is the exterior Walsh row, the sign
h=(W+1+2sigma)/4 takes only values ±1, and
`4 hhat = X + delta_0 + 2 sigmahat`.
The coefficients of h are all multiples of one quarter,
so h has Boolean degree at most three by the affine
four-cube parity argument. Transform the 179
[published affine coset representatives](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat);
ten have this granularity. A translation of the argument
of h multiplies its Fourier coefficients by a character.
Twisting sigma by the same translation does the same to
its coefficient row, leaves delta_0 fixed, and preserves
the singleton support and X_0. Hence it is enough to
enumerate the position shift and overall sign of h's
coefficient row, the 85,344 affine two-flats for sigma,
and all eight choices of odd coefficient-sign parity
on each flat. The four coefficients of a rank-two sign
have odd sign parity by the two-variable Walsh transform.

Only rows with X in {-1,0,1} are eligible. Their singleton
coordinate Gram matrix must equal the polar matrix of the
two-flat's direction plane. The diagonal condition is
the translated zero-XOR condition, and doubletons
contribute no off-diagonal term to the polar rank.
This exact test produces four three-site charts and
255 five-site charts; every five-site chart instead
has X_0 equal to −1 or +1. There is therefore no overlap
with the necessary scalar table at these counts.

For the [source](w136-m33-min12-rank7-restricted-r2-small-1009.tar.gz.b64),
decode base64 and extract. With the published data in
a local file, use:

```sh
c++ -O3 -std=c++20 rank7-r2-granular.cpp -o audit
python3 rank7-scalar.py >rank7-scalar.log
python3 rank7-r2-granular-input.py PATH_TO_DATA | ./audit >rank7-r2-granular.log
python3 rank7-r2-small-audit.py
```

See the [terminal](w136-m33-min12-rank7-restricted-r2-small-1009-terminal.log).
