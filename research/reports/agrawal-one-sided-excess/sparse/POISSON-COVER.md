# Directed Poisson signed-excess certificate

For both signs, q from 1/64 through 32768, and the 17 tilt-complement
nodes a in the shared mesh, the truncated Poisson signed excess
through k=65536 is bounded by five sixths of the corresponding
rational tangent allowance (including the 1/16 anchor cap).
This is an external exact computation, not a kernel certificate.

The program partitions the intensity interval into adjacent
dyadic boxes. For each contiguous count block, the lower and
upper fitted deviances are taken at the nearest and farthest
endpoints for the relevant sign, or with lower deviance zero if
the sign varies within the box. Monotonicity in both fitted and
observed arguments justifies those bounds. The self-mode weight
decreases with the count. It is enclosed by 2/(5 sqrt(k)) from
Stirling and pi>25/8, tightened at k≤32 by direct evaluation.
The k=0 mode is exactly one.

With z=(k-q)/(k+q), bound the log ratio by its three atanh terms,
with directed remainder at most 2|z|^7/[7(1-z²)]. Deviance zero
at equality and the k=0 deviance q are evaluated exactly.
An upper deviance sentinel in the large-argument branch maps to
zero in the lower exponential lookup, so it does not assert a
finite upper deviance bound. The exponential tables are formed from
directed alternating Taylor bounds at 1/1024, then multiplied with
outward integer rounding. The signed excess factor is bounded by
exp(-a Dlow) (1-exp(-(1-a) Dhigh)). All comparisons are integer.

```sh
g++ -std=c++17 -O3 poisson-signed-cover.cpp -lgmpxx -lgmp -o poisson-cover
python3 poisson-rates.py > poisson-rates.tsv
./poisson-cover 32768 65536 < poisson-rates.tsv
```

Observed exit 0: 1,847 boxes, 3,693 tests, depth 21, 62,798 guards,
minimum scaled slack 193160753517. Compiler g++ 14.2.0.
C++ SHA-256: `f99e91f9cfe902dacad707ee4d48dd3ba27e07afbb1b32da7096c8d7c914b348`.
Rates SHA-256: `dfacf07c0bbabcf734a4b3caad146023109dcbbd64175d47e665f35584130d85`.

This file does not yet claim the large-n binomial transfer.
That step needs the exact relative-deviance/mode factor and a
separate binomial tail guard. Neither the full IV.2 nor this numerical
partition is certified by Lean here.

## Lean: truncated binomial comparison

For 0<q≤M<n, 0≤k≤M, and 0≤a≤1, the actual signed binomial
weight is at most c*sqrt(c) times the corresponding signed
Poisson weight, c=n/(n−M). Lean proves the bound by integrating
one variable: the derivative of c D_P−D_B in fitted intensity t
is n(M−t)(t−k)/[t(n−M)(n−t)], so the difference has minimum
zero at t=k. The boundary k=0 is checked directly. The
signed increment grows by at most c under this deviance scale,
and the self-mode weight contributes sqrt(c).

Replay with `lake env bash /path/to/sparse/verify-poisson-transfer.sh lean -j1 --stdin`.
The 374,388-byte input SHA-256 is `f088b52af0b9a45817bace78273757bb7ba03fd23eed104beb409e192a411c68`. Exit zero; only
propext, Classical.choice and Quot.sound for
`countKL_le_scaled_poissonDev` and
`binomial_signed_poisson_term_transfer`. This is a pointwise
truncated comparison, not a certificate of the omitted tail.
