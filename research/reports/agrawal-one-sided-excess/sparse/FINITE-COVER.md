# Shared finite binomial cover

The two directed external replays check all required intensity cells
for 351 ≤ n ≤ 655359. Together with the existing n≤350, small-intensity,
and tilt reductions they cover the complete finite sample-size branch.
This is not an end-to-end Lean result. See [FULL-IV2.md](FULL-IV2.md)
for the written assembly.

Use n-slabs [L,R] with R<2L. The intensity cap is min(R/2,32768).
For L≥65536 it can also use (L−sqrt(L(L−65536)))/2, since q(1−q/L)
≤q(1−q/n)≤16384 and q≤32768≤L/2. The integer root is rounded
down, giving an upper intensity cap. A cell [lo,hi] raises the
effective L to max(L,ceil(2lo)), since q≤n/2.

For k below the effective L, the self-mode is bounded at that L
by Stirling's 2/5*sqrt(L/[k(L−k)]). This envelope takes its block
maximum at an endpoint, and handles k=0 separately as 1.
The deviance falls with n at fixed k and q, so at count blocks
take the lower deviance at R and the upper at L. For a fixed
sign the nearest and farthest corners in observation and fit
give the deviances, using zero for the lower bound when a sign
can change in the cell. The directed product bound is
exp(-a Dlow)*(1-exp(-(1-a)Dhigh)). At or above L, group by
observed failures j=n−k, using the fixed-failure Lean bound.
Within a failure block the lower deviance at observed k=L
occurs at the largest j and the mode cap at the least j.

When R>65536 the code reserves 2^(-56) for possible k>65536.
This is the proposed signed binomial Chernoff remainder:
q≤32768, so their Poisson deviance is at least k/6; the
signed tilted tail is at most 169 exp(-65536/(6*169))≤2^-56.
The initial checked range below 4096 does not use this remainder.
The source uses GMP integers, outward atanh and exponential
enclosures, and directed roots. No floating point is used.

```sh
g++ -std=c++17 -O3 binomial-signed-cover.cpp -lgmpxx -lgmp -o binomial-cover
python3 binomial-rates.py > binomial-rates.tsv
./binomial-cover 351 4096 8 < binomial-rates.tsv
```

Observed exit 0: 21 adjoining slabs, 4,880 intensity boxes,
9,739 attempted guards and 165,920 final signed comparisons.
C++ SHA-256: `cfd9cca34beeb457f3a8d03738d1e557e7ecb2bc0f480603a1e893708b7e5806`.
Rate data SHA-256: `5c9785fa289f3330afc37c0b345e9c356dceb3430c3751482af90027f676793c`.

Second run: `./binomial-cover 4097 655359 8 < binomial-rates.tsv`.
Observed exit 0: 44 adjoining slabs, 39,121 intensity boxes,
78,198 attempted guards and 1,330,114 final signed comparisons.
The [recorded coverage](finite-cover-4097-655359.log) has SHA-256
`00959dfc8908b1947bf70226862c7f9a1c4d473d87b178ccf466b4131f10da71`.
