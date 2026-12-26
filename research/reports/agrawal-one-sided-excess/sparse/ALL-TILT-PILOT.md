# Exact external IV.2 pilot across all tilts

This is an external exact-rational result, not a kernel certificate of
the finite mesh. The remaining high-sample low-variance regime is not
covered. No first-to-prove claim.

For every n from 1 through 32, the full one-sided assertion follows by
combining the pilot below, the single-atom bound and the checked
near-one theorem. For n from 1 through 128 the separate anchor pilot
proves the 17/16 anchor for both directions. These are exact external
computations with written assembly, not end-to-end Lean results.

## Compact intensity range

Reflect p>1/2, swapping the chosen sign. For q=np in [1/64,n/2],
the 17 rate nodes a=1-x in [1/169,7/8] are listed in
`general-tilt-pilot.py`. Partition q at each integer first, then
adaptively bisect. Each sign is constant off the integer boundaries.
If a switched count occurs exactly at an endpoint, its deviance and
excess are zero. The untilted score is bounded by 2/lo on each positive
intensity box. The tilted zeroth and first moments are upper bounded by
endpoint values because the fitted deviance is monotone away from its
count. The signed curvature chord contributes
(a*(U1/lo^2+4 U0/n)+2/lo)*(hi-lo)^2/8.

At rational a=r/d and q, an upper rational cap U for the tilted
mass is valid precisely if U^d ≥ m^(d-r) w^r, where m is the binomial
self-mode mass and w is the ordinary mass. This is checked with integer
arithmetic. Floating point only guesses U; the directed comparison
is exact and any too-small guess is repaired. For rate interpolation,
the signed excess is convex as a sum of exponentials minus a constant.
Both neighboring rate values are compared to the same rational
tangent to a^(-1/2)-1. Thus a passing cell at each endpoint proves
the whole corresponding rate interval for that intensity range.

## Tiny positive intensity

For q≤1/64 and n≥2, put W_j=(1/64)^j/j!. The ordinary binomial mass
at k is bounded by W_k. Stirling's self-mode cap gives
m_k≤(3/5)/sqrt(min(k,n-k)) for 1≤k<n since pi>25/9.
The upper signed excess is no bigger than the sum of tilted
weights at 1≤k≤n. For k≤n/2 index by j=k; for k>n/2 but k<n
index by j=n-k, so k≥j+1. At k=n, the mode mass is 1 and
W_n≤W_2. The upper excess is therefore bounded by

    W_2^a + sum over j≥1 of
      ((3/5)/sqrt(j))^(1-a) * (W_j^a + W_(j+1)^a).

Use directed square roots and integer powers to enclose j<192.
Each term in the remaining two tails is bounded by W_j^a and the
ratio from j≥192 by (1/(64*193))^a. Sum the resulting geometric
tail. The same 17 rate nodes and tangents apply. The lower sign has
only k=0 in this range, and n=1 has at most one tilted count per sign;
use the separate sharp single-atom bound. At x=1/8 an elementary
Lean proof covers both signs for q≤1/64.

At a=7/8 the numerical target is additionally capped by 1/16.
Thus convexity from x=0 implies IV.2 for 0≤x≤1/8.
The x≥168/169 range uses the existing near-one Lean theorem.
For p=0 or p=1 the binomial is deterministic and the signed moment is 1.

## Replays

```sh
python3 general-tilt-pilot.py 32
python3 tiny-intensity-pilot.py
python3 anchor-pilot.py 128
```

Observed: 7,747 compact boxes and 15,494 signed comparisons over
the 17 rates; 6,494 tiny-intensity interior weight checks and all
17 geometric-tail guards; 8,025 anchor boxes and 16,050 signed
comparisons through n=128. The terminal finite tables are external.

## Lean verification of the analytic interfaces

Run `lake env bash /path/to/sparse/verify-mesh.sh lean -j1 --stdin`.
The input is 361,065 bytes, SHA-256 `4dacce8ae11937269d9560f1a7585f764a1347b4f1fcc8eb7e2631d7273d56e4`.
Lean exited 0 and printed only propext, Classical.choice and Quot.sound
for the following results: `signedFit_binomial_chord` (actual score
constant 2/lo), `signedFit_secant` (one-sided tilt interpolation),
`normalBinomialTerm_eq_mode_mass_rpow` (actual weights),
`countMass_le_factorial_cap` and `selfMode_min_cap` (tiny-intensity
envelopes), and `rational_tilt_weight_le` (the directed power test).
The new `signed_fit_mode_block_cap` supports future sample-size slabs.
The generated table and the full conjecture are not kernel certificates.
