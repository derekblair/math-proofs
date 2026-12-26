# Ten corrections are excluded in rank-six class 0

For the weight-136, affine-rank-eight, distance-158, 25-point
branch of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
rank-six class 0 cannot have ten short-side corrections. The earlier
[local result](RANK-EIGHT-D158-M25-RANK-SIX-SMALL-COUNT-PINS.md)
already excluded eight. Counts above ten are not excluded here; the
full branch and conjecture remain open.

All eight left-XOR residues of the ten-correction local search
terminated. They include 157,979,611,424 nominal pairs and
2,654,387 full rank-six phase rows, with 68,575 signed pins passing
the capacity inequality. The quota mask includes all five surviving
zero-centered quotas, q=0 through 4. Quotient the union once, not
each residue separately: the exact 144-element centered linear
group and the transverse affine shears give 290 signed representatives.
The 25-point opposite mean test makes 675 calls, all negative.
Turning off the additional weighted, moment, XOR, meet, parity and
orientation accelerators gives the same terminal record.

## Direct opposite-side check

A separate replay does not use the recursive mean solver's
accelerators or occupancy tests. It recomputes the phase and
centered inverse row over all 128 sites for each of the 290 pins,
then enumerates total paired counts, blank and double-pair sites
and the affine parity requirements. After the nonnegative loss
and energy checks, there are 843 parameter rows; expanding their
special sites produces 8,899 ordinary menus. Exactly 35 menus
have a nonempty scalar budget at every frequency.

For each of these 35 menus, enumerate every subset of its
ordinary sites of the required cardinality (two, three, or four).
An ordinary selection changes a mean coefficient by −2 or +2
according to the Walsh character and oriented phase. On the chosen
subset, check the resulting mean in every one of the 64 channels:
it must lie in `{-18,-14,-10,-6,-2,2,6}`. Across 8,084,069
subsets, not one meets all these scalar mean conditions. No
orientation, occupancy, weighted sum, or later geometric test is
needed for this direct exclusion. Both replays use the same
written reduction; neither is end-to-end Lean certification.

## Reproduce

Concatenate [part 0](m25-r6-j0-k10-part-00) and
[part 1](m25-r6-j0-k10-part-01), then base64-decode. The gzip
SHA-256 is `4984b7b1d6b3762c49c3d2dcf6b449c3863d5d4dbb36ae2ba97abe948b4d1b96`.
Extract into an empty directory. To replay the direct opposite
stage from the included exact signed representatives, run:

```sh
python3 audit-m25-scalar-means.py m25-r6-j0-centred.txt \
  chart0-k10-orbit.pins ordinary.txt
g++ -O3 -std=c++20 -mpopcnt M25OppositeOrdinaryBrute.cpp -o brute
./brute < ordinary.txt
```

The local replay source and terminal ledger are included as well.
Build M25SmallCountPacked.cpp with the same compiler flags.
Run it with `6 10 18 h 8 31` for h=0,...,7 and the centered
chart on standard input, setting PHASE_PREFIX, ORBIT_MASKS,
PHASE_TABLE, RIGHT_START_GATE, and RIGHT_XOR_GATE to 1.
Then prepend the centered chart and concatenate all emitted pin
rows into M25OrbitPilot.cpp compiled as an executable, with
arguments `6 82 10 18 8`, to regenerate the representative bank.
