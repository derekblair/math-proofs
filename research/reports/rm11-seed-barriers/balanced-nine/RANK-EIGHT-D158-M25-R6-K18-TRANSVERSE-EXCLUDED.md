# Class-zero rank-six count eighteen, transverse charts excluded by exact computation

Both transverse atlas rows `(6,0,18,0,13,0,64,0)` and
`(6,0,18,0,15,0,64,0)` are excluded. Together with the earlier exclusion
of the 48 interior rows, this closes the rank-six class-zero count-eighteen
chart of the affine-rank-eight, half-distance-158, weight-136
minimum-cut-eight search. It neither settles the other rank-six counts
nor answers Lou–Xu–Wang Open Problem 1. The calculation has not been
formalized in Lean.

See [the reduction](RANK-EIGHT-D158-M25-R6-K18-TRANSVERSE-REDUCTION.md) and the
[prior interior calculation](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ZERO-EIGHTEEN-INTERIOR-EXCLUDED.md)
for the base, atlas and search invariants.

| p | Inactive representatives | Active DFS nodes | Palette joins | Aligned mass | Signed pins |
|--:|--:|--:|--:|--:|--:|
| 13 | 33 | 350,824,337 | 1,752,171 | 7,358 | 7,358 |
| 15 | 5 | 183,933,971 | 933,608 | 0 | 0 |

All 7,358 pins were independently checked at all 128 frequencies by direct
integer character sums and direct evaluation of the reconstructed quadratic
phase. The existing orbit reduction retains 4,278 representatives; capacity
passes and the opposite quota is zero in each case. The optimized checker
rejects all 4,278. The same checker run with all six optional pruning flags
disabled produces byte-identical outputs on all sixteen shards. This
plain replay checks the pruning flags; it is not a second mathematical
implementation of the opposite-side reduction.

### Replay and evidence

Place these sources next to the earlier archive tree using the naming
convention in the reduction report. Run, in order:

1. `bash run-constrained.sh` to reconstruct all 38 shards and the union.
2. `python3 audit-transverse-pins.py tree/case-6-0.base constrained` for
   the direct-character check (requires NumPy).
3. `bash run-transverse-opposite.sh` to verify the opposite tests and compare
   the resulting summaries with the attached TSVs.
4. For the plain replay, copy `tree/M25RankFiveOpposite.cpp` and replace the
   line of pruning settings beginning with `weightedMeanQuota=true;`
   by just `weightedMeanQuota=true;`. Compile with `-I tree -std=c++20 -O3
   -mpopcnt`. Substitute the resulting executable in the sixteen shard
   commands. Keep the quota and every input unchanged.

The two base64 parts are a single xz stream when individually decoded and
concatenated in part order. The xz SHA-256 is
`1da9c176e5c2a109c5ab5773c8151b55f8d3d09ebc25b2ffcc32e0b1caa7fecf`.
The decompressed 4,278-line pin bank SHA-256 is
`1c99930b33915d13d39c1b0e145f0cbe3e4798db12ebee89125bdfc862d8e4ea`.

### Independent zero-loss opposite check

Quota zero and the five occupied inactive sites leave capacity exactly 18:
23 zero positions minus five occupied nonzero positions. The required
capacity is also 18, so the ordinary loss is zero. There are no blank or
double-pair changes at quota zero. Thus the 64 opposite means are
determined by the pin alone. The standalone check reconstructs these
means from the signed support without calling the recursive solver.
Every pin has a mean outside the allowed set: the first forbidden mean
is 10 for 3,449 pins, 14 for 730, and 18 for 99.

Run the attached zero-loss script with the centered base and decoded
orbit bank as its two arguments. This independently checks the
opposite-side exclusions for all 4,278 retained representatives.
