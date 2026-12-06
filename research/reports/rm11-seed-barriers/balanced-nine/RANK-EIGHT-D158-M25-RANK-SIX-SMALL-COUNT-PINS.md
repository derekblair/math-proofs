# Small local correction counts in two rank-six classes

In the 25-point branch, rank-six atlas class 0 cannot have eight
short-side corrections, and class 3 cannot have ten. These are
exclusions of local correction counts, not exclusions of entire
classes. The [projected certificates](RANK-EIGHT-D158-M25-PROJECTED-CORRECTION-CERTIFICATES.md)
leave q in {0,1,2} in the first scope and {0,1} in the second,
so the local replay may use exactly those zero-centered quotas.

| Class | Corrections | Complete residues | Nominal support pairs | Full rank-six phase rows | Signed pins |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 8 | 8 | 247,238,038 | 24,966 | 0 |
| 3 | 10 | 8 | 1,746,812,410 | 167,121 | 0 |

A phase row already satisfies the full signed scalar palette and
the rank-six quadratic condition. A signed pin additionally has
the correct sign at every selected site with a nonzero
phase transform. The branch passes no signed pins in either
scope, even before the opposite-mean test. Replaying all eight
residues of class 0 with the phase prefix and phase table off
gives the same rank and pin counts and separately checks the
orbit bit masks against the sorted-coordinate transformation.

The solver is the preceding signed packed split with the global
budget changed to 18, the per-scope quota mask supplied separately,
and the same exact second-stage checks. Its selected support
count is still at most 12, so the half rows still have at most
six sites. Both scopes use all eight left-XOR residues.

For the next count (class 0, k=10), one sealed residue already
contains 9,254 capacity-eligible pins. Direct Walsh arithmetic
checks 32 evenly spaced positive examples, including the signs
and the inferred affine half. That residue is not a complete
partition, and the opposite-side outcome is not claimed.

To reproduce, compile M25SmallCountPacked.cpp with C++20 and
`-O3 -mpopcnt`. For each h from 0 to 7, pass arguments
`6 8 18 h 8 7` with the class-0 centered input or
`6 10 18 h 8 3` with the class-3 centered input. The reported
counters use PHASE_PREFIX, ORBIT_MASKS, PHASE_TABLE,
RIGHT_START_GATE, and RIGHT_XOR_GATE. These are exact external
local searches, not Lean certificates.
