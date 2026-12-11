# Independent audit of the emitted rank-eight pins

This audit goes beyond block counts and hashes. For each emitted pin it
recomputes the base Walsh spectrum by direct summation, checks the
signed corrections and residual spectrum palette, then independently
computes all 128 inverse Walsh coefficients. It checks that the claimed
active coset has coefficients of magnitude 16 with compatible signs and
that every coefficient on the other coset vanishes. Finally it checks
the remaining correction capacity.

The inverse is a packed Hamming-distance identity, not the search's
Walsh butterfly. If two sign vectors disagree at d positions, their
inner product is 128 - 2d. With VERIFY_DIRECT=1 the auditor checks every
packed coefficient against the literal 128-term sum. This control
passed on all chart 55 k10 pins. A separate literal-sum implementation
also passed on all 118,944 chart 54 k11 residue-zero pins. Flipping the
coset bit, swapping two correction positions and flipping a chart-fixed
correction sign were each rejected on a control pin.

Across the complete three partitions for charts 54 and 55, the packed
auditor verified 967,748 emitted pins. This does not prove that no pin
was omitted, verify the orbit quotient, or replay the mean tests. It is
an external check, not a Lean certificate. No new chart exclusion is
counted by this audit.

Replay from the continuation workspace, pointing `src` at the attached
C++ file:

```sh
g++ -std=c++20 -O3 -mpopcnt -Wall -Wextra -Werror "$src" -o /tmp/audit-pin-semantics
VERIFY_DIRECT=1 /tmp/audit-pin-semantics k10-12/rep-11-7-55.base 10 88 \
  k10-12/checkpoints/55-10-*-8-m31-right-three-planes/sealed/pins
/tmp/audit-pin-semantics k10-12/rep-11-7-54.base 11 79 \
  k10-12/checkpoints/54-11-*-8-m31-right-three-planes/sealed/pins
/tmp/audit-pin-semantics k10-12/rep-11-7-55.base 12 88 \
  k10-12/checkpoints/55-12-*-8-m31-right-three-planes/sealed/pins
```
