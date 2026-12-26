# Bit-mask comparison for sorted stabilizer prefixes

This changes the representation of the existing numeric sort, not its
order or the set of accepted prefixes. For equal-cardinality sets with a
least differing point, the lexicographically smaller sorted list is the
one containing that point. Assign point x to bit 127-x. A larger unsigned
mask therefore means a smaller sorted list. Each permutation's point
images are precomputed as singleton masks and combined by OR.

The chart-38 k9 control compared the two predicates 25,409,641 times
with assertions enabled, and reproduced the exact three printed pins
and all terminal counters. The chart-0 k12 fast path reproduced its
exact output as well. The independent abstract checker confirms 32,870
additional comparisons. Chart-0 elapsed time changed from 11.82s to
8.50s on these two observed runs; this is not an asymptotic claim.

Reproduce with the existing original and k10-12 data and suffix-XOR
workspace:

```sh
g++ -O3 -std=c++20 m31-orbit-mask.cpp -o bin/m31-orbit-mask
python3 orbit-mask-control.py
ORBIT_MASKS=1 VALIDATE_ORBIT_MASKS=1 RIGHT_XOR_GATE=1 RIGHT_START_GATE=1 PHASE_PREFIX=1 \
  bin/m31-orbit-mask 7 9 12 0 1 <original/rep-11-7-38.base
ORBIT_MASKS=1 RIGHT_XOR_GATE=1 RIGHT_START_GATE=1 PHASE_PREFIX=1 \
  bin/m31-orbit-mask 7 12 12 0 1 <k10-12/rep-11-7-0.base
```

This is an implementation differential, not a new chart exclusion or a
Lean proof of the C++ search. The coverage script accepts a complete
single-variant residue partition only; where both variants have the
same residue, their terminal counters must agree.
