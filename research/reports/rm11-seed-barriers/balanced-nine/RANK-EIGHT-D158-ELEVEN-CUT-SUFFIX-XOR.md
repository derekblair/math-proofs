# Exact suffix-XOR gate and two more eleven-cut chart exclusions

This checkpoint concerns only the weight-136, half-distance-158, rank-eight
31-point minimum-eleven branch in the reduction for Lou–Xu–Wang Open
Problem 1. It increases the number of finished signed correction/chart
scopes from 3 to 5 of 167. The published problem is still open.

* Chart 3, ten corrections, weight 82: the eight left-XOR residues
  partition the ordered meet-in-the-middle domain. Across these shards,
  48,631,396,138 ordered budget-compatible pairs were counted and
  1,365 quotient mean checks found no survivor. The mean-check sum may
  repeat physical orbits between shards; it is not a unique-orbit count.
* Chart 4, twelve corrections, weight 88: 127,380,272,572 ordered
  budget-compatible pairs; zero pass the palette test. No survivor.
* Chart 3, twelve corrections, replay control: raw right leaves
  fell from 346,247,902 to 79,908,758; all paired, palette, phase,
  pin and physical mean counters matched. The 310 mean checks passed
  the differential with zero survivors in both runs. This is the same
  scope as in the initial report, not an additional exclusion.

## Rule and Lean scope

Precompute reachable suffix XOR buckets at each exact remaining size and
exact outside-point count. Leaving a point out keeps all three quantities
unchanged; taking it decrements size, subtracts outside cost and XORs in
the point. For the first right point and each outside budget, index which
left XOR buckets contain an eligible earlier left row. Reject a right
prefix only if no suffix count gives an intersection. Ignoring signs in
this feasibility gate enlarges the reachable set and does not discard a
signed witness.

`RightSuffixGate.lean` proves both directions of the abstract list
recurrence and the rejection implication in Lean 4.34.1 with
`--trust=0 -DwarningAsError=true`. The three stated theorems use only
`propext` and `Quot.sound`. It does **not** prove the C++ bitmap
implementation, symmetry reduction, full search or conjecture.

## Replay

Use the representative files and original sources described in the
initial replay report. Unpack those first and replace the driver with the
version in this checkpoint; place the additional scripts and C++ source in
the same workspace. Keep the original three downstream binaries and
compile the added C++ source with assertions enabled:

```sh
g++ -O3 -std=c++20 m31-right-xor-gate.cpp -o bin/m31-right-xor-gate
bash run-sharded.sh 3 10 82 8
python3 audit-shards.py 3 10 8
bash run-local.sh 4 12 88 0 1 m31-right-xor-gate
bash run-local.sh 3 12 82 0 1 m31-right-xor-gate
```

All eight terminal records and the two unsharded records are in
`min11-xor-first-terminal-records.txt`. This is exact external
computation, not Lean certification of any chart exclusion.
