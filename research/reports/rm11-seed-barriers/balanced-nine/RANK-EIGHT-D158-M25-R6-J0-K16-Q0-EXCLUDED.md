# Rank-six class-zero count sixteen, quota zero excluded

Restricted exact exclusion in the balanced-nine minimum-cut-eight,
25-point, weight-136, half-distance-158 chart. No rank-six class-zero
short side of size 16 entirely supported on nonzero centered sites
can extend to a completion. Positive zero quotas and other charts
remain open. This is not a Lean proof or a solution to the full
balanced-nine nonlinearity problem.

## Mode coverage and independent orbit replay

The quotient mode screen retains 81 canonical direction/split
modes: 77 interior and four transverse. The interior paired
palette join and exact sheet lift give 1,558,504 signed pins.
For transverse split sizes p in {7,9,11,13}, direct enumeration
of the smaller side and independent linear orbit re-expansion
cover 2,098 representatives. The constrained other side gives
128,652 more pins.

The exact integer-character audit checked each of the 1,687,156
pins. An independent signed orbit replay assigns each to exactly
one of 156,015 representatives. It replaces exhaustive shear
enumeration by equality of per-sign quotient masks and a small
linear system over GF(2). Equality of the quotient masks ensures
that the two layer assignments differ only by candidate swaps.
A site x at which a swap changes either sign mask prescribes
one equation in the seven shear bits, with coefficient row
x or 64 (bitwise OR). An inconsistent pair of prescribed swaps
is rejected before elimination. An exact solution is equivalent
to a legal shear for that linear image. The count-fourteen
quota-four control reproduced the exhaustive audit exactly.
This is an algorithm for this replay, not a claimed speedup
for general graph or orbit isomorphism.

Both opposite solvers agree on all 16 shards: 188083 tests, zero live completions.

## Reproduce

Use the earlier count-eighteen archive for the shared lift,
orbit and opposite solvers. Use the earlier count-fourteen
quota-zero archive for the direct checker and the count-twelve
archive for the 144-map quotient group. Strip m25-r6- prefixes.
Compile with C++20, -O3 and -mpopcnt, and compile
AuditSignedOrbitCoverageLinear.cpp with -DPIN_SIZE=16 as
AuditSignedOrbitCoverageLinear16. Then run:

1. bash run-k16-q0-projected.sh 81
2. bash gather-k16-q0-interior.sh
3. bash run-k16-transverse-banks.sh
4. ./AuditK16TransverseBanks tree/case-6-0.base
   k12-q0-mod16/linear-group.txt k16-q0-transverse
5. bash run-k16-transverse.sh
6. bash build-k16-q0-full-input.sh
7. bash run-k16-q0-fast-terminal.sh

Raw signed-pin stream SHA-256:
`325e12fa055d438bd5aef992cb22cb3f5f9ab26781c68d885f45f82fe10962ff`.
Canonical bank SHA-256:
`0e34c871c7f569d5a2e4c3e1a3471b4b3a4ac89e5c50b8c8345b568463ca35f8`.
