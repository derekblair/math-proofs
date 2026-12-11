# Rank-six class-zero count fourteen, quota two excluded

No rank-six class-zero short side of size 14 with exactly two
occupied centered-zero sites can complete in the minimum-cut-eight,
25-point, weight-136, half-distance-158 chart. Quota one and other
charts remain open. This is an exact computational result for
one restricted chart, not an end-to-end Lean result or a solution
of the balanced-nine nonlinearity problem.

## Exhaustive modes and fixed-side banks

There are 150 canonical direction/split modes. Independently
replayed integer moment and congruence certificates exclude 22.
The paired-palette quotient search and exact sheet lift seal all
120 remaining interior modes. All eight transverse modes use
literal enumeration of their smaller signed half and independent
quotient-linear orbit re-expansion of that half.

A parity-bucket posting index handles the harder joins. Once a
fixed side and a signed choice of zero sites are specified, the
mod-four palette condition fixes the XOR and negative-sign parity
of the variable nonzero sites. Exact positive-count postings at
selected frequencies give necessary candidate masks. All 64 paired
frequencies, the exact alignment, and the quadratic bent-phase and
signed-pin conditions are checked after this prefilter. The largest
bank, with 95,548,245 eight-point choices, is partitioned into four
disjoint parity shards, covering all 6,072 signed-zero queries.

For the p=7, a=0 case, independent cardinality branching agrees on
58 pins from four nonempty fixed-bank controls. Two independently
implemented signed orbit expansions agree on all 2,943,360 raw pins
in that case. For p=9, a=2, the same nonempty control checks 40 pins
across three fixed banks. For p=9, a=1, the posting search and an
independent stabilizer-quotiented cardinality branch agree on the
entire set of 877,392 re-expanded pins. Their counts before
expansion differ, as expected when the latter branches only on
one signed-zero choice per stabilizer orbit.

## Final audit

All 7,288,766 raw signed pins pass the exact integer Walsh,
quadratic phase, capacity, support and sign checks. There are
2,631,230 interior and 4,657,536 transverse pins. The terminal
bank is built from the per-mode orbit representatives, then
independently checked against every raw pin. The independent
check confirms exhaustive coverage and disjointness.

Both opposite solvers agreed in all 16 shards: 135,658 signed orbit representatives, 159968 tests, and zero completions.

## Replay

Strip the m25-r6- filenames' prefixes. Use the prior q3 report
for the exact integer Walsh checker, q0/size-16 for the independent
signed orbit checker, and the earlier base, linear group, and
join/lift/opposite solvers. Build C++20 sources with -O3 -mpopcnt;
build the signed orbit checker with -DPIN_SIZE=14.

1. Run run-k14-q2-after-verified-screen.sh for the certified
   screen and all 120 surviving interior modes.
2. Run run-k14-q2-build-banks.sh for the eight fixed-side bank
   partitions and the independently constrained p=13 case.
3. Run run-k14-q2-joint-branches.sh '9 0' '9 1' '11 0' '11 1'
   '11 2'. This supplies four cases and a full independent control
   for p=9, a=1.
4. Run run-k14-q2-posting-banks.sh for p=7,a=0, p=9,a=2, and the
   four independently partitioned posting shards for p=9,a=1.
5. Compare the two fully expanded p=9,a=1 pin sets. Run
   gather-k14-q2.sh then run-k14-q2-final.sh.

The attached manifests record per-mode terminal counts and SHA-256
values for deterministic replay streams. No new asymptotic result
for the general problem is claimed.
