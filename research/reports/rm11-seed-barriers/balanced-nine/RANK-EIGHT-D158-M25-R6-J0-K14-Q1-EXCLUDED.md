# Rank-six class-zero size fourteen excluded across all quotas

This report rules out quota one in the rank-six class-zero
minimum-cut-eight, 25-point, weight-136, half-distance-158 chart.
Together with the previously sealed quotas zero, two, three and
four, this excludes all short sides of size 14 in this chart.
It does not resolve other sizes, ranks, base classes or the
balanced-nine nonlinearity conjecture. This is an exact
computational exclusion, not an end-to-end Lean proof.

## Complete case split

The 145 canonical direction/split cases partition into 14
independent integer certificates, 122 remaining interior cases
and nine transverse cases. All interior searches seal negative.
For the transverse direction, a literal fixed-side bank and its
linear orbit partition suffice. Five modes use constrained
cardinality branching, with the variable signed-zero choices
partitioned by the stabilizer of the fixed side.

The other four modes have one signed-zero site on the variable
side. A parity bucket fixes the XOR of variable support locations
and their negative-sign parity. Selected-frequency postings
safely filter the resulting candidates. For the largest two
modes, four disjoint parity shards visit the entire 95,548,245
element nonzero-side bank. Each admitted pair is tested on all
64 frequencies, followed by the exact alignment, quadratic
bent-phase and signed-pin checks. In nonempty independent controls,
the cardinality branch and postings reproduce the identical
sets of 1,464, 64, 385 and 276 signed pins on the four modes.

## Independent full replay

The exact Walsh audit checked 15,595,832 signed pins: 1,499,096
interior and 14,096,736 transverse. The independent signed-orbit
check re-expands exactly that stream from 165,954 representatives.
Optimized and plain opposite solvers agree in every one of the 16
shards, rejecting all 202,288 final tests.

## Reproduce

Strip the m25-r6- prefixes. Use the base, symmetry group and
split-lift/orbit/opposite tools from the earlier rank-six reports.
Use the quota-three exact Walsh checker and the count-sixteen
signed orbit checker compiled with -DPIN_SIZE=14. Build C++20
sources with -O3 -mpopcnt. Then run:

1. run-k14-q1-after-verified-screen.sh
2. run-k14-q1-build-banks.sh
3. run-k14-q1-joint-branches.sh '13 0' '11 0' '11 1' '9 0' '5 1'
4. run-k14-q1-posting-branch.sh 5 0 4, then 7 0 1, 7 1 1,
   and 9 1 4.
5. gather-k14-q1.sh, then run-k14-q1-final.sh.

The attached ledgers give individual terminal counts and hashes
for deterministic replay. The experiment makes no general
asymptotic speed claim.
