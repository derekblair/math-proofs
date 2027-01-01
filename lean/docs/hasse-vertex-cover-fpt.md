# Counting linear extensions by Hasse vertex cover

[Paper](../../preprints/hasse-vertex-cover-fpt/paper.pdf) · [Research report](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md) · [Verification](../../VERIFY-187.md) · [Declaration audit](../HasseCoverAudit.lean)

The input contains a unary header and the strict comparison matrix on
$n$ labels. Its length is $L=n^2+n+1$. The parameter $k$ bounds the
size of a vertex cover of the Hasse graph. The machine receives neither
a cover nor the bound.

## Where the machine theorem is proved

The standalone report modules use `HasseCounting.Stack.SampleSweep`
for the two controllers. The [target](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/VertexCoverFPTTarget.lean)
defines the input, extension count and bit-time specification.

| Question | Lean entry point | What it establishes |
| --- | --- | --- |
| What word is returned? | [`Exec.countBits_exact`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) | Evaluating the encoded input gives the exact count in binary. |
| Which machines meet the bound? | [`commonTime` and `commonCountingFPT`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCommonTime.lean) | Fix either machine before quantifying over inputs. Both have binary alphabets and the same primitive-recursive multiplier in $C(k)(L+1)^4$. |
| What does the adaptive branch cost? | [`proper_machines`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProperClock.lean) | For a proper nonempty core of size $h$ and $q$ compatible orders, it takes $q(3h+5)$ extra transitions. |
| Can the exponent drop? | [`oneEdge_lower`, `paired_degree` and `adaptive_degree`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineDegree.lean) | The least natural exponent is four for each of these machines. One edge and isolated labels suffice for the lower bound. |

The [tranche 96 receipts](../../VERIFY-187.md#all-input-machine-checks)
cover the all-input theorem. Its proof does not require numerical
clocks for individual one-edge examples.

## Empty input

[`EmptyPaired.execution` and `continuous`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchPaired.lean)
give the metered execution and a linked trace through first halt.
The output is one. The theorem `probe_iff` locates each configuration
in all 196 probe intervals by its unique clock. The
[boundary table](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-empty-input-from-header-to-halt)
connects entry, width, samples, reconstruction and readout.

Physical replay is a separate experiment. The [live interpreter](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py)
can run a selected probe from the caller's actual tapes and use its
native returns inside a grouped run. [Probe 47](../../VERIFY-187.md#probe-47-and-restart-36)
used calculated slice entries. [Probe 49](../../VERIFY-187.md#serial-probe-49-and-restart-37)
carried the returned tapes forward through all 56 slices. The
[first point move](../../VERIFY-187.md#both-legs-of-the-first-moveword)
also carried the returned heights through both transfers and both
empty tests. [Probes 50 through 57](../../VERIFY-187.md#probes-50-51-53-54-55-and-57)
and [58, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 81, 82, 83, 85, 86 and 87](../../VERIFY-187.md#probes-58-59-61-62-63-65-66-67-69-70-71-73-74-75-77-78-79-81-82-83-85-86-and-87)
each passed the live tapes down all 56 slices. Entry was grouped and
control shared. A continuous physical run remains open. The
[coverage record](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#individual-coverage-in-tranche-115)
counts only observed positions. [Probe 89](../../VERIFY-187.md#probe-89-and-restart-67)
closed the subtraction in sample 22. [Probe 90](../../VERIFY-187.md#probe-90-and-restart-68)
and [probe 91](../../VERIFY-187.md#probe-91-and-restart-69) closed its first
rewind and comparison. [Probes 93 through 95](../../VERIFY-187.md#probe-95-and-restart-72)
closed the remaining interiors in sample 23. [Probe 97](../../VERIFY-187.md#probe-97-and-restart-73)
closed the subtraction in sample 24. [Probes 98](../../VERIFY-187.md#probe-98-and-restart-74)
and [99](../../VERIFY-187.md#probe-99-and-restart-75) closed its first rewind
and comparison. [Probes 101](../../VERIFY-187.md#probe-101-and-restart-76),
[102](../../VERIFY-187.md#probe-102-and-restart-77) and
[103](../../VERIFY-187.md#probe-103-and-restart-78) closed the second
rewind, subtraction and first rewind in sample 25. The
[first point copy](../../VERIFY-187.md#first-point-copy) covered
the fork and both restores. [Probes 105 through 107](../../VERIFY-187.md#reproducing-restarts-79-through-81)
closed the remaining scheduled interiors in sample 26. The
[product checks](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_product_probe.py)
used the recovered operands and clock to check a forward scan and
a rewind after 49 divisions. [Probes 109 through 111](../../VERIFY-187.md#reproducing-restarts-82-through-84)
closed the remaining scheduled interiors in sample 27.
[Probes 113 through 115](../../VERIFY-187.md#reproducing-restarts-85-through-87)
did the same for sample 28 and [117 through 119](../../VERIFY-187.md#reproducing-restarts-88-through-90)
for sample 29. [Probes 121 through 123](../../VERIFY-187.md#reproducing-restarts-91-through-93)
finished the scheduled interiors of sample 30.
[Probes 125–127, 129–131 and 133–135](../../VERIFY-187.md#reproducing-restarts-94-through-102)
finished the scheduled interiors of samples 31, 32 and 33.
[Probes 137 through 139](../../VERIFY-187.md#probe-139-and-restart-105)
and [141 through 143](../../VERIFY-187.md#probe-143-and-restart-108)
did the same for samples 34 and 35.
[Coverage at restart 108](../../VERIFY-187.md#coverage-and-next-job-after-restart-108)
reaches 233,710,875,891,522,653 positions with 72,870 gaps.
The [reverse audit](../../VERIFY-187.md#reverse-audit-through-restart-108)
used 840 new native sample returns and 6,776 reconstructed ones.
Both stops at all 103 published restarts and both original orders
matched. Reconstructing earlier inputs adds no physical observations.

## One edge

* [`Segment.three_threshold`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeThree.lean)
  bounds the inspection term without evaluating it. On three labels
  the first sufficient power of two for both programs is $2^{2472}$.
* [`Segment.edge_power_replays`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReplay.lean)
  uses the fixed charge and a bound of seven words per mask. Its
  390-module scope omits both long grid reductions and the 64 groups.
  The [numerical check](../../VERIFY-187.md#doubling-budgets-before-grid-reductions)
  recovered exponents 2,472, 3,468, 3,470 and 3,472 on three through
  six labels for both machines. The [508-module audit](../../VERIFY-187.md#first-audit-on-bakkie-in-tranche-113)
  verifies all four thresholds.
* [`Minor.Fixed.visits_per_point`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeWindows.lean)
  counts the 26,025 visits without either batch table. In the same
  module, `Segment.edge_grid_windows` identifies the four grid
  predictions from [133 low bits](../../VERIFY-187.md#four-inspection-sums-from-133-bits)
  in total. `Segment.edge_budgets_of_windows` gives all eight
  budgets from that premise. The [width search](../../VERIFY-187.md#testing-every-distribution-of-132-bits)
  establishes minimality numerically for these inequalities when
  each reading is a single low word.
  Of [34 minimum splits](../../VERIFY-187.md#all-minimum-width-allocations),
  only two have every width at most 49.
* [`Segment.edge_high_digits`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeReadings.lean)
  fixes all but the last 22 decimal digits of both halt times at
  each size. In the same module `edge_clock_test` proves that
  [four residue matches](../../VERIFY-187.md#low-bits-of-the-actual-halt-times)
  on actual clocks are equivalent to all eight exact budget statements.
  The choice of machine can vary with the size. The [reading audit](../../VERIFY-187.md#audit-of-the-reading-test)
  verifies the original tests. The [split test](../../VERIFY-187.md#selecting-129-clock-bits)
  uses 129 bits in all. `Stack.edge_split_windows` recovers the
  inspection tests and `Segment.edge_split_clock_test` transfers
  them to the actual halt times. The matches remain open.
* [All 256 visit batches](../../VERIFY-187.md#all-256-visit-batches)
  passed. `edge_prediction_3` through `edge_prediction_6` give exact
  halt budgets in terms of the same unknown sum. `edge_leading`
  drops just the last 16, 15, 15 and 16 decimal digits respectively.
  [`edge_residues_49`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePrefixes.lean)
  uses the visit bounds. [`edge_residues_48`](../../VERIFY-187.md#counting-by-determinant-order)
  also uses the determinant orders. For any one of the eight clocks,
  agreement modulo $2^{48}$ is equivalent to the common remainder
  equality needed by `edge_absolute_predictions`. This is a proved
  equivalence. The observation remains open.
* [All 256 tail batches](../../VERIFY-187.md#both-grids-and-a-46-bit-test)
  passed. [`edge_remainder_iff`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRemainder.lean)
  reduces the missing equality to 37,278,589,560,845 set bits on
  612,032,081,495 positive values. [`edge_bit_test_iff`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePacked.lean)
  gives the same target with packed arithmetic at any block size.
  [`edge_residues_46`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeTailBounds.lean)
  uses the sum of all field widths to lower the modulus to $2^{46}$.
  `edge_leading_3` fixes one more leading digit on three labels.
* [`edge_first_window`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePrefixes.lean)
  reduces the four inspection tests to the first one after
  the visit check. `edge_windows_iff` identifies their conjunction
  with the common remainder equality. The [proposed exact proof](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean)
  uses that equivalence to supply `edge_grid_residues` from
  `edge_remainder_exact`.
* In [`Minor.Tails.Balance`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeBalance.lean),
  `count_split` separates 5,725,672,701,952 set bits by
  [pairing digits](../../VERIFY-187.md#a-45-bit-test-from-balanced-digits).
  `residual` counts the higher bits on the seven complete blocks
  and the full suffix of each job. `edge_residual_iff` would
  reduce the grid tests to a residual sum of 31,552,916,858,893.
  `edge_positive_residue` would instead test $Q\bmod 2^{45}$.
  Here $Q$ counts all set bits on the positive tails.
  `edge_leading_4` and `edge_residues_45` would fix 1,030 leading
  digits on four labels and reduce the eight predictions to the
  low 45 bits of any one clock. The [422-module scope](../../VERIFY-187.md#tranche-112-static-checks)
  includes both grid checks and excludes all 64 groups. All these
  new Lean results are **UNVERIFIED**.
* [`Block252.sum_eq`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeValue252.lean)
  at 16 and [`Block252.total`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRange252.lean)
  give **6,150,368,727** set bits in one degree-six job. See the
  [tranche 97 checks](../../VERIFY-187.md#tranche-97-lean-checks).
  The new [`row252`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
  identifies that sum with `Job.count` on the singleton batch and
  supplies `Span 252 1 6150368727`. Joining the three empty batches
  gives [`span63`](../../VERIFY-187.md#certificate-group-63).
* [`span62`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof62.lean)
  checks 160 slices and gives another 55,500,230,926 set bits.
  [Joining the two spans](../../VERIFY-187.md#batches-248-through-255)
  gives 61,650,599,653 set bits across the last eight batches.
* [`span15`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof15.lean)
  checks 816 slices across batches 60 to 63 and gives 237,597,514,929
  additional positive set bits.
* [`span30`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof30.lean)
  verifies 245,546,362,834 set bits across batches 120 to 123.
  [Nine certificates](../../VERIFY-187.md#certificate-group-30) account for
  824,079,416,204 positive set bits in total.
* [`Sparse.checked`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSparseRows.lean)
  checks both tables over the four batches of each of eight groups.
  [`Sparse.charge_eq`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeSparseCosts.lean)
  combines those rows with a positive bit subtotal. For
  [group 31](../../VERIFY-187.md#from-positive-bits-to-signed-inspections)
  this gives 111,143,300,101 inspections at 321 bits over the common
  retained points, counting the three pairs as well as the ten singles.
* [`Sparse.grid_partition`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeGridShares.lean)
  splits the four full-width inspection sums into 64 group contributions.
  [`Sparse.portion_eq`](../../VERIFY-187.md#full-width-inspection-costs-by-group)
  accounts for the first point, extra endpoints and all replicated sign
  bits in any of the eight groups given its positive certificate.
  The [eight-group calculation](../../VERIFY-187.md#eight-groups-and-the-four-grids)
  uses the [seven earlier spans](../../VERIFY-187.md#seven-groups-and-the-remaining-clock-tests)
  and group 15. The totals are **578,533,053,370** positive set bits
  and **1,381,072,007,314** short-width inspections. The four residue
  tests in this decomposition still include group 30 among the
  other 56 groups.
* [`certify`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeCertificates.lean)
  now checks the fit of the single codes in each ordinary row.
  This removes the visit and tail reductions from the imports of the
  positive sum. [`split_remainder`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRemainder.lean)
  still needs both to price all nonlinear visits.
* The [64 certificate groups](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean)
  feed `positive_bits`, then [`edge_tail_exact` and `edge_grids_exact`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean).
  That complete Lean reduction is **open**. The [scalar computation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_scalar.py)
  matched [all 159,520 distinct slices](../../VERIFY-187.md#direct-signed-inspection-count)
  and all four grid predictions numerically.

The [256-bit count](../../VERIFY-187.md#the-whole-positive-total-in-one-word)
runs the same backward differences modulo $2^{256}$. No job polynomial
reaches bit 218 at its right end, so the counted word is the whole
value: **37,278,589,560,845** set bits, with the low half equal to the
**33,825,839,405,707** ones of the 128-bit count. Every job total
equals its certificate amount, and the inspection interval is the
single point that reproduces every digit of each prediction for three
through six labels on both machines. This agreement is numerical.
Checking [each slice separately](../../VERIFY-187.md#counting-at-individual-slice-boundaries)
gave 4,497,133,635,836 set bits in degrees two and six together,
including repeated jobs. The [remaining three degrees](../../VERIFY-187.md#backward-counts-for-the-middle-degrees)
gave 32,781,455,925,009 bits in 132,800 more distinct slices. Every
one of the 159,520 distinct slices also passed an integer sum check
using forward differences at its left endpoint.
The [packing check](../../VERIFY-187.md#two-projections-of-every-packed-slice)
matched the sum and alternating sum of the fields of every slice.
It used the geometric initializer modulo both neighbors of the field
radix and checked the results by summing even and odd indices separately.
For [the final slice of every job](../../VERIFY-187.md#exact-packing-in-the-last-slice-of-every-job)
a binomial expansion at the exact field widths reproduced all proposed
counts. Those slices give 2,427,272,906,691 bits with repetitions.
The [remaining 149,550 distinct slices](../../VERIFY-187.md#exact-packing-across-all-slices)
gave 34,851,316,654,154 more bits. The [packed computation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_sweep.py)
uses one forward difference table per job across fifteen slices.
All 65 generated Lean sources matched. Kernel verification of the
64 groups remains open.

The [signed batch check](../../VERIFY-187.md#signed-batches-and-the-one-edge-predictions)
expands the last column of each minor and matches the signs and
multiplicities before pairing. The 256 rows give 189,863,551,316,776
common inspections using the submitted counts. The proposed Lean
step [`edge_tail_split`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeInspections.lean)
applies the affine split to the left side only. The unchanged sum
on the right still prices the nonlinear case.

The proposed [`cancel_sum`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeCancellation.lean)
keeps a positive code available for earlier negative partners.
Its proof needs only preservation of the total price. The
[ordered check](../../VERIFY-187.md#signed-representatives-in-mask-order)
confirmed the same pairs and singles on the actual batches. All
7,776 signed representatives passed the numerical counterpart of
[`Dyadic.valid`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePairCodes.lean).
The clipped depths sum to 1,999,517,823,491, leaving 149,623,119,670,333
inspections for the pairs. The [combined audit](../../VERIFY-187.md#certificate-group-63)
verifies `cancel_sum` and `batch_split`. The numerical totals for
the representatives still need Lean verification.

## Declaration audit

The [driver](../HasseCoverAudit.lean) requests 4,723 axiom reports,
including all 4,359 public proofs identified by the source scan.
The [log check](../../VERIFY-187.md#matching-source-declarations-to-modules)
compares 8,948 named source declarations with the owner, theorem status
and axioms recorded for compiled constants. The
[488-module receipt](../../VERIFY-187.md#tranche-97-verification-totals)
was extended to [512 modules](../../VERIFY-187.md#batches-248-through-255),
with 3,662 named reports and only the three standard axioms. All three earlier
[fingerprints](../../VERIFY-187.md#rechecking-prior-receipts) match.
The two tranche 104 queues chained 334 and 351 modules in overlapping
orders. The 265-module driver reported only standard axioms. Its
log also passed the [stricter ownership check](../../VERIFY-187.md#checking-the-recursive-exclusions)
for both names in each of the 54 recursive exclusions.

[Tranche 105](../../VERIFY-187.md#tranche-105-on-nibbles) addressed the
original fourteen proof failures and the latest errors in
[`HasseAffineRun`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineRun.lean),
[`HasseRestoreWindow`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRestoreWindow.lean),
[`HasseWidthResume`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthResume.lean)
and [`HasseWitnessCompact`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessCompact.lean).
The [static review](../../VERIFY-187.md#static-review-of-the-skipped-proofs)
matched all 621 public proofs in the 245 skipped importers to driver
requests and found a reserved word and shadowed names in 15 files.
The 12 GiB lane blocked a fresh `-M24576` build on resume.
[Tranche 113](../../VERIFY-187.md#tranche-113-on-bakkie) resumed with 48 GiB on bakkie.

| [Serial queue](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue.py) order | First scheduled audit without optional prefixes | Later checks |
| --- | --- | --- |
| [Default](../../VERIFY-187.md#coverage-of-the-declaration-audit) | 836 modules before the 64 certificate groups | Positive sum at 901, exact clocks at 902 |
| [`--defer-batches`](../../VERIFY-187.md#audits-before-visits-and-before-tails) | 824 modules with 4,576 named requests before `HasseEdgeVisitChecks` | 831 modules with 4,627 requests and 29 typed examples before `HasseEdgeTailChecks`, then the default scope at 836 |
| [`--grid-last`](../../VERIFY-187.md#running-both-grid-reductions-last) | 824 modules with eight typed examples before the certificate groups | Positive sum at 889 with 73 examples, visit branch at 896 with 29 examples, exact clocks at 902 |
| [`--counts-first`](../../VERIFY-187.md#separating-the-positive-sum-from-the-grid-checks) | 363 prerequisites of the 64 groups | Positive sum at 428, exact clocks at 497 |

The [current driver hashes](../../VERIFY-187.md#tranche-115-static-checks)
include the four inspection tests and the 49-, 48-, 46- and 45-bit clock
tests. Each order finishes with the same 902 modules and 51 typed examples.
With `--milestones` the queue also checks typed `Span` examples after
1, 2, 4, 8, 16, 32 and 64 groups and the joined sum. The numerical
check covers all 161,712 slice entries with repetitions. The first
three counts-first audits passed on bakkie, covering 363 prerequisites
and groups 63 and 62. [Five new groups](../../VERIFY-187.md#five-new-certificate-groups)
bring the total to seven. The order and restart tests use synthetic logs.
The [510-module audit](../../VERIFY-187.md#seven-groups-and-the-remaining-clock-tests)
and the earlier 512-module audit agree in their overlap. Together
they covered 520 distinct modules.

The [first deferred stage](../../VERIFY-187.md#auditing-all-824-modules-before-the-batch-checks)
passed on all 824 modules with eight typed examples. Adding
[group 15](../../VERIFY-187.md#certificate-group-15) gives a joint
audit of 825 modules and 4,577 named reports. Adding the earlier
groups, group 30 and the [visit and tail audits](../../VERIFY-187.md#all-256-visit-batches)
brings coverage to 844 distinct modules. The 58 remaining modules
are 55 group proofs, the balanced digit proof, the positive total and
the exact clocks.
