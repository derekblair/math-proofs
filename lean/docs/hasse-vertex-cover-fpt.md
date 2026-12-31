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
[coverage record](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#individual-coverage-in-tranche-104)
counts only observed positions. The [reverse check](../../VERIFY-187.md#reproducing-restart-66)
reconstructs both stopping points of all 61 published restarts.

## One edge

* [`Segment.three_threshold`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeThree.lean)
  bounds the inspection term without evaluating it. On three labels
  the first sufficient power of two for both programs is $2^{2472}$.
* [`Block252.sum_eq`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeValue252.lean)
  at 16 and [`Block252.total`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRange252.lean)
  give **6,150,368,727** set bits in one degree-six job. See the
  [tranche 97 checks](../../VERIFY-187.md#tranche-97-lean-checks).
  The new [`row252`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeProof63.lean)
  identifies that sum with `Job.count` on the singleton batch and
  supplies `Span 252 1 6150368727`. This step is **UNVERIFIED**.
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
through six labels on both machines. This is a numerical identity with
the scalar count, not a Lean proof.

## Declaration audit

The [driver](../HasseCoverAudit.lean) requests 4,695 axiom reports,
including all 4,331 public proofs identified by the source scan.
The [log check](../../VERIFY-187.md#matching-source-declarations-to-modules)
compares 8,815 named source declarations with the owner, theorem
status and axioms recorded for compiled constants. The
[audit plan](../../VERIFY-187.md#coverage-of-the-declaration-audit)
checks 830 modules before the long reductions. Optional stages check
typed `Span` examples after 1, 2, 4, 8, 16, 32 and 64 groups, then
`positive_bits` in module 895. The complete driver adds the final
clock module and checks 38 typed examples. These new Lean checks are
**UNVERIFIED**. The [488-module receipt](../../VERIFY-187.md#tranche-97-verification-totals)
remains the last combined Lean result. On nibbles the
[pinned compiler](../../VERIFY-187.md#fresh-lean-under-the-12-gib-cgroup-in-tranche-104)
chained 351 of the 369 prerequisites with only the standard axioms in
their local reports. The 352nd, `HasseEdgeDrainBounds`, needs more than
the 12 GiB lane holds and was stopped; it is in no earlier receipt. A
[default-order queue](../../VERIFY-187.md#the-default-order-queue-and-the-first-stage-driver)
then ran the `PrefixAudit265` stage driver, the first on that host, with
2,682 named axiom reports on 265 modules including both all-input
machine theorems and only the standard axioms; two further runs repeated
the driver and stopped at three latent compile failures, in
`HasseSiteFrame`, `HassePackedStep` and `HasseStepOverlay`, all fixed
and verified by standalone builds. A [pre-scan](../../VERIFY-187.md#the-pre-scan-after-step-335)
of the remaining default order then reached 248 of 488 modules and
found fourteen genuine proof errors, in `HasseSiteProjection`,
`HasseStepRestore` and twelve others, that with their importers block
230 of the 830 modules of the independent scope until repaired.

The [alternative order](../../VERIFY-187.md#checking-the-bit-total-before-unrelated-imports)
uses `--counts-first`. It starts with the 369 prerequisites of the
64 certificate groups. The positive sum comes at 434 and the eight
exact clock examples at 494. The last 402 modules bring the final
scope to the same 896 modules. This changes when a compiler can
report each result. All 161,712 slice entries still require proof.

The [source comparison](../../VERIFY-187.md#matching-the-earlier-audit-to-current-sources)
matched all three earlier fingerprints. The default order can audit prefixes
of 265, 618 and 724 modules before the 830-module stage. The prefix
of 618 includes every module of the earlier receipt and 130 more.
The 12 GiB lane limit is below the `-M24576` cap; the queue's guard
refuses it, and a [launcher](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_clock_queue_host.py)
logs the limit in place of the guard while leaving every flag, receipt
and log check unchanged. The lane also enforces a 9 GiB `memory.high`;
a module above it pages to the host's swap rather than failing, so the
queue was stopped by hand once that module had 8.7 GiB in swap.
