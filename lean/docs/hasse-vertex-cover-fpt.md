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
can consume native returns inside a grouped run. The [coverage record](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#individual-coverage-in-tranche-98)
counts only observed positions and lists the remaining gaps.

## One edge

* [`Segment.three_threshold`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeThree.lean)
  bounds the inspection term without evaluating it. On three labels
  the first sufficient power of two for both programs is $2^{2472}$.
* [`Block252.sum_eq`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeValue252.lean)
  at 16 and [`Block252.total`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeRange252.lean)
  give **6,150,368,727** set bits in one degree-six job. See the
  [tranche 97 checks](../../VERIFY-187.md#tranche-97-lean-checks).
* The [64 certificate groups](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean)
  feed `positive_bits`, then [`edge_tail_exact` and `edge_grids_exact`](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean).
  That complete Lean reduction is **open**. The [scalar computation](../../research/reports/2026-11-29-hasse-vertex-cover-fpt/check_edge_scalar.py)
  matched [all 159,520 distinct slices](../../VERIFY-187.md#direct-signed-inspection-count)
  and all four grid predictions numerically.

The [audit plan](../../VERIFY-187.md#two-stages-of-the-declaration-audit)
shows how to check 830 modules before the long reductions and all
896 afterwards. The [488-module receipt](../../VERIFY-187.md#tranche-97-verification-totals)
is the last combined Lean result. The plans themselves give no new
Lean verification.
