# Exact low-stabilizer inventory and a projected-gate benchmark

This is a census of the nonconcentrated four-plane Tomar pencil
two-zero layer, not a census of realized planes. A packet stabilizer
means the subgroup of the 1,296 zero relabelings fixing the unordered
three-packet partition. Full chart orbits additionally identify
compatible plane-label permutations and depth-two twin names.

| Zero stabilizer | Packet orbits | Full chart orbits | Raw placements at representative masks | Largest packet chart count |
|---|---:|---:|---:|---:|
| 1 | 223,510 | 3,095,136 | 12,380,544 | 7,776 |
| 2 | 2,847 | 62,643 | 493,448 | 2,616 |
| 3 | 101 | 2,486 | 26,696 | 1,168 |
| 4 | 170 | 12,435 | 192,328 | 5,940 |
| ≥6 (previously closed) | 66 | 5,100 | 587,664 | 978 |

There is no missing stabilizer size five because stabilizer order
divides 1,296. The totals below six are 226,628 packet and
3,172,700 chart orbits, matching the previously verified full
226,694 and 3,177,800. The trivial stabilizer contributes about
97.56% of the charts below six. Raw placements are summed once over
canonical packet representatives before the full chart quotient.
They are neither labeled zero packet counts nor counts of ambient
one-zero extensions. INVENTORY.log also gives zero-orbit-weighted
packet totals by stabilizer, and separate each high stabilizer row.

## Exact replay

inventory.js instruments the previously exact two-zero canonical
census by retaining the independently computed Burnside chart
count and literal count stratum by stratum. It retains the prior
global assertions. For zero stabilizer one, a second count identity
is immediate: only the four Klein-four-compatible plane actions
remain, and each nonidentity transposes some ordered grid whose
two partitions differ. The action is free, so dividing its raw
count by four must give the exact chart count. The whole row
checks that identity. Lower sizes and arithmetic also have ordinary
Lean controls.

The complete order-three stratum is a tractable pilot. Both
projected scripts independently rebuild the explicit chart orbits
before testing. The optimized version caches each packet's ordered
grids and tests six unordered lines modulo chart automorphisms.
The older script visits directed line orbit representatives.
Orientations give the same necessary support test by keeping
ambient exterior block identities and forgetting singleton
identities: both views use the same 36 points off the shared line.
Both sources do exact negative row-set crosschecks using the
first-uncovered-zero enumerator. The scripts agree on every
excluded chart ordinal: 10 chart orbits, comprising two entire
packet orbits, while the remaining 2,476 pass projected support.
This is not a statement that those 2,476 charts have an affine
extension or a resolution.

## Resource measurements and limits

Under overlapping local workloads, the noncached directed run used
68.71 user CPU seconds, 89.21 wall seconds and peak Node RSS about
219 MiB. The six-line cached replay used 12.25 user CPU seconds,
26.37 wall seconds and peak RSS about 196 MiB. It tests only 13,348
line representatives versus 26,684. These are observations on this
specific 2,486-chart scope, not a general speedup or a population
estimate. The exact standalone support yield here is 10/2,486.

For planning only, at 12.25 user seconds per 2,486 charts the
projected step would take about 1 minute of CPU on stabilizer four,
5 minutes on stabilizer two, or 4.2 CPU hours on stabilizer one,
before affine work and without extra group/canonicalization cost.
These figures are not upper bounds: local row branching, groups
and affine exterior counts vary across strata. In the trivial
stratum, do not rediscover each zero stabilizer by scanning the
whole 1,296-element group per packet: reuse the certified census
knowingly, audit selected chunks independently, and split work
by exact packet+chart identifiers rather than treating packet
count as workload. Projected support cannot substitute for the
concrete affine/cover gate.

Reproduce with Node.js, Python 3 and Lean 4.27, no dependencies:
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node inventory.js | diff -u INVENTORY.log -
  node project3.js INVENTORY.log | diff -u PROJECT3.log -
  node project6.js INVENTORY.log | diff -u PROJECT6.log -
  python3 compare_project.py | diff -u COMPARE.log -
  lean InventoryTotals.lean | diff -u LEAN.log -
Timing/memory diagnostics go to stderr and are not compared.

[Prior pencil census and symmetry in PR #165](https://github.com/derekblair/math-proofs/pull/165);
[Tomar's geometry](https://hexagonmath.org/pdf/2611.00389v1).
