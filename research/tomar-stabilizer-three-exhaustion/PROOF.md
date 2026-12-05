# Complete zero-stabilizer-three Tomar pencil exclusion

This excludes **all 101 canonical packet orbits with zero stabilizer
exactly three**, in the nonconcentrated four-plane pencil profile.
It is a separate lower-stabilizer stratum, not a result for sizes
one, two or four, or for the unrestricted pencil or ambient plane.

The independently enumerated chart and geometry counts are:

| Packet chart-count scope | Packets | Chart orbits | Pre-affine rejected | Affine-empty otherwise | Emitted normalized exteriors | Exterior support | Interior support |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2–22 | 86 | 438 | 10 | 357 | 723 | 686 | 37 |
| 48–152 | 14 | 880 | 0 | 844 | 60 | 60 | 0 |
| 1,168 | 1 | 1,168 | 0 | 1,114 | 76 | 76 | 0 |
| Total | 101 | 2,486 | 10 | 2,315 | 859 | 822 | 37 |

The ten pre-affine chart exclusions comprise all charts of
two packet orbits. Among the other 2,476 charts, 161 admit
affine solutions. No emitted exterior reaches a final
pair exact cover: all fail one of the two concrete support checks
already at the first shared line (0,1). This whole stratum accounts
for 26,696 internally normalized literal grid placements at
the representative packet labels, not a count of ambient designs.

## Exact scope and tests

The master inventory script enumerates the full nonconcentrated
canonical packet census and selects all records whose stabilizer
order is three. It computes Burnside counts at the chart layer.
The optimized projected program independently verifies the action
and explicit chart orbits for every packet, including those which
pass. The two-zero charts tested are the representatives under
packet zero relabelings and the compatible plane permutations,
with grid swaps when the corresponding depth-two roles swap.
The candidate exterior line test needs only the six unordered
shared lines, by the ambient block-partition reversal equivalence.
The optimized replay agrees with the twelve-oriented-line replay
on every excluded chart ordinal, with two independent projected
row enumerators on all negatives.

For each nonrejected chart the affine emitter enumerates all
eight signs with independent literal Latin-square exact cover
count checks. Every emitted exterior is then tested by the
same exact concrete tangent support logic as prior pencil work.
A missing exterior tangent cannot occur in any geometric row,
hence in no resolution. A candidate internal state needs each
of its nine specific internal tangents in the support union.
If no state on one side has all nine, no pair can resolve the
line. The separate geometric replay uses exact cover of 27
outside literal points, nine contact roles and two internal
roles; it compares every failed support vector and, on internal
failures, the individual supported internal identities. All
affine and geometry replay outputs are byte-identical. A
constructive PG control again yields three feasible pairs at
the control line.

## Replay

Run `./replay.sh` with Node.js and Lean 4.27 (set `LEAN` if needed).
The full census can be regenerated from the source in the master
inventory packet. Both independent computation modes must regenerate
the exact SHA-256 of each complete output log.
