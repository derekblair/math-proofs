# Rank seven, count 11: the final two active slots

In the 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the two normalized slots `(q,p,a,z,h) = (4,10,3,7,1)` and
`(4,10,3,67,1)` have no extensions. This is an external exact
computation under the earlier signed cut reduction, not a Lean proof.
The full count-11 bank still needs its combined opposite-side replay.
The full conjecture remains open.

The inactive half has just one attainable signed row in each slot.
With its spectrum fixed, the signed palette gives each active quadratic
phase a scalar menu at each coordinate. The 144 stabilizer actions
preserve the fixed row and transport all scalar menus, including the signs
on paired coordinates. The quadratic phase census covers all 4,194,304
patterns per slot, partitioned into 39,808 and 40,728 orbits respectively.
Bentness and three separate integer moment feasibility tests leave 4,021
and 4,129 phase representatives.

Write the active spectrum as `U=L+8T`, where `L` is the low menu
choice and the Boolean row `T` selects high choices. For the 10 occupied
sites, the squared norm is 640, alignment with the centered chart is
896, and signed phase mass is 80. For each possible signed occupancy at
the spatial origin, inverse Walsh integrality fixes the size of `T`.
Its single-coordinate counts are determined modulo four and its pair
counts modulo two. These conditions follow from
`H(T)= -H(L)/8 mod 8` at the origin, single basis vectors and their pair
sums, with `H` the unnormalized Walsh transform. The two parts of the
meet-in-the-middle table also match exact moment sums and the two
phase-sign cardinalities. Every matching inverse transform is checked
against the prescribed sign and support, not accepted on residues alone.

| Radical character | Exact lift branches | Packed matches | Admitted local pins | Final opposite-side survivors |
|---|---:|---:|---:|---:|
| 7 | 7,907 | 2 | 2 | 0 |
| 67 | 8,117 | 3 | 3 | 0 |

The coverage audit validates every consecutive shard, local branch number,
terminal tally and signed pin format. A separate audit bounds exact packed
left moments before encoding; no valid left key reaches the reserved
sentinel or exceeds its fields. The five pins pass a direct independent
Walsh check and each requires one opposite-side test. Both opposite-side
implementations reject all five.

Concatenate [part 0](m25-r7-k11-modular-part-00) and
[part 1](m25-r7-k11-modular-part-01) and base64-decode.
Gzip SHA-256: `115bfa7990fe1b265b207a7382a40a0a41ebf22c423f0b64b5fcae8c356ab212`.
After extraction, run `bash replay-modular.sh`. The fixed rows, phase and
lift generation, and packed-key audit were separately rebuilt in a clean
staging tree. All exact lift shards and both final checkers ran in the
live campaign; the extracted archive has not separately rerun all shards.
