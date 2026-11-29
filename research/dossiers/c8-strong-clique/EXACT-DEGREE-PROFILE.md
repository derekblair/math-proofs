# Exact strong-clique profile of C8-free graphs

Let (M(Delta)) be the largest size of a strong clique of edges in a finite simple C8-free graph with maximum degree at most (Delta). Two edges are strong if they meet or an ambient edge joins two of their endpoints. The exact function is:

| Degree cap (Delta) | 0 | 1 | 2 | 3 | 4 | 5 | 6 | (Deltage7) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (M(Delta)) | 0 | 1 | 5 | 10 | 14 | 19 | 23 | (7Delta-21) |

This completes the numerical C8 profile related to [Cames van Batenburg–Kang–Pirot, Conjecture 7](https://arxiv.org/html/1903.06087). The conjectured expression is valid and sharp at caps at least seven. It fails even at cap six, when it gives 21. No priority claim is made. The full upper bound uses mathematical reductions and independently audited exhaustive replays, **not** end-to-end Lean. The attaining graphs at caps 3, 4, 5 and 6 are fully verified in Lean.

## Caps 0 through 4

At zero and one the upper bounds are immediate, and the edgeless graph and a single edge attain them. At cap two fix one edge in a nonempty strong clique. There are at most two other incident edges, and at most one further edge reached through each of those. Thus the clique has at most five edges. The five edges of a C5 attain the bound.

At degree three use the seven-vertex host with adjacency rows [22,41,41,70,97,22,24] (bit j denotes adjacency to j). All ten edges form the strong clique. At degree four use the nine-vertex host with rows [86,417,169,260,161,86,161,86,10]. Its strong clique consists of all 15 host edges except edge (3,8). The [Lean witnesses](C8SmallDegreeWitnesses.lean) check actual graph adjacency, maximum degree, edge cardinality and absence of a simple cycle of length eight.

For the caps three and four upper bounds, apply the [same matching-support reduction as at cap five](DEGREE5.md). A maximum matching of size at most two yields at most (2Delta+3) by ordinary matching augmentation. A six-edge matching is impossible because each exhaustive minimal skeleton has degree six. At matching sizes 3–5 the exact census is:

| Cap | Matching size | Feasible ambient charts | Relaxation reaches target | Exact survivors at target |
| --- | ---: | ---: | ---: | ---: |
| 3 (target 11) | 3 | 20 | 4 | 0 |
| 3 | 4 | 2 | 0 | 0 |
| 3 | 5 | 0 | 0 | 0 |
| 4 (target 15) | 3 | 72 | 37 | 0 |
| 4 | 4 | 237 | 4 | 0 |
| 4 | 5 | 1 | 0 | 0 |

The target is one higher than the claimed optimum. Reproduce with `bash matching-support/replay.sh --degree-three-four`; [log](matching-support/degree3-4-replay.log).

## Caps five and above

* [Degree five: 19](DEGREE5.md), with the 12-vertex Lean-verified witness and exact upper replay.
* [Degree six: 23](DEGREE6.md), with the [13-vertex Lean-verified witness](C8DegreeSixWitness.lean) and exact upper replay.
* [All caps at least seven: (7Delta-21)](DEGREE7-MATCHING-SUPPORT.md), with the hairy K7 attaining and a paper proof plus exact replay.

See [Lean status](LEAN-STATUS.md) for the scope of the upper-bound formalization.
