# The last four five-flip templates reduce to 64 opposite checks

This is a checkpoint for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). In the zero-pair five-flip fourteen-site branch, 12,660 of the 12,664 templates have been covered at this checkpoint, including the one whose eight mean leaves require the [opposite parity certificates](RANK-EIGHT-D160-OPPOSITE-PARITY-LIFT.md). The last four templates have the following local budget reduction. Opposite replays remain open; no global exclusion or Lean verification is claimed here.

| Local corrections | First two extra sites | Budget sets | Exact affine automorphisms | Opposite representatives |
|---:|:---|---:|---:|---:|
| 2 | 15,44 | 6 | 16 | 1 |
| 3 | 10,15 | 200 | 48 | 8 |
| 3 | 5,67 | 51 | 8 | 14 |
| 4 | 15,44 | 446 | 16 | 41 |

The second template has two original color blocks of sizes 12 and 2, so its unrefined color permutations number 958,003,200. Instead of imposing a cap there, fix a prefix of the coordinate permutation. Retain it only if the multiset of projected relation words, with their full weights and sign parities, matches the corresponding source-projection multiset. Any signed relation automorphism must pass every prefix, so this is an exact prune. Every retained full permutation is checked against the complete code and the induced centered-inverse map at all 128 sites. Only 545 partial images pass across all levels on this template, including the 48 complete automorphisms. For each of the three other templates the projected search reproduces exactly the representatives from the direct permutation enumerator.

A separate terminal replay improvement merges two mean cuts whenever their remaining free subsets are equal or complementary. Given a fixed remaining choice count q, the latter case simply replaces an allowed count j by q-j before intersection. Empty intersection certifies rejection. Exact saturated bounds can force all or none of a merged subset or its complement. All 600 exhaustive small controls matched direct subset enumeration, including 176 nonempty systems. This change is a necessary search simplification, not a running-time or complexity claim.

To reproduce, build the combined driver as in [the preceding orbit replay](RANK-EIGHT-D160-LOCAL-CORRECTION-AFFINE-ORBITS.md). Apply [the extra cut-merge patch](exploratory/rank-eight-d160-merge-complement-cuts.py) to the driver's generated C++ if desired. For the 48-automorphism case, the exact commands after building the driver are:

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-merge-cut-controls.py
R7_BUDGET_ONLY=1 /tmp/rm9-orbit 5 3 10 15 -1 1 0 17 1 38 1 71 1 112 -1 >/tmp/w5-e10-budget
R7_WRITE_REPRESENTATIVES=/tmp/w5-e10-reps python3 rank-eight-d160-prefix-affine-orbits.py \
  /tmp/w5-e10-budget 10 -1 15 1 17 1 38 1 71 1 112 -1
test "$(wc -l </tmp/w5-e10-reps)" = 8
R7_LOCAL_KEYS=/tmp/w5-e10-reps /tmp/rm9-orbit 5 3 10 15 -1 1 0 17 1 38 1 71 1 112 -1
```

Budget-only counts and output emitted from a running representative are not terminal opposite results.

## Replay checkpoint: one template remains

All eight k3/e10, fourteen k3/e5, and forty-one k4/e15 representatives have now rejected. Each completed output was matched to its exact signed template and singleton FILTERED key and contained exactly one terminal zero-mean record. Thus 12,663 of the 12,664 signed templates are excluded, counting earlier audited results and the eight-leaf parity certificates once. The only undecided template is local count two, centered weight 70, extras (15+,44+,55−,79+,84−,87−), with representative correction sites 11 and 43. Its unsharded and disjoint opposite-prefix replays are still in progress. This does not change the global bound.
