# Seven flips are impossible at half-distance 160

For the two remaining rank-eight profiles in [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the seven-flip branch at half-distance 160 is excluded by an exact computer-assisted proof. The whole proof is not verified in Lean, and this does not change the global bound or solve the original problem.

The [short-direction argument](RANK-EIGHT-D160-SEVEN-FLIP-THIRTEEN-SITE-EXCLUDED.md) forces at least 23 unpaired twelve-point smaller sides, each of full affine rank. The signed scalar and radical cover has 766 templates. The original replay excludes 759. The [forced-pair and individual replays](RANK-EIGHT-D160-SEVEN-FLIP-FORCED-PAIR-CUTS.md) exclude six more: one at each local correction count 3, 4, and 5, a second at count 6, and both remaining count-7 templates. For those six, the final checks are respectively 4, 27, 3, and 42 exact opposite replays, and two pure paired-direction rejections. The remaining count-6 template has centered weight 78 and extras 57,86,115,124 with signs +,+,−,−. Its 162,496 local budget sets reduce to 872 signed affine representatives.

## Enforce the ambient minimum on the opposite spectrum

For a local nonconstant affine cut, let a be the smaller cell size in the twelve-point spectrum and let b be the smaller cell size in the opposite twenty-one-point spectrum. The [two-lift argument](RANK-EIGHT-D160-FIVE-FLIPS-EXCLUDED.md) shows that one ambient extension has a side of size a+b. Since every ambient smaller side is at least twelve, both opposite cells must contain at least 12−a points.

An opposite mean uses two frequencies paired by the rank-six radical. When a cut annihilates the radical, both frequencies in each pair lie in the same cell. The allowed mean values and their palette pairs give a lower and upper occupancy for that frequency pair. At a partial assignment, take the least lower and greatest upper bounds permitted by the current cut mask. Add them separately in the two cells. If either cell cannot hold 12−a points, the subtree is impossible. A cell is also impossible if its lower bound exceeds the complement's allowance, using the known total of 21. This is only a necessary condition; no enumeration of a particular ordering of the two palette values is assumed. Cuts not annihilating the radical are omitted.

A directed local replay takes an exact advertised correction key instead of rediscovering it. It recomputes signs, every pointwise scalar palette value, the phase, the signed pins and the opposite correlation budget, and requires exactly one matching budget key before calling the same opposite checker. This change does not stand in for the earlier signed-affine covering proof.

## Terminal evidence

All 872 representatives reject. The exact ordered representative manifest SHA-256 is 478502d093fe1cc12052f8dc8347d7b8fd0181b913102aa7deeb7284f0d1cce1. The completed union contains 35 representatives from the ordinary filtered driver and 837 additional representatives from the directed local driver. Every counted output has its exact advertised local correction list and a unique terminal zero-mean line; overlaps are not counted twice. The additional pair-link code is not needed for this conclusion.

To reproduce, build the intermediate C++ source following the [affine orbit report](RANK-EIGHT-D160-LOCAL-CORRECTION-AFFINE-ORBITS.md), then apply the equal/complementary cut-merge patch. The rest is:

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-opposite-subset-occupancy.py /tmp/rm9-merged-cuts.cpp >/tmp/w7-occupancy.cpp
python3 rank-eight-d160-direct-local-replay.py /tmp/w7-occupancy.cpp >/tmp/w7-direct.cpp
g++ -O3 -std=c++20 /tmp/w7-direct.cpp -o /tmp/w7-direct
set -- 7 6 57 86 1 1 0 115 -1 124 -1
R7_BUDGET_ONLY=1 /tmp/rm9-orbit "$@" >/tmp/w7-final-budget
R7_WRITE_REPRESENTATIVES=/tmp/w7-final-reps python3 rank-eight-d160-prefix-affine-orbits.py \
  /tmp/w7-final-budget 57 1 86 1 115 -1 124 -1
test "$(wc -l </tmp/w7-final-reps)" = 872
R7_AMBIENT_MINIMUM=12 R7_DIRECT_KEYS=1 R7_LOCAL_KEYS=/tmp/w7-final-reps /tmp/w7-direct "$@"
```

The last command should give 872 exact FILTERED records and a single terminal opposite total of zero. The remaining flip counts at half-distance 160 are 9, 11, 13 and 15.
