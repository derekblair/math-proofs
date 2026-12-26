# Full affine symmetry reduces two hard terminal replays

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), apply more than the axis permutations available in the local positive-site enumerator. In the last unchecked five-flip count-two template there are six budget-qualified local correction sets, in **one** affine orbit. In the last unchecked zero-pair full-rank seven-flip size-thirteen template there are 736 budget-qualified local sets, in **133** affine orbits. The opposite replays on these representatives are not yet complete. Neither flip count nor the overall problem is closed here.

For a signed spectrum v on an affine basis plus extra sites, refine the point colors by the compositions and sign parities of all binary lifted relation words containing each point. Enumerate every permutation preserving the final point colors, and keep it only if the entire signed relation code is literally fixed. Such a permutation acts as M y+t on the spectrum and changes its signs by a global sign times the character indexed by s, since the sign difference annihilates the lifted kernel. Consequently its spatial action is F(x)=M-transpose x+s, with the corresponding character indexed by t. Verify this relation on the centered inverse row at all 128 sites. The replay found 16 such automorphisms for the five-flip template and 8 for the seven-flip template.

The same spatial substitution and character multiply both original lifts, preserving equality of paired coordinates, correction counts, the signed quadratic rank, Walsh bounds and the centered support. Thus a feasible correction configuration carries over to any listed member of its signed affine orbit. In the zero-pair search the local correction signs are forced by the centered row, so comparing only their unordered site lists loses no independent sign data. This reduction is to actual budget-listed representatives, not to lexicographic images that might not occur in the axis-orbit replay.

```bash
set -euo pipefail
cd exploratory
python3 rank-eight-d160-prefix-parity-patch.py \
  rank-eight-d160-audited-joint-moments.cpp >/tmp/rm9-prefix.cpp
python3 rank-eight-d160-linked-parity-patch.py /tmp/rm9-prefix.cpp >/tmp/rm9-linked.cpp
python3 rank-eight-d160-budget-orbit-runner-patch.py /tmp/rm9-linked.cpp >/tmp/rm9-orbit.cpp
g++ -O3 -std=c++20 /tmp/rm9-orbit.cpp -o /tmp/rm9-orbit
R7_BUDGET_ONLY=1 /tmp/rm9-orbit 5 2 15 44 1 1 0 55 -1 79 1 84 -1 87 -1 >/tmp/w5-budget
R7_BUDGET_ONLY=1 /tmp/rm9-orbit 7 5 39 62 -1 1 0 63 1 70 -1 94 1 >/tmp/w7-budget
R7_WRITE_REPRESENTATIVES=/tmp/w5-reps python3 rank-eight-d160-budget-affine-orbits.py \
  /tmp/w5-budget 15 1 44 1 55 -1 79 1 84 -1 87 -1
R7_WRITE_REPRESENTATIVES=/tmp/w7-reps python3 rank-eight-d160-budget-affine-orbits.py \
  /tmp/w7-budget 39 -1 62 1 63 1 70 -1 94 1
R7_LOCAL_KEYS=/tmp/w5-reps /tmp/rm9-orbit 5 2 15 44 1 1 0 55 -1 79 1 84 -1 87 -1
R7_LOCAL_KEYS=/tmp/w7-reps /tmp/rm9-orbit 7 5 39 62 -1 1 0 63 1 70 -1 94 1
```

Do not interpret the budget-only branch as checking any opposite means. For the restricted opposite replay, match each selected representative to an exact FILTERED record, preserve each terminal status, and count each once.
