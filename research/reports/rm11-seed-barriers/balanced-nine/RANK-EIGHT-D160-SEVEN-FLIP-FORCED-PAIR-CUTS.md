# A two-point restriction forces a collapsed correction pair at seven flips

This is a further reduction for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), not a solution or a Lean proof. It removes 135 of 138 candidate configurations in one of the last twelve-site, zero-pair, seven-flip templates at half-distance 160.

Let H be the hyperplane carrying a twelve-point smaller side A. The other side B has 21 points. The [two-lift argument](RANK-EIGHT-D160-FIVE-FLIPS-EXCLUDED.md) extends any nonconstant affine cut of A inside H in two ways to the ambient space. In particular if the local cut has a two-point cell, the two extended cell sizes containing it are 2+b and 2+21−b. The known global minimum of 12 forces b equal to 10 or 11. Thus one of the two lifts has smaller side 13. The [thirteen-site result](RANK-EIGHT-D160-SEVEN-FLIP-THIRTEEN-SITE-EXCLUDED.md) requires a collapsed correction pair on this direction.

The original direction H is unpaired, so its seven projected correction positions are all distinct. In the seven-dimensional spatial quotient, the two lifts differ by the original pairing direction and therefore have the same nonzero projected direction d. A collapsed pair on either lift projects to a pair with XOR d. In the normalized coordinates the test is exactly the binary XOR of two projected correction site masks. Every two-point local cut must be covered by such a projected pair.

Given known local positions X, recursively choose an uncovered required direction d and try every unordered pair {a,a xor d} whose missing members fit in the remaining seven-site budget. Each actual completion must contain some such pair. When only one new position is available, it must be x xor d for some already selected x. This is an exact necessary condition and does not model the signs of the opposite corrections. It passed 500 exhaustive smaller-cube controls.

For local count five, centered weight 75, and the four positive extras 9,14,57,119, the two-point cut directions are 6,48,64,126. The known local budget leaves 9,892 correction sets, which reduce to 138 representatives by the exact signed affine orbit procedure. The forced-pair test retains only three:

- 3,10,54,67,116
- 3,12,54,67,114
- 3,22,54,67,104

All three opposite replays now give zero surviving means. Each output matched the exact filtered site list and contained one terminal rejection record. The repeat of the same 9,892 local-budget count is bookkeeping, not three independent budgets. Together with the 136 earlier templates, this excludes all 137 signed twelve-site zero-pair templates at local count five. Other local counts remain open. The same cut test retains four of four representatives at local count three for the same signed template and all 27 for the count-four template, which has no two-point cuts.

For replay, build the orbit driver from the [local affine orbit report](RANK-EIGHT-D160-LOCAL-CORRECTION-AFFINE-ORBITS.md), and use:

```bash
set -euo pipefail
cd exploratory
R7_BUDGET_ONLY=1 /tmp/rm9-orbit 7 5 9 14 1 1 0 57 1 119 1 >/tmp/w7-k5-budget
R7_WRITE_REPRESENTATIVES=/tmp/w7-k5-reps python3 rank-eight-d160-prefix-affine-orbits.py \
  /tmp/w7-k5-budget 9 1 14 1 57 1 119 1
R7_RETAINED=/tmp/w7-k5-forced python3 rank-eight-d160-forced-pair-completion.py \
  /tmp/w7-k5-reps 9 14 57 119
test "$(wc -l </tmp/w7-k5-forced)" = 3
```

## Additional exact consequences

- The 27 individually filtered representatives at local count four give zero opposite means. This closes the remaining count-four template; all 148 exact twelve-site count-four templates are now excluded in the zero-pair seven-flip branch.
- For local count six, centered weight 78, and extras 9,14,57,119 with signs +,−,−,+, the local budget gives 52,356 correction lists in 1,443 affine orbits. The same four forced pair directions leave 42 representatives; their opposite replays are still pending.
- For local count seven, centered weight 69, and extras 15,28,51,83 with signs −,+,+,+, the 6,100 local lists reduce to 185 affine representatives. Since all correction sites are already known at local count seven, no completion sites are available. Not one representative includes pairs at all six required directions 3,12,32,64,125,126. This template is excluded without an opposite replay.

The result is still confined to these templates and does not change the global bound.

## Only one signed twelve-site template remains

The four residual count-three representatives each rejected in an exact singleton replay, completing all 69 count-three templates. The 42 retained count-six candidates for the 9,14,57,119 template also rejected in individually matched terminal checks. At count seven, the complementary four-pair test rejected all 148,164 raw budget configurations for the remaining 9,14,57,119 template before any symmetry reduction. For that last count-seven template the required projected pair directions are 6,48,64,126. At count seven all correction sites are already known, so this is a direct finite check of the six or four XOR requirements, respectively, with no opposite-site inference.

Together with the earlier instrumented union this covers 765 of the 766 exact twelve-site templates at seven flips and zero pairs. The sole unresolved template has local count six, centered weight 78, and extras 57,86,115,124 with signs +,+,−,−. Its 162,496 local budget sets reduce to 872 signed affine representatives. It has no local two-point cut, so it needs a different argument or a terminal opposite replay. The global half-distance bound remains 160.
