# Five flips are impossible at half-distance 160

For the two remaining rank-eight quadratic profiles in [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the five-flip branch at half-distance 160 is excluded. This combines an exact computation with the elementary restriction argument below. It is not a Lean proof, does not change the global half-distance bound, and does not solve the open problem.

The [length-35 direction census and earlier replays](RANK-EIGHT-D160-FIVE-FLIP-FOURTEEN-SITE-DIRECTIONS.md) force every direction to have smaller side at least 13 and at least 70 unpaired directions to have a fourteen-point smaller side. The [audited final replay](RANK-EIGHT-D160-FINAL-FOUR-ORBIT-REDUCTION.md) excludes 12,663 of the 12,664 templates for such a side. The last template is impossible on geometric grounds, without any additional opposite-mean replay.

## A cut on one side lifts in two ways

Let H be the affine hyperplane containing the fourteen-point smaller side A. There are 21 points outside H, forming B. If an affine functional on H has a zero cell of a points of A and is nonconstant on H, extend it to the entire ambient space. Another extension is its sum modulo two with the indicator of the complement of H. The two extensions agree on H and swap their zero cells outside H. Both are nonconstant. If the first contains b points of B in its zero cell, then the two zero-cell sizes are a+b and a+21-b. One is at most a+10.

For the last template, use coordinates in which the points are 0, the seven unit vectors, and 15,44,55,79,84,87 (binary masks). The sum modulo two of the two lowest coordinate bits is one exactly at the two corresponding unit vectors 1 and 2. Every extra has those two bits equal. Complementing the affine functional gives a zero cell of size two. The two global extensions therefore include a side of size at most 2+10=12, contradicting the earlier minimum of 13. This argument is invariant under the signed-affine normalization because only the unsigned sites and affine splits are used.

No pending search of the last template is needed for this exclusion. The other open flip counts at 160 are 7, 9, 11, 13, and 15.

## Lean verification of the final geometric step

[CutLift.lean](../../../../lean/Mathproofs/BalancedNine/CutLift.lean) verifies the affine extension flip, the two zero-cell counts, the contradiction with minimum 13 given the local split, and the two-point cut on the explicit fourteen masks. It also verifies the 12/13 count split used in the seven-flip argument. The signed-template cover, case replays, and their connection to the original conjecture are not verified end-to-end in Lean.
