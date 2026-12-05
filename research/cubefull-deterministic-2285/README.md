# Exact cubefull consecutive-pair listing in X^(0.2285+o(1))

The deterministic exact listing bound for adjacent cubefull integers up
to X improves from X^(0.229+o(1)) to X^(457/2000+o(1)) bit operations.
The problem, bit model, and previously established recovery steps are
unchanged from [the 0.229 proof](../cubefull-deterministic-2290/README.md).
This does not find a pair, settle existence, or claim an implementation
benchmark, Lean verification, or historical priority.

The new branch handles minimal high bidegree in the (3,4) orientation.
For maximal cusp contact the form is forced to be gap-binomial plus its
top monomial. Fixing the integral gap to either sign of 1 turns the top
monomial into a fixed product; exact power roots and the existing CRT
backend recover the exceptional points. In the other cases, the next
possible contact order is at least three below maximal, which permits a
strict axis discount. The old option is retained on unfavorable profiles.

The rational dispatcher checks all twelve endpoint cases, using 35,407
rowsystems, 22,685 strict rational infeasibility witnesses, 324
subdivision nodes and maximum depth 38. `bash REPLAY.sh` performs the
solver-free replay of the exact certificate and the integer fixtures.
SciPy is used only by the optional tape proposer, not by the validator.
See [the recovery proof](proof.md) and [branch audit](BRANCHES.md).
