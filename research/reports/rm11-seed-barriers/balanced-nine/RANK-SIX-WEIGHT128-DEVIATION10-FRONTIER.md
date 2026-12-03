> **Audit correction.** The one- and four-flip exclusions below are withdrawn. They rely on the incorrectly scaled radical transform in the deviation-eight slice replays. The separate affine-basis support census, including the three- and five-flip exclusions, is unaffected.

# Deviation ten: zero or two flips

After the [deviation-eight exclusion](RANK-SIX-WEIGHT128-DEVIATION8-EXCLUSION.md),
deviation ten is the first unsettled case of the rank-six,
weight-128 residue. Here m is 18, 22 or 26. This note
narrows the root types but does not prove the residue
impossible or give a Lean result.

The signed root has 10−w nonzero terms, where w is the
number of flips. Normalize its affine basis and ternary
signs as in the [deviation-eight census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md).
In the exact affine-basis census only the following
types have ternary transform support of size at most 26:

| flips | deletions | affine rank | ternary support |
|---:|---:|---:|---:|
| 0 | 10 | 4 | 16 |
| 0 | 10 | 5 | 22 |
| 1 | 8 | 4 | 24 |
| 2 | 6 | 3 | 8 |
| 2 | 6 | 4 | 20 |
| 2 | 6 | 5 | 26 |
| 4 | 2 | 3 or 4 | 24 |

In particular three and five flips are impossible. To
exclude four flips, enumerate the actual quadratic root
signs by translation and symplectic normalization as in
the previous exclusion. The mean and low-budget caps
leave 135 real roots in affine rank three and 288 in
affine rank four. All have 24 active directions, requiring
m=26. At most two outside terms are projected across the
three non-origin V rows. A required row therefore has no
exterior term (and, more weakly, at most one).

The previous exact slice programs test the latter
relaxation. Their local tables are generated from the
same four-value Y alphabet and do not depend on t; these
tables include all sector means, including 2. They allow
all interior magnitudes and either no exterior term or
one chosen exterior term. The four-slice version uses
a relaxed surplus budget of four rather than two.
The eight-slice check tests 417 pair-compatible tuples;
the four-slice check tests 288. In each rank zero tuples
pass even the per-column magnitude constraints. Thus four
flips are impossible as well.

For one flip the quadratic root bank gives 3,996
affine-rank-four candidates with 24 active directions.
Again m=26 and some row must be clean on the exterior.
The same four-slice relaxation keeps 432 joins before
signed lifting, none after restoring each original
ordered column and checking even weight. This excludes
one flip. Thus only zero or two flips remain at this
deviation.

Replay: `python3 rank-six-t10-frontier.py`, with C++20 and
the four named source files in this directory.

