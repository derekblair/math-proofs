# Affine rank constrains the spectral defect

For a projected channel, let its signed spatial support be
contained in an affine flat of rank r in F₂⁵. The annihilator
of the direction of that flat has size 2^(5 − r). Shifting a
frequency by any vector in the annihilator multiplies every
summand by the same sign. Thus the Fourier nonzero support is a
union of annihilator cosets.

Choose an affine basis of the spatial support. An affine character
makes the signs on that basis positive and only translates the
Fourier support. After changing coordinates, the support consists
of zero, the r coordinate vectors, and a subset of the remaining
sites with arbitrary signs. This gives exact possible quotient
Fourier weights for each fixed pair (w, r), where w is the
spatial weight. The script enumerates these weights for w ≤ 9.

Suppose the desired frequency mask is Q, and the actual mask
is a union of k cosets of an annihilator D. If h is the
overlap with Q, the weighted defect is
2|Q| + k|D| − 3h. The largest possible overlap for k cosets
is the sum of the k largest coset occupancy counts of Q.
Minimize this lower bound over all compatible ranks, quotient
weights and subspaces. The bound intentionally allows any union
of the chosen number of cosets, so no compatible signing is
excluded by an unrealizable mask assumption.

The resulting necessary test rules out these finite profiles:

| Short orbit | Plane | Excluded profiles |
| --- | --- | ---: |
| 9 | (22,42) | 36 |
| 11 | (7,42) | 75 |
| 18 | (6,10) | 561 |
| 19 | (1,64) | 176 |
| 21 | (6,10) | 23 |
| 24 | (1,2), alternate | 1,646 |

The row-24 total includes 1,046 profiles not previously replayed
at the time of this check. All 600 overlapping row-24 records
agree that no compatible projected phase exists. The other rows
likewise agree with every previously completed overlapping
record. No whole orbit is closed by this test.

The [Lean file](RankSevenSmallSupportPeriods.lean) verifies the
signed-sum period identity, the directed defect arithmetic and the
normalized quotient weight table for spatial weights through five.
The affine normalization argument and the remaining finite census
are written and executable outside Lean, not a kernel proof of
the end-to-end exclusion. To reproduce a ledger, pass its generated
configuration (with its adjacent q-profile files) and output path
to `python3 rank7-affine-support-bound.py`.
