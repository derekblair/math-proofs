# Deviation ten: exact ternary root frontier

The deviation-ten ternary transform census is unaffected by
the four-point projection scaling error found in the slice
replays. The earlier one- and four-flip exclusions are
withdrawn. This note certifies only the root-support
restrictions and the three- and five-flip exclusions.

At deviation ten m is 18, 22 or 26, and the normalized root
needs ternary support of size at most m.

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

Thus three and five flips are excluded; zero, one, two, and
four flips remain open at this deviation. These are written
and exact-computational restrictions, not Lean verification.

Replay: `python3 rank-six-t10-frontier.py` with C++20.
