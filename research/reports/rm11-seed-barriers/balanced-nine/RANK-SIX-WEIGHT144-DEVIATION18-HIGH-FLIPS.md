# Deviation eighteen: four or more flips are excluded

This exact finite exclusion is part of the rank-six weight-144
case of Lou–Xu–Wang Open Problem 1, balanced Boolean nonlinearity
242 on nine variables. It is not Lean verification; this report
does not cover lower flip counts.

Use w for flips, m for V lows, and q for compulsory active
ternary directions. For t=18, root support size is 18-w, the U
defect budget is 100-2(18+m), and the required combined V
occupied weight away from the root is 117-m/2-2w. The exact
affine-shape and alternating-Gram scalar census leaves:

| Flips | Affine rank | Low pairs (m,q) |
|---:|---:|---|
| 4 | 5 | (18,14), (22,20) |
| 5 | 5 | (18,16), (22,22) |
| 6 | 4 | (18,12), (22,12) |
| 6 | 5 | (18,12), (18,18) |
| 7 | 5 | (22,20) |
| 9 | 5 | (30,30) |

All other ranks and eight flips fail the scalar check. At four
flips, rank five, (18,14), a pure exterior hyperplane requires
at least six exterior lows across the three rows, more than
the available four. In the other cases the exact signed Walsh
atlas and joint local menus exclude every mean orbit, with the
mixed case below handled separately.

## Six flips, rank four, 22 lows

There is exactly one affine mean orbit at (22,12). Its sector
counts are 13 means -14, nine means -10, three means -6, and
39 means -2. The surplus is ten. Each marked exterior sector
uses at least two lows, so at most five marked positions can
occur in an individual row. After exact affine augmentation,
replay every signed ternary row for each marked mean table.

Use the per-mean magnitude histograms as in the
[deviation-sixteen mixed replay](RANK-SIX-WEIGHT144-DEVIATION16-EXCLUSION.md).
Only two complete scalar row classes remain. Neither three
copies of one class nor a mixed triple gives combined occupied
weight 94 and exact aggregate local-menu histograms and low
cost. This excludes the orbit without an orientation join.

## Replay

Run **python3 rank-six-144-t18-high-flips.py** with a C++20
compiler (optional CXXFLAGS=-march=native). It uses
**rank-six-144-t18-gram.cpp** and the previously checked
four-slice, color-isomorphism and mixed-menu helpers.
