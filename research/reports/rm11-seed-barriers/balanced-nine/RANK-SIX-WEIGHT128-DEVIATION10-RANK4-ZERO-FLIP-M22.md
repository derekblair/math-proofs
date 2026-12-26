# Ten deletions of affine rank four need 26 lows

The [earlier minimum-budget check](RANK-SIX-WEIGHT128-DEVIATION10-TWO-SURPLUS.md)
excludes 18 lows. At 22 lows the ternary active set has
size 16 and the surplus is six. This is the same surplus
as in the [rank-four two-flip proof](RANK-SIX-WEIGHT128-DEVIATION10-RANK4-TWO-FLIP.md),
so the exact signed prefix replay applies without a change
to its local constraints: each non-origin V row has at
most three exterior ternary positions, and when it has
three, all interior sectors stay singleton.

The root census gives 60 real roots in a single symplectic
orbit. The exact enumeration of that representative tries
16,262 exterior-position sets and 2,117,484 signed prefix
extensions. None gives even one admissible row with even
support and permitted individual low cost. This rules out
22 lows for ten deletions of affine rank four, leaving
26. This is not a Lean result.

C++20 replay:
```sh
c++ -O3 -std=c++20 rank-six-t10-r4-orbit.cpp -o /tmp/t10-orbit
c++ -O3 -std=c++20 rank-six-t10-r4-zero-flips-m22.cpp -o /tmp/t10-row
/tmp/t10-orbit 0 4 | /tmp/t10-row 102
```
