# The ten-deletion branch at deviation ten is impossible

This closes the zero-flip branch for rank-six weight 128 at
deviation ten. The [earlier rank-four checks](RANK-SIX-WEIGHT128-DEVIATION10-RANK4-ZERO-FLIP-M22.md)
exclude 18 and 22 lows; affine rank five is also
[excluded](RANK-SIX-WEIGHT128-DEVIATION10-RANK5-EXCLUSION.md).
Here m=26, and the 60 real affine-rank-four roots reduce
to one isometry orbit. This is not Lean verification.

In its representative a hyperplane C has 32 mean--8
sectors, with required magnitude six in a non-origin V
row except where a projected ternary term has magnitude
two. Its complement has sixteen ternary-active sectors G
of means -10 or -6, and sixteen sectors H of means -2
or -14. These counts and the partition are verified by
the root-bank output. Each row has a positive even number
of ternary terms on C by the five-variable pair-table
argument. Across all three rows there are at most ten
exterior ternary terms, because there are only ten surplus
lows beyond the one compulsory low in each G sector.
Therefore at least one required row has at most three
exterior terms.

Use the actual mean table and the signed four-slice
prefix replay, allowing zero, one or two or three
exterior positions and the full local low-count menus
in every case. At most three differs from at most all
possible positions, so the conclusion is used only for
rows whose exterior count really is at most three.
The replay gives 90,624 distinct magnitude rows, in the
following seven classes. Here c,e are the exterior
counts in C,H, z is the number of zeros in G, and w
is the row weight.

| c | e | z | w | Rows |
|---:|---:|---:|---:|---:|
|2|0|3|36|6144|
|2|0|6|42|1536|
|2|1|2|32|24576|
|2|1|2|38|15360|
|2|1|3|34|9216|
|2|1|3|40|24576|
|2|1|4|30|9216|

A singleton G sector cannot have a zero; a changed G
sector has at most two zeros across its three rows per
extra low. This follows directly from the four-value
local projection menus (at mean -10, two lows give
(0,0,4); at mean -6, two, three, or four lows give
(0,0,8), (0,4,4), or (0,0,0)).

A row of exterior count at most three has z≥2, so at
least two extra lows must be spent inside G. Thus the
total exterior count is at most eight. If a row had
exterior count at least four, the only possible count
allocation would be (2,2,4), since each needs at least
two. But an exterior-count-two row has z≥3, reducing
the total exterior budget to seven. Hence all rows
occur in the table.

Their C counts therefore sum to six, leaving four
surplus lows outside C. If an H sector changes, at least
two of those lows go to H, leaving at most two extra
lows in G. Those cannot supply the six or more G zeros
required by the three rows. If no H sector changes,
the three rows each weigh at least 36, whereas the
three non-origin weights must sum to 100 (154 occupied
sites minus 54 in the distinguished row). Both cases
are impossible.

Replay with C++20:
```sh
c++ -O3 -std=c++20 rank-six-t10-r4-orbit.cpp -o /tmp/t10-orbits
c++ -O3 -std=c++20 rank-six-t10-r4-zero-flips-m26.cpp -o /tmp/t10-zero
/tmp/t10-orbits 0 4 | /tmp/t10-zero
```
