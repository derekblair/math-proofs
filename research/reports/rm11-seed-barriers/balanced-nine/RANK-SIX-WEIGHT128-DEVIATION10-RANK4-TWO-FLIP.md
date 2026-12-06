# Deviation ten: the rank-four two-flip case is impossible

For rank-six weight 128, the
[low-budget check](RANK-SIX-WEIGHT128-DEVIATION10-TWO-SURPLUS.md)
already excludes the affine-rank-four two-flip case at
m=22. This excludes its last budget, m=26, with exact
integer replay. It is not a Lean proof.

The 2,880 normalized real roots have five exact symplectic
orbits and 20 required ternary directions, as in the
low-budget check. There are six surplus lows. Each exterior
sector with any projected ternary term costs at least two;
therefore a non-origin V row has at most three exterior
ternary positions. Enumerate every possible set of up to
three, adding those positions to the row's permitted
modulo-three support. The three-position case forces all
three changed exterior sectors to use exactly two lows
each and all 20 interior positions to remain singleton.
Those exact local constraints are used for this case;
with fewer than three positions use the full local menus
and check the per-row minimum low cost against six.

The remainder is the same signed prefix method as in the
[corrected deviation-eight proof](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK4.md):
enumerate every ternary Fourier assignment of the four
spatial slices on the indicated quotient support, recover
its ordinary signed spectrum by centered inversion and
Walsh transform, and match the ordered signed column
constraints. The projection menus use literal Y values
{-14,-6,2,10} with nonconstant Walsh values divided by four.
A common within-slice translation and global sign preserve
all magnitude vectors and normalize only the first slice.

The five roots yield respectively 1,752, 1,200, 1,104,
2,048 and 1,024 distinct row magnitude profiles. For
each root, combine three rows, with repetition allowed.
Require weight sum 96 (154 minus 58), and exactly six
surplus lows from the local sorted magnitude triples.
No triple meets both requirements. The independent Python
join reconstructs the local cost menus directly from
character sums and confirms zero matches.

Replay with C++20 and Python 3:
```sh
c++ -O3 -std=c++20 rank-six-t10-r4-orbit.cpp -o /tmp/t10-orbit
c++ -O3 -std=c++20 rank-six-t10-r4-three-exterior.cpp -o /tmp/t10-rows
/tmp/t10-orbit 2 4 | /tmp/t10-rows --dump > /tmp/t10-rows.txt
python3 rank-six-t10-r4-three-exterior-audit.py /tmp/t10-rows.txt
```
