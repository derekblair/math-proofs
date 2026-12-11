# Deviation eight: the rank-four two-flip branch is impossible

This closes the last deviation-eight branch for rank-six,
weight 128 in the balanced nine-variable nonlinearity 242
problem. The other cases are covered by the
[root census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md),
[one-flip join](RANK-SIX-WEIGHT128-DEVIATION8-ONE-FLIP.md),
[rank-three two-flip proof](RANK-SIX-WEIGHT128-DEVIATION8-TWO-FLIP-RANK3.md),
and [24-low exclusion](RANK-SIX-WEIGHT128-DEVIATION8-EXCLUSION.md).
The corrected proof below uses exact integer arithmetic,
not Lean. It does not solve the rank-six residue.

## Four exact representatives

The 2,520 phase- and budget-compatible roots at rank four
and two flips have a 24-element ternary active set Ω. Their
four-dimensional root span has polar rank two or four.
Enumerate its complete affine group whose linear part
preserves the induced polar form. Every linear map tried
is explicitly checked to extend to the six-dimensional
ambient polar space: try all consistent images of the two
complementary basis vectors, including their mutual pairing.
The unchanged nonsingular full Gram matrix gives an
invertible map. For rank two the group has 9,216 maps; for
rank four it has 11,520.

As in the [quadratic root bank](RANK-SIX-WEIGHT128-DEVIATION8-EXCLUSION.md),
a support translation and an ambient symplectic map change
the normalized mean table only by an affine coordinate
change in frequency. Such a change preserves the ternary
row conditions, including its weight. Mark each orbit of
the support and its distinguished flip sites. The three
degenerate-span orbits cover all 1,440 roots in that bank,
and the single nondegenerate-span orbit covers all 1,080.
The exact coverage is checked, not assumed from the group
orders.

## Exact signed row candidates

At m=28 there are four surplus lows above the 24 compulsory
ones. Each outside sector with a nonzero ternary projection
needs at least two lows. Hence in a required row at most
two of its outside frequency positions are nonzero modulo
three. If there are two, both sectors must consume exactly
two lows and every sector in Ω remains singleton.

For each representative, each choice of zero, one or two
outside positions augments the possible ternary support of
a V row. As before, split the six-dimensional row into four
16-entry spatial slices. Modulo three, each slice spectrum
is supported on the six quotient positions of Ω and the
selected outside quotient positions. Enumerate all supported
ternary assignments, recover their centered inverse, and
form their integer Walsh vectors. The factor from inverse
Walsh modulo three only changes an overall sign, already
included in the assignments.

Independently, enumerate the actual four-entry Y tuples
from {-14,-6,2,10}; compute the nonconstant integer Walsh
projection and divide by four. At each quotient column
enumerate every possible signed four-entry spectral vector
allowed by its four ordered means and the chosen outside
positions. If two outside positions were selected, its
interior menus use exactly one low and each anomalous
position uses exactly two. Otherwise use the relaxed
individual magnitude unions. Applying the inverse
four-point Walsh transform, keep integral signed slice
vectors. These give exact tables of permitted prefixes.
Intersect the slice bank with those prefix tables, retaining
complete signed choices only. A common translation within
all slices and global sign fix the first slice's phase
representative without changing any magnitude; no other
phase restriction is imposed.

Keep even row weights. The sum of per-position minimum
extra lows must be at most four; omitting extra global
constraints at this stage only enlarges the candidate bank.
The four roots have respectively 378, 1,508, 648 and 216
distinct complete row-magnitude vectors.

## Three-row contradiction

For each root choose three of its row magnitude vectors,
with repetition allowed. Their occupied sites total 94:
the V half has 154 occupied sites, and the distinguished
row has 60 after four deletions. At every frequency,
enumerate exactly which surplus low counts realize the
local sorted triple, using the literal Y quadruples.
The set of total surplus counts is obtained by summing
these finite sets and truncating at four. No triple has
weight 94 and total surplus four. An independent Python
join using direct character sums and a different bitset
index verifies the same conclusion from the exact row export.

C++20 and Python 3:
```sh
c++ -O3 -std=c++20 rank-six-t8-r4-orbit.cpp -o /tmp/t8-orbits
c++ -O3 -std=c++20 rank-six-t8-w2-r4-prefix.cpp -o /tmp/t8-prefix
/tmp/t8-orbits 2 4 | /tmp/t8-prefix --dump > /tmp/t8-rows.txt
python3 rank-six-t8-w2-r4-audit.py /tmp/t8-rows.txt
```
