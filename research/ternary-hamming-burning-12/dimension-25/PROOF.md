# The ternary Hamming graph in dimension 25 burns in exactly 18 rounds

This result uses a three-ball inequality and six multinomial coefficients, not exhaustive search over center assignments. The finite ball-counting methods in [HB13](https://ideosphere.ai/papers/hamming-burn) are related; that catalogue's table ends at dimension 22. No priority claim is made. The case is not the all-shift strengthened property in Tokushige's Problem 12.

## Three-ball minimum

Write a proposed cover of length 17 using radii 16 down to 0. A word missed by the first three balls has at most $8,9,10$ matches with their respective centers. Among all ordered triples of centers, the number of missed words is minimized when the three center labels are different in every coordinate.

To see the minimization, condition on a word's symbols in every coordinate except the one being changed. If any cap is already exceeded, the contribution of that coordinate's three symbol choices is zero, irrespective of its type. Otherwise let $T$ be the set of rows exactly at their cap; a symbol in the varying coordinate is forbidden exactly when its group of matching rows intersects $T$. Coarsening the partition of rows into groups by identifying two center symbols cannot increase the number of groups intersecting $T$. Thus it cannot decrease the number of symbol choices which still miss the three balls. Coordinatewise coarsening from all symbols distinct reaches every profile, with local renaming harmless.

For a fully distinct triple one may rename every coordinate so that the centers are constants. A missed word then has symbol counts $(a,b,c)$ with $a+b+c=25$, $a\le8,b\le9,c\le10$. There are exactly six histograms:

| histogram | multiplicity |
|---|---:|
| (6,9,10) | 16,360,143,800 |
| (7,8,10) | 21,034,470,600 |
| (7,9,9) | 23,371,634,000 |
| (8,7,10) | 21,034,470,600 |
| (8,8,9) | 26,293,088,250 |
| (8,9,8) | 26,293,088,250 |

Their sum is **134,386,895,500**, a lower bound on the number missed by any first three balls. The total volume of radii 13 through 0 is only
$\sum_{j=0}^{13}(14-j)\binom{25}{j}2^j=\mathbf{133,407,062,264}$.
The margin is **979,833,236**, so a 17-round cover is impossible.

## Upper bound

At round 18 the three constant centers have radii 17, 16, 15. A word outside all three would have at most 7, 8, 9 occurrences of the respective symbols, for a total of at most 24. Thus these three balls already cover, proving the exact value.

The included Python 3 replay uses exact integers, checks the six-count margin and independently computes the radius volumes by a one-dimensional recurrence. The full Lean graph proof for this dimension is being formalized separately.
