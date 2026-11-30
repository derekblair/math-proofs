# Clean dual wheels through face length nine

Let G be a finite connected simple cubic graph of ordinary girth at least five, polyhedrally cellularly embedded in any closed connected surface. Suppose every face has length at most nine. Then:

* If every triangle of the dual is facial and the Euler characteristic is nonnegative, G has a simple cycle of length 8, 16 or 32.
* More quantitatively, if G has none of those lengths, write n for its order, χ for the Euler characteristic, and D_k for the number of k-faces whose dual vertices belong to at least one nonfacial triangle. Then
  ```
  30 n + 720 χ ≤ 170 D5 + 264 D6 + min(385 D7, 495 D9).
  ```
  In particular a clean dual gives the same three allowed lengths whenever n > −24χ.

This is a written graph proof using an exact two-implementation local census, with the final signed discharging arithmetic checked in ordinary Lean. It is not a result on arbitrary embedded cubic graphs and does not prove the full Erdős–Gyárfás conjecture.

## Literal wheel census

An 8-face already gives C8; thus assume the lengths are in {5,6,7,9}. A face is *clean* if every dual triangle containing its vertex is facial, so it has the literal embedded wheel proved for the shorter range in [Clean dual wheels](../erdos-gyarfas-clean-dual-wheels/PROOF.md). That construction uses only polyhedrality, cubicity, the cleanliness condition, and lengths at least five; it continues to hold at length nine. In particular a central k-face with cyclic mate lengths w_i and any subset S has a simple boundary of length k + sum_{i in S}(w_i−2) − 2 times the number of cyclic adjacent pairs in S. Any nonempty proper arc A of mates alone has a simple boundary of length 2 + sum_{i in A}(w_i−2).

Both checkers enumerate every cyclic word with a distinguished starting index, every subset and proper arc as needed, and exclude words yielding 8, 16 or 32. Grouped by sorted word, the entire remaining lists are:

| Central length | Sorted word | Number of literal words |
|---|---|---|
| 5 | 66666 / 67799 / 77799 | 1 / 5 / 5 |
| 6 | 666799 / 666999 | 6 / 2 |
| 7 | 6666666 | 1 |
| 9 | 666666666 | 1 |

It is enough below to use these multiset consequences, not to assume every ordering of a surviving multiset survives.

## Side counts and charge

Assume none of the three lengths occurs. Let A count clean pentagons of type 66666 and B clean pentagons of either other type. Let H_c count clean hexagons, L all heptagons and M all enneagons. Then the numbers of pentagons and hexagons are P=D5+A+B and H=D6+H_c.

* A clean hexagon has no pentagonal mates. Consequently the five sides of every A-pentagon all meet dirty hexagons, so 5A≤6D6.
* A clean heptagon or enneagon has only hexagonal mates. Therefore every B-pentagon uses at least two sides of dirty heptagons and at least two sides of dirty enneagons. This gives 2B≤7D7 and 2B≤9D9.
* A clean hexagon uses at least two enneagon sides. Together with the distinct enneagon sides used by B-pentagons (the faces on the other side are of different lengths), 2B+2H_c≤9M.

The degree sum and Euler identity give P−L−3M=6χ and n=4P+2H−4M−14χ. In particular 3M≤P−6χ. The order identity and last side count first give

  n + 14χ ≤ 4 D5 + 4 A + 2 B + 2 D6 + 5 M.

Multiplying by three, substituting the bound on M and collecting Euler terms gives

  3 n + 72χ ≤ 17 D5 + 17 A + 11 B + 6 D6.

Multiply by ten and use the first two side counts and either of the B bounds to obtain exactly the claimed minimum. This argument places no restrictions on the orientability or width of the map. With a clean dual the right side vanishes, so n>−24χ forces one of the three lengths.

The prior [length-five-through-seven theorem](../erdos-gyarfas-clean-dual-wheels/PROOF.md) gives only C8 or C16 at nonnegative Euler characteristic but does not include 9-faces. The optional length 32 here is essential to this local argument. In contrast to [Culus's projective large-width result](https://arxiv.org/abs/2610.26403) this criterion concerns the exact dual incidence restriction and allows any width or orientability. [Heckman–Krakovski](https://doi.org/10.37236/3252) establish a planar result without these facial bounds, but not this surface or length criterion. No priority or optimality claim.

Run sh replay.sh with Python 3, C++20 and Lean 4.27. The arithmetic and independent finite word formulations are checked; the literal surface interface is the written predecessor construction.
