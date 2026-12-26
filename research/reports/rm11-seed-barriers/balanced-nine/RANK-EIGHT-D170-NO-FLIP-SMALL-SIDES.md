# The zero-flip half-distance-170 branch requires a binary [25,9,≥7] code

In either rank-eight residue case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
the branch d=170, w=0 needs a ternary spectrum of support size 25
and full affine rank eight, with nowhere-zero inverse. I show that
both sides of every affine hyperplane then have at least seven points.
The proof does not use bent phase. This is a necessary condition,
not a closure of d=170 or either rank-eight case. No Lean verification.

Use the quotient-block argument of
[the 19-point endpoint proof](RANK-EIGHT-ENDPOINT-HYPERPLANES.md).
If a hyperplane side contains s points with affine span of dimension r,
all other columns split into B blocks, with B≥8−r. For the r spatial
coordinates of the small side, let Z be the zero set of its inverse.
Every nonempty block has inverse supported on Z. At each spatial point
of Z the other-side row, after factoring the fixed final-coordinate
character, is a nowhere-zero ternary function on 7−r bits. Its Fourier
support is contained in the B occupied blocks, and the union of these
row supports has affine rank 7−r. There are 25−s terms in all blocks.

## Sides through five

- s=0 and s=1 are impossible for rank and empty Z, respectively.
  For s=2 each block has two terms, incompatible with the odd budget
  23. For s=3 each block has four terms and B≥6, exceeding 22.
- s=4, r=3: |Z|=3, and block weights are 4, 6, or 8 from a subset
  of three points, impossible with odd budget 21. For r=2 the only
  nonempty Z has three points. Enumerate its three row spectra below.
- s=5, r=4: Z is a five-point affine basis. Any nonempty column
  supported on a subset has Fourier weight ≥8, and four blocks
  exceed 20. For r=3, the tiny signed-basis census gives either one
  zero or four affinely independent zeros. One zero costs eight
  per block. On four independent points the possible nonzero
  weights are 4, 5, 6 and 8, with weight 4 only for a two-point
  column. Thus exactly five blocks, all weight four, are needed.
  The four row spectra have total size 10 and each has size 1
  or 4 (its size is 1 modulo 3 by Parseval over F3). They must be
  two affine planes and two singleton spectra. The two planes,
  inside five positions, overlap in at least three and hence
  coincide. Each of their four points already occurs twice, so the
  singleton spectra agree on the fifth point. The union has
  affine rank at most three, instead of the required four.

### The three rows in the four-point plane case

The row spectra on five bits have sizes 1, 4, 7, or 10,
each 1 modulo 3 and bounded above by B≤10. At those sizes the
affine ranks are at most 0, 2, 3, and 4 respectively, by normalizing
a signed affine basis and replaying the included ternary weight
enumerator. Thus each 7-set is a 3-flat minus a point. A column
present in one, two, or three rows costs 4, 2, or 3 terms.
If T is the triple intersection size, then T is odd. Enumerating
the seven Venn-region counts for total cost 21 and union size
6..10 yields the following unordered size triples:

| Sizes | Obstruction to union rank five |
|:---|:---|
| 1,4,4 | The two planes meet in two points. |
| 1,4,7 | The plane is contained in the 7-set. |
| 1,7,7 | The 7-sets share six points, so have the same hull. |
| 1,10,10 | The 10-sets coincide. |
| 4,4,4 | Triple size 3 would force the planes equal. With triple size 1, the pair intersections have sizes 4,1,1 or 2,2,2. In the first case two coincide. In the second, their three distinct pairwise lines force the planes into a common 3-flat. |
| 4,4,7 | Triple size 3 would force the planes equal despite pair intersection 3. With triple size 1 both planes meet the 7-set in at least three points, hence lie in its hull. |
| 4,7,7 | The 7-sets share at least five points and have a common hull; the plane meets it in at least two points. |
| 4,7,10 | The 4- and 7-sets are contained in the 10-set. |
| 7,7,7 | Triple size at least 3 makes the pair intersections at least five, giving a common hull. If triple size is 1, all pair intersections have size four. The distinct hulls then have two-planes as pair intersections, all contained in the actual supports. In the first 3-flat two intersecting two-planes intersect in a line or more, so the actual triple intersection cannot be a point. |

## Side of size six

For r=4, there are at most ten zeros. A block cannot have weight
one, two, or three: weight two would make the small-side spectrum
periodic with three pairs, contradicting affine rank four, and
weight three needs twelve spatial positions. Therefore B=4
(the budget is 19), with the four quotient points affine
independent in dimension three. No pure sign row can have
support four on those positions since a four-point row support
is an affine plane. Thus all rows are singleton.

For r=5, there are eleven zeros: 0 and the weight-three vectors
on five bits. The argument in the 19-point endpoint proof shows
this set contains no affine three-flat. Therefore no block has
weight ≤4, and B=3. On two bits a pure sign row has weight one
or four. With only three available columns every row is singleton.

When all rows are singleton, the B blocks partition Z into
nonempty supports. For a nonzero ternary function on r bits,
its support size times its Fourier support size is at least 2^r.
Indeed all translates span a space of dimension equal to the
Fourier support size; translates chosen as a basis must cover
every spatial point with their supports. Cauchy–Schwarz therefore
bounds the sum of the block costs by at least 2^r B²/|Z|.
This is greater than 19 in both singleton cases.

For r=3, Z has either two points, or a plane P plus one point
z outside it. Two points cost at least four per block and B≥5.
In the second case any block active at z costs ≥4. The pure sign
row of z has support 1 or 4 (larger supports exceed budget 19).
If it has four, they form a plane. B must be five because adding
two further blocks would exceed budget; one extra point cannot
raise the rank to four. Thus z is active at exactly one exceptional
column. Other columns have spatial support inside P and even
cost, so the exceptional column's cost is odd, either five (active
on three of the P rows) or seven (all four). For a regular column,
presence in one, two, three, or four P rows requires at least
8,4,6,2 terms respectively. The exact support-only replay of the
four P rows in dimension four rejects both budgets 14 and 12.
It ignores signs after listing support sets, valid for a lower
bound. Translate the exceptional column to 0 and normalize the
first row containing it to {0}, a plane through 0, or a 3-flat
minus one nonzero point. These are all affine shapes of sizes
1,4,7. The two central rows can be interchanged. The checker
recomputes the row bank from all 65,536 binary tables, retaining
16 singleton, 140 plane and 240 seven-point supports.

```sh
c++ -std=c++20 -O3 rank-eight-d170-side-six.cpp -o /tmp/d170-side-six
/tmp/d170-side-six
c++ -std=c++20 -O3 rank-eight-ternary-weights.cpp -o /tmp/weights
# A maximum of 256 means a pure sign inverse for that size/rank.
for s in 1 4 7 10; do for r in 0 1 2 3 4 5; do /tmp/weights "$s" "$r"; done; done
```

The resulting affine-evaluation code contains all-ones and has
minimum distance at least seven. This report does not assume
that such a code is impossible at length 25.
