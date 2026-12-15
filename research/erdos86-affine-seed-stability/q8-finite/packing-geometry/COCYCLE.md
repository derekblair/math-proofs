# Parity improves the square-rich four-face packing bounds

Let S be a set of coordinate squares in Q8 whose intersection with
each coordinate three-face has even cardinality (a square cocycle).
This condition holds for the even-square set of any retained-edge
configuration: each edge in a coordinate three-face appears in two
of its boundary squares, and the three-face has an even number
of squares. The following strengthen the bounds for arbitrary S:

1. If |S|≤35, at most four coordinate four-faces contain at least
   16 members of S.
2. If |S|≤41, at most four coordinate four-faces contain at least
   18 members of S.

These are upper bounds, not sharpness statements. They do not
assert an extremal 683-edge upper bound.

## Reduction to facets of a coordinate five-face

Choose five violating faces and select the required h squares per
face. The sum of their pairwise selected overlaps is at least
`((5h)^2/|S| - 5h)/2`. With (h,|S|)=(16,35) this is greater
than 50, and with (18,41) it is also greater than 50. Any pair that
does not intersect in a coordinate three-face destroys at least
five units from the baseline 60, so at most one of the ten pairs
can be of that kind.

There is a clique of four in the three-face adjacency graph and
the fifth has three neighbors in it. By the star/top classification
in [the geometric packing proof](PROOF.md), all five therefore
lie in a common star or top. A star is impossible since it would
need at least 6+5(h−6) distinct squares. Inside a top, five chosen
facets either have distinct fixed axes or one doubled axis. With
one double there are three singles and one absent axis. A square
in three selected facets must use the absent coordinate as one
of its two free axes; the other free axis is the doubled one
(giving one square), or one of the three singles (giving two
squares each). Thus there are at most seven triple-membership
squares. No square has membership above three. There are at most
`2|S|+7` incidences, less than 80 at 35 or 90 at 41. Only the
case of five distinct fixed axes remains.

## Parity inside a top with distinct fixed axes

For each of the five coordinates call its chosen facet's fixed
bit the preferred bit. A square has membership equal to the
number of preferred bits among its three fixed coordinates.
Let a,b,c be the counts of chosen squares in the ambient five-face
with exactly three, two and one memberships, respectively.
Then a≤10, b≤30 and a+b+c≤|S|. The total on the five facets
is `I=3a+2b+c`.

There are twenty coordinate three-faces in this five-face with
one fixed preferred bit and one fixed nonpreferred bit. Each
contains precisely three possible squares of membership two
and three possible squares of membership one. In the reference
selection of all 30 double squares and no single squares, each
such three-face would have odd intersection. Omitting a double
square or adding a single square changes parity in exactly two
of these twenty three-faces. Thus `(30-b)+c≥10`, or `b-c≤20`.
Also, each intersection of two preferred facets has even
intersection with S; summing over the ten pairs yields
`b+3a≡0 (mod 2)`, so b and a have the same parity.

For |S|≤35, the trivial upper `I≤2|S|+a≤80` can reach 80
only with a=10, b=25, c=0. That violates both parity consequences.
For |S|≤41, we have two bounds
`I≤3a+40+3c` and `I≤82+a-c`. Adding the first and three
times the second gives `4I≤286+6a≤346`, so I≤86, below 90.
This completes both bounds. No assumption on the relative
location of other squares outside the five-face is needed.
