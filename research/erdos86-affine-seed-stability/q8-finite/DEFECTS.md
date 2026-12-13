# A 683-edge example in the eight-cube must have at least 17 even squares

This is an exclusion around the odd-square subclass, not a resolution of
`ex(Q8,C4)` or of the asymptotic Erdős problem. Zhou et al.,
[arXiv:2611.27284v2](https://arxiv.org/abs/2611.27284v2), give
`682 <= ex(Q8,C4) <= 683`. The only external mathematical input below is
Minamoto's independently certified [odd-square upper bound
682](https://github.com/minamominamoto/c4free-hypercube) (the value is
historically attributed there). The argument below is analytic, not Lean-checked.

## Small cubical defects

For an edge set S, put D equal to its even squares (0, 2 or 4 edges). On
each 3-face D has even cardinality: summing the parities on its six
squares uses each edge twice, and six is even. Call any set of squares
satisfying this restriction a square cocycle, regardless of origin.
Toggling an edge changes D by the star of squares containing that edge.

1. A nonzero square cocycle in Q_n has weight at least n-1. A chosen
   square belongs to n-2 three-faces, each of which requires another
   chosen square. No two of these three-faces share any square other
   than the chosen one.
2. If two opposite coordinate facets both have nonzero restrictions,
   they contain at least 2(n-2) chosen squares between them. If there
   is no such pair of facets, all chosen squares share a vertex v:
   in each coordinate, all chosen squares fixing that coordinate
   agree on its value. View the chosen squares at v as pairs of
   directions. Every direction triple contains an even number of
   these pairs, so the pairs form the cut of a subset of k directions
   in K_n (fix one direction and use its incidences to recover the
   sides). The weight is k(n-k). The defect is then the sum, over
   F_2, of the stars of the k corresponding edges at v, or the
   n-k complementary edges.
3. Thus any nonzero cocycle of weight less than 2(n-2) is the star of
   one edge (take k=1 after complementation). In particular in Q7
   the only nonzero weight below 10 is 6.

Now take a cocycle of weight at most 16 in Q8. If all squares share a
vertex, the only weights are 0, 7, 12, 15, 16, with respective edge
repairs 0, 1, 2, 3, 4, all at one vertex.

Otherwise split along a coordinate with nonzero restrictions H0 and H1.
Identify the crossing squares with an edge set V of Q7. A crossing
3-face gives dV = H0 + H1, where d sums bits around each Q7 square.
The nonzero weight pairs possible in the two facets are (6,6), (6,10)
and (10,6). The latter two have V empty by the budget, and are impossible
since this would make H0=H1. In (6,6), write H0=d{e0}, H1=d{e1}
using item 3. Then d(V + {e0} + {e1})=0. An edge set with zero square
sums is a cut: sum bits on a path from the origin; exchanging two
consecutive moves or cancelling two identical moves preserves the
sum, so the vertex potential is well-defined. The seven-cube has no
nonempty edge cut of size below seven. This follows by induction on
dimension: a cut partial in both layers has two smaller cut boundaries;
partial in exactly one layer has one smaller boundary plus a crossing;
with neither layer partial a nontrivial cut is the full layer matching.
Since |V + {e0} + {e1}| <= 4+2 < 7, V is exactly the symmetric
difference of the two singleton sets. Hence the total defect weight is
12 or 14, and toggling e0 in the first facet and e1 in the second
repairs it (including when e0=e1 in projected coordinates).

## Odd-square augmentation

In any odd-square subgraph S of Q8 with at least 679 edges, a vertex
flip preserves odd-square parity and changes the size by 8-2d(v).
The upper bound 682 therefore gives minimum degree at least 3. Each
parity side has at most one degree-three vertex, since flipping any
two vertices on that side changes four edges net and preserves parity.

Call a missing edge *addable* if adding it to S alone remains
square-free. Every one of the seven squares through an addable edge
has exactly one retained edge. Thus its endpoint degrees sum to at
most seven: the two incident radial edges are distinct in each square
and cannot both be retained. Every addable edge touches a degree-three
vertex. A degree-three vertex v can have at most one addable neighbor
of degree four. Indeed, such a neighbor u must retain all four incident
directions other than vu and the three occupied directions at v. Two
such neighbors would then place both outer edges in the square through
their two missing radials at v, contradicting its single retained edge.

In fact no square-free augmentation adds more than two edges. If there
are three, the preceding bounds force two degree-three vertices x,y,
their addable common edge, and one addable degree-four neighbor of each.
Let a be the direction of xy, and b,c those of the two outward additions.
The retained directions at x and y are disjoint, so there is exactly
one direction other than a missing at both. The degree-four neighbor
of x must retain its edge in direction a; the square on directions a,b
at x forces direction b absent at y. Likewise direction c is absent
at x. Hence b=c is the unique shared missing direction. The three
added edges then lie in one square, whose fourth edge was retained.
That square would become full. When |S| is 681 or 682 every degree is
at least four (one degree-three flip would exceed 682), so there is
not even one addable edge.

## Apply to 683 edges

If a square-free 683-edge subgraph has at most 16 defect squares, the
classification repairs it to an odd-square graph with at most four
edge toggles. If the repair uses zero toggles the odd-square upper bound
applies directly. For one or two toggles the original must be a pure
augmentation of a 681- or 682-edge odd-square graph, which has no addable
edge. For three toggles the only possible odd-square sizes are 680 and
682; the first would require three additions, and in the second case
the repair edges are incident to one vertex with two additions and one
deletion. For four toggles the only possible odd-square sizes are 679
and 681; the first would require four additions, and in the second case
the repair edges are incident to one vertex with three additions and
one deletion.

For the two mixed cases, let g be the single deletion at the common
vertex v and e,f be two additions there. Since S has minimum degree
at least four, each missing addition has a blocking square in S. It
can survive the deletion only when it has exactly one blocking square:
the unique square it shares with g. The endpoint degrees of such an
edge sum to at most 8 (two radial edges from its blocker and at most
one each from the other six squares), so both endpoints have degree
four. For e, the other six squares must each contribute one radial.
Consequently the neighbor along e retains the edge in the direction
of f: v has no retained edge there. Conversely the neighbor along f
retains the edge in the direction of e. The square spanned by e,f
then has precisely two retained edges in S, a contradiction to
odd-square parity. This handles both mixed cases and proves the
17-defect requirement.
