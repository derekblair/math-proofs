# An elementary abelian rank-four local action is impossible

An order-12 elation quotient cannot have a derived K12 one-factorization
whose local vertex automorphism group contains an elementary abelian
group of order 16. The result is unsigned and does not assume that
the action respects any particular unsigned partition or extends to
the quotient. Combined with all previous local automorphism
exclusions, the remaining local automorphism groups are elementary
abelian of order at most eight. This is not a complete exclusion of
order-12 planes with involution or of order-12 plane existence.

## Which group action must be covered

A nontrivial involution of a K12 one-factorization has at most four
fixed vertices ([Seah–Stinson, Lemmas 4.2–4.3 and Table 2](https://doi.org/10.1090/S0025-5718-1988-0929557-1)).
For positive fixed count f, all edges between fixed vertices have
fixed colour, and invariant matchings match fixed vertices among
themselves. Thus precisely f−1 colours are fixed. Since each such
colour covers the moved vertices internally, k transpositions give
f−1≤2k−1. If k=3 then each of f−1=5 matchings must use at least one
of the three transposition edges, because the moved pairs without
an internal edge are grouped two at a time. This is impossible.
The cases k=1 or 2 were already precluded by f−1≤2k−1.

Let G≅F2^4 be an elementary abelian subgroup. On each vertex orbit
of size 2^d, the action is regular modulo its kernel. The kernel is
the stabilizer of any point in that orbit because G is abelian.
If a collection of vertex orbits covers at least five vertices, its
common kernel is trivial by the fixed-point bound; thus the sum
of its d values is at least 4. Consequently all vertex orbits must
have size four: a size-eight orbit alone would force rank≤3, a
size-four orbit together with a singleton or size-two orbit would
force rank≤3, and without sizes four or eight one can cover five
vertices with at most three size-two orbits plus singleton orbits.
Lean replays the orbit-size reasoning as a finite arithmetic check.

Write the three vertex orbits A,B,C with labels F2². Their kernels
have dimension two, and any two kernels meet trivially. Use quotient
coordinates x and y for A and B. The translation on C has form
Lx+My with L and M invertible, since its kernel meets each of the
other kernels trivially. Relabel A and B by L and M. We therefore
need only the action x,y,x+y on the three orbit copies.

## Complete 288-member coverage

For each vertex orbit I its kernel H_I pointwise fixes its four
vertices; every nonzero element in H_I fixes exactly these four.
The three colours covering the internal K4 edges are precisely
the colours fixed by each such element, by the f−1 count. The
group preserves their set since it preserves all internal edges.
They restrict to the three individual perfect matchings of K4,
each of which is preserved by translations of F2² (all its edges
have the same difference). So G fixes all three colours individually.
For H_I there are exactly three fixed colours, hence those three
colours are the same for every I. Each is determined by its three
difference directions, one in each vertex orbit; choose an arbitrary
bijection from A's three directions to each of B's and C's, 36 choices.

The other eight colours use only cross edges. In each matching,
the three cross types A–B, A–C, B–C have two edges apiece, from
the condition of degree one on each set of four vertices. The
G-action on each cross type is regular, because the two endpoint
kernels intersect trivially and the 16 edges exhaust the orbit.
Thus a matching stabilizer has order at most two: it acts freely
on its two edges of a specified cross type. Eight residual colours
force one orbit of eight matchings with a stabilizer K of order two.
Its generator (x,y) has x,y,x+y all nonzero (otherwise some nonzero
element of an H_I fixes a residual colour). The common GL(2,2)
preserves the diagonal translation model and sends any such ordered
basis to (1,2), so normalize K to this choice.

In each of A,B,C, K pairs the four vertices into two pairs. A
K-invariant residual matching uses one pair to meet each other
vertex orbit, either of two choices independently in each vertex
orbit. For each of the three resulting cross-pair matchings two
alignments are available. This gives 2^6=64 possible residual
matching representatives, split into eight G-orbits. Both
enumerators (every perfect matching filtered physically, or direct
choices of paired directions) generate exactly these same 64 and
their eight orbits. Combine with the 36 internal options. Each of
these 288 normalized labelled factorizations is independently
validated as an exact edge partition. Up to relabeling any containing
G must appear in that enumeration; distinct labelings here need
not be nonisomorphic.

## Root test and independently repeated exclusion

The 12×12 array of 6×6 permutation blocks of an elation semibiplane
and its pair incidence counts are from
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
The twelve columns incident to a root row, one per class, are K12
vertices, and the other-class rows correspond to their pairs.
Each other-class row block is one matching colour. A nonroot column
of class j uses one incidence in the root's row class (its anchor)
and a rainbow 2-factor on K12−j. Across the five non-root columns
in class j these factors partition K12−j. This follows from
column pair intersections (degree two at each k≠j) and permutation
blocks (one edge per colour and each edge in one nonroot column).
Columns in distinct classes have two common rows, exactly one of
which can be a common anchor. Hence any two such partitions must
intersect in a table with every row and column a permutation of
(1,2,2,2,2), even if one ignores consistency of anchor identifications
across multiple classes.

The exact search for each deleted class picks one edge of each
colour with degrees bounded above by two. Eleven edges on eleven
vertices force all degrees to be two. Matching exact cover by
those factors gives every unordered local partition by branching
on any uncovered graph edge. Compare all pairs from classes 0,1,
and extend every surviving right partition into class 2. A full
quotient must pass the 0→2 test too. One implementation translates
the deleted-0 domain by two separate vertex actions x=1 and x=2
(with y=0) to obtain the other domains. It treats their choices
independently and does not presume one action maps 0→1→2.
The other implementation directly generates all three domains,
with independent edge indexing and branching order.

Totals: 147,712 local factors, 46,752 local partitions, 9,592,960
ordered 0→1 partition pairs, 11,008 compatible links and 3,072
two-step paths, none compatible across the remaining 0→2 edge.
Both exact scans agree on all 288 rows.

`sh replay.sh` regenerates both lists, both full scans, and Lean
checks of the small orbit-rank and generator arithmetic. The
incidence proof and the larger bounded exhaustive replays are
not formalized in Lean. Set TMPDIR to your isolated workspace.
