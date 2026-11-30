# Four Hamilton decompositions force a three-mark decomposition obstruction

Let a simple quartic graph on at least eight vertices have exactly four
unordered Hamilton decompositions. In **each** displayed Hamilton cycle R
of any of those decompositions, there is a matching of three edges such
that only the displayed decomposition puts the three edges on the same
cycle. Hence any different spanning cycle through those three marked
edges would necessarily have a disconnected complementary 2-factor.
This is a conditional result. It does not produce a simple quartic graph
with exactly four decompositions or refute the ordinary three-mark
question.

## Edge types from decomposition parity

Number the four decompositions D0,D1,D2,D3 and orient their two colors
so that one fixed edge e0 of R is red in each; D0 has red cycle R.
By [Thomason's two-edge decomposition parity](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf),
for any edge e its four color choices have even parity: an even
number put e with e0. Relative to D0, e therefore changes color
in none or exactly two of the other three decompositions. Define
its type to be the set of those changed indices. The four possible
types are 0,12,13,23.

At a vertex, for each Di the number of incident edges that change
from red to blue equals the number that change from blue to red.
For type differences a,b,c between incident red and blue counts
in types 12,13,23, this gives a+b=a+c=b+c=0 as three separate sum
equalities. Thus a=b=c=0. Type 0 is balanced too since both
colors have degree two at the vertex. So the red and blue edges
of any one type have equal incidence counts at every vertex.

Every realized type consequently occurs on R. No type occurs
there exactly once: a unique red edge of that type would force
the unique blue edge of that type to join those same endpoints,
contradicting simplicity. There are at least three types:
type 0 occurs at e0, and if there were only one nonzero type, its
missing coordinate would give a repeated decomposition.

## Find three nonadjacent red edges of distinct type

In a cycle of length at least eight, if there are three realized
types, each with at least two edges, choose two positions in each
of two types and three in the third (one type has at least three).
Keep one extra position as an ignored filler. If there are four
types, choose two in each. Compress the cyclic sequence to the
eight retained positions. This can only add adjacencies, not
remove adjacencies between retained positions, so it suffices to
find a nonadjacent rainbow triple in the octagon. The finite cases
are (2,2,3,1) with the last type unavailable, and (2,2,2,2).
Rotate to start at a position of the first type.
[Lean](FourDecompositionTypes.lean) checks both finite cases in
the kernel; [an independent replay](replay-rainbow.py) uses
literal multiset permutations.

In every nonreference decomposition, exactly two of the four
types switch color relative to D0. Three distinct types cannot all
switch or all stay. Thus in D1,D2,D3 our three marked red edges
cannot all belong to the same cycle. Their nonadjacency means
they are disjoint as edges of R.

## Verification and open boundary

Lean checks the incidence equalities, four-type parity implication
and the octagon certificates. The graph reduction uses Thomason
and the cyclic compression above, not an end-to-end Lean proof.

A separate literal [census](census.cpp) through order eleven found
no four-decomposition graph among unions of the natural red cycle
with all labeled disjoint blue cycles up to orientation. Minimum
decomposition counts for orders 5 to 11 were 6,6,8,8,10,10,12.
This is computational and does not make a general lower-bound
claim. The search for small counts at order at least fifteen
remains separate from the conditional theorem. Skupień's primary
[2006 announcement](https://doi.org/10.1016/j.endm.2006.06.032)
and [2009 paper](https://doi.org/10.1016/j.disc.2008.11.003) give
large simple constructions with exactly sixteen decompositions;
small-order minimum counts here do not imply an unbounded linear
lower bound. No priority claim is made.
