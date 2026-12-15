# Five empty squares are impossible at 683 edges

A square-free 683-edge subgraph of Q8 must have at least **six empty
coordinate squares**. This is a computer-assisted restriction, not a
claim that 683 itself is impossible. The prior analytic bound is five.
For the degree-{5,6} branch, see [the four-opposite replay](EMPTY5-REGULAR.md).

Use z,o,e from [EMPTY4.md](EMPTY4.md), and suppose z=5. Then o+e=4.
A vertex of degree four contributes a deficit one relative to five
and degree penalty one; a degree-three vertex contributes deficit
two but penalty three. No smaller degree is possible because e≤4.
Degree-seven or degree-eight vertices give positive penalty but never
belong to an empty square. Thus the following resource weights have
total at most four:
* each oriented opposite square O, weight one;
* each degree-four vertex L, weight one;
* each degree-three vertex T, weight two.

Within an empty root use the opposite witnesses from full attachments
and the deficit vertices in that root. At least two resource units
are needed, by the full-attachment lower bound 2 minus its total
deficit. If two empty squares share an edge, its other direction
causes a repeated external missing direction in each and increases
the lower bound by one. If two distinct shared edges produce the
same other direction, that direction is missing at at least three
corners, so the repetitions still count twice.

Make a graph on these resources. Connect opposite witnesses if they
have distinct occupied directions and a common compatible root;
connect a vertex resource to an opposite if they can meet along
a compatible root; connect two vertex resources if they belong to
a common coordinate square. Each actual empty root can be charged
to one connected component: its deficit vertices and a chosen
opposite from each full external direction are pairwise adjacent
resources whenever distinct. A root using a single T also fits.

## Components with at most three units

A one-unit component cannot support a root. For two units, an
opposite pair supports at most one root (two such roots share the
same edge and require a third witness); O+L supports at most one
root (fixed L and O would make multiple roots share the same missing
edge, needing two witnesses); two L support at most one root (two
roots containing them both would share their joining edge, needing
a witness); T alone supports at most two roots (pairs of missing
directions at T cannot overlap).

For three units the maximum is three, as follows.
* OOO: if four roots existed some pair of witnesses repeats, then
  those two share an edge and need all three witnesses. Any further
  root shares a witness pair with both and must contain the same
  edge; its endpoints miss only two other directions.
* OOL: at most one root without the degree-four vertex, or two such
  roots share a witness pair and need three witnesses. Three roots
  with L would force a repeated witness; the two corresponding
  roots share a missing edge and hence both witnesses. The third
  shares one of their witnesses with L, thus the same missing edge,
  which can only supply two roots through its degree-five endpoint.
* OLL: there are at most two roots containing exactly one L, since
  multiple roots using the same L and O share an edge and need two
  witnesses. Roots with both L are unique if the L are nonadjacent;
  otherwise three roots sharing their joining edge require two
  witnesses, so there are at most two. If there are two, both
  must use O via that edge. Both L then belong to the same level
  orthogonal to its occupied direction; a root with just one L
  would also use O in that level and contain both vertices, impossible.
* LLL: every root needs at least two L. No pair of L can be repeated
  when one of the roots has just two L, since a shared edge then
  requires an opposite witness. Two distinct roots cannot both
  contain all three vertices. Thus there are at most three roots.
* T+O: every root uses T; with no deficit vertex two witnesses
  would be needed. Each root corresponds to a pair among its five
  missing directions. If its pair intersects two other root pairs,
  the repeated directions give two losses (even if the two repeats
  use the same other direction), requiring two witnesses. The
  graph of these pairs on at most five directions consequently
  has only isolated edges or two-edge paths, hence at most three
  edges.
* T+L: every root uses T. Roots without L cannot share an edge
  with any other root; otherwise they require a witness. There
  are at most two roots also containing L: if they are nonadjacent
  there is at most one; if adjacent, three roots on their common
  edge would need a witness by the two repeats. Two roots with
  L consume at least three distinct directions at T, leaving room
  for at most one disjoint pair. This gives at most three roots
  in all cases.

Thus if five roots exist there is one connected component of
weight four. In particular the resource total equals four and
**every degree penalty is used at unit cost**. So the only possible
low-degree vertices are exactly e vertices of degree four (no T,
which would leave a wasted unit); there are also no degree-seven
or degree-eight vertices. There are exactly 4−e opposites.

## Four units

If e=4, there is no opposite and at most four degree-four vertices.
Roots with exactly two of them cannot share an edge with any
empty root. On each degree-four vertex such roots consume two
pairwise disjoint missing directions, allowing at most two such
roots through the vertex. If all roots have exactly two degree-four
vertices this bounds their count by four. A root with at least
three degree-four vertices is determined by any three of those
vertices, so there are at most four such roots. If there is one
such root, the other roots have at most two available incidences
at an untouched fourth degree-four vertex, and at most one incidence
at each touched vertex. This permits at most two roots of the
two-vertex type. If there are two such roots, their common degree-four
vertices each use at least three missing directions and can no
longer participate in any two-vertex root (which would need two
new directions). At most two other vertices may each participate
once, allowing at most one two-vertex root. If there are three or
four such roots, each degree-four vertex participates in at least
two of them (distinct triples, and a four-vertex root already
determines every triple). Thus there is no two-vertex root. None
of these possibilities gives five roots.

For e=0,1,2,3 there is an opposite. Normalize one to a fixed
oriented coordinate square by a cube isometry. Enumerate all
connected four-resource rosters with exactly e low vertices. In
each roster enforce the fixed edge bits and degree budget, and
enumerate exact five-root selections with enough compatible
resources. Every outside direction without an opposite it can use
requires a missing attachment; try all legal attachment choices.
At completion use at most three missing edges per ordinary vertex
and four per nominated degree-four vertex. We do not require these
leaves to extend to actual full graphs: absence of all matching
leaves suffices because the search uses only necessary conditions.

Run from this directory (C++20):
    
    g++ -O3 -std=c++20 five_empty_local.cpp -o five_empty_local
    ./five_empty_local
    g++ -O3 -std=c++20 five_empty_tokens.cpp -o five_empty_tokens
    for e in 1 2 3; do ./five_empty_tokens 0 "$e"; done

Per output row, the quadruple count is the set with compatible
fixed bits and the preliminary missing-edge cap four; passing the
actual caps is checked before the candidate root search. The
five-root count is the set surviving the bit and actual-degree
checks before the attachment solver. Nothing survives in any
branch. Reruns anchored at oriented opposite 1777 give the same
mathematical result. This does not resolve any candidate with six
or more empty squares.
