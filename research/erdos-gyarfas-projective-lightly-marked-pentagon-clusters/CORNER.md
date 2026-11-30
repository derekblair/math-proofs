# A local donor constraint for a P1 marked corner

Consider the unique marked vertex of a P1 pentagon. Its two
neighboring faces across the two incident 01 edges share the
third edge at this cubic vertex. By the exact face adjacency
tables, no quadrilateral and no pentagon other than P1 can
meet P1 across 01. In particular if neither of those two
neighbors is P1, both have degree at least six.

The attached source enumerates every possible neighbor tag
multiset at those edges, tests each two-face union with P1,
and then requires compatible outer shoulder tags on the
shared third edge. It tests both the union boundary of
the two neighbors and the union boundary of the three
faces. Those are simple: in the three-face case the
selected faces meet exactly at one common primal vertex
and their three pairwise shared edges all end there.
The conditional tag counts remove the centralized mark
once for the pair and entirely for the three-face union.
The enumeration finds no survivor with both degrees six
or seven, nor with degrees six and eight. Thus at least
one degree is at least eight, and if either is six, the
other is at least nine. This gives a possible donor for
such a corner but does not assign or bound the donor's
collective charge. Replay with python3 corner.py.
