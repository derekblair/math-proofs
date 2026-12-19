# Adjacent degree-ten exceptions: a scoped finite exclusion

Use the support-28 surplus-two selected-minimal reduction and the signed
ordinary/exceptional packet completeness lemma from the preceding #179 lanes.
For the exceptional degree list (9,9,10,10), index those vertices 0,1,2,3
in degree order. The exceptional underlying graph is encoded by the bits
for 01,02,03,12,13,23 (least significant first). Low/mid/high status
means selected codegree 2/3/4, not degree in the ambient graph.

This package excludes underlying family 32 in all statuses. When edge
23 is low, it also excludes families 33,34,35,38,39,42,43,44,45,46,47,62.
This covers every allowable exception graph when the degree-ten
exceptional edge is low: 223 distinct signed configurations up to the
independent swaps of the two degree twins. Including the two additional
signs in family 32 gives 225 cases. The remaining adjacent mid/high
cases and the nonadjacent cases are not decided.

## Bounds justifying the reduced packet search

A two-exception P group has nonadjacent exceptional parents, so if 23 exists
then at least one of its parents has degree 9. Protected degree-nine charts
have at most three high slots and at most one edge induced there. Hence each
P group has size at most three and its reciprocal-bridge graph has at most
one edge. One edge on two or three indistinguishable vertices is unique up
to permutation. A degree-nine exceptional vertex is incident to at most
one reciprocal bridge across its groups. A degree-ten exceptional vertex is
incident to at most two: its groups are pairwise disjoint and a distinct
bridge consumes two of its at most five high slots. Every bridge touches a
degree-nine parent, so the total D of bridges is at most two.

If x and k are the numbers of high and low exceptional edges, the inherited
surplus inequality gives Q/2+R <= x+D-k <= 7. Here Q counts one-exception
high endpoints and R counts zero-exception high intermediates, including
those on pure R cycles. Thus at most one pure R cycle (minimum length four)
can occur, and the same bound limits the lengths of all Q--R--Q paths.
Every bridge, path ordering, endpoint assignment, and possible cycle length
within those limits is enumerated. The per-exception high-slot budget also
counts high exceptional edges, P parents and Q endpoints already assigned.
The typed completion retains the same selected-link atlas and constraints as
the preceding exact packet; a stopped search at the vertex cap would not
certify exclusion. Every claimed status has zero cap and whole-terminal
counts in both modes. The Fano flag positive control is accepted in both.
No Lean claim is made.

The literal record contains 126 status representatives across these disjoint
scopes. The fixed-exception isomorphism test is an exact signed seed symmetry
reduction, not an assumption about the rest of the graph.
