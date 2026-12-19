# Three reciprocal bridges in P23 force an exceptional fifth shared neighbor

Let a=2,b=3 be the two nonadjacent degree-ten exceptions in the
(9,9,10,10) profile. P23 is their common high ordinary-neighbor group.
By the existing five-cycle removal, |P23|<=4. Write d23 for its number
of reciprocal bridges, which are exactly its induced edges. Each ordinary
member has at most two reciprocal neighbors, and the selected graph is
K4-free, so induced triangle on P23 is impossible (together with a).
If d23=3, P23 consists of an induced P4.

Let x,y be the common receivers other than the internal P4 neighbor
at the two P4 endpoints. Each ordinary member has exactly two common
receivers; both internal members already use both, and each endpoint
uses one internally. Thus x and y lie outside P23, cannot be adjacent
to either internal vertex, and their equality is equivalent to adjacency
of either to the opposite endpoint. They are slots in the chart of a
and in that of b. The protected degree-ten atlas in p4_atlas.py gives
only shared endpoint receivers: x=y (30 charts/embeddings with four
high slots and 30 with five). Since its two incident P4 endpoint
edges are low and their triangle completions are precisely a,b,
x's chart has two low slots with identical neighbor set {a,b}.

If x were ordinary, its identical-low slots force a,b both high in its
chart, so x would be in P23, a contradiction. Thus x is one of the two
degree-nine exceptions. Its two degree-ten incidence codegrees are
either (4,4) or an ordering of (3,4). In the former case x has at most
one high slot left; the latter is supported only by a chart having
exactly one high slot, exhausted already. Therefore x cannot be a
parent of any reciprocal bridge outside P23. Neither a nor b can host
a different-group bridge either, since already four high slots are
occupied in each, whereas a bridge in a different group needs two.
Consequently d23=3 forces D=3. In particular, it cannot give the D=4
branch with a reciprocal bridge in P01.

If d23<=2, every other bridge consumes the sole bridge quota at a
degree-nine parent. Thus D<=4, and D=4 requires d23=2 plus two narrow
bridges. Those must each use a different degree-nine parent and no
P01 bridge; each therefore also uses a 10-parent. If |P23|=4, no
10-parent has two slots left. Thus |P23|=3, inducing P3, and the
two narrow bridges use different ten-parents (each ten-parent has
only two remaining high slots). This saturates the high slots of
both ten-parents; no high exceptional edge can meet either of them.
