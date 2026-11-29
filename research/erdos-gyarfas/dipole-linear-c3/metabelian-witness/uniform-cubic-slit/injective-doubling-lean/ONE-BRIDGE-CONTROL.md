# A necessary restriction for the one-bridge slit theorem

Take F=C9, T=I and a=b=1. Both marked maps are proper, but (T−I)(b−a)=0.
The one-bridge slit is the circular two-rail ladder on nine columns with
each rail edge subdivided once, and each rung of length one. In the actual
slit coordinates the rung sites are (L,0,t) and (R,1,t), t∈C9. The two
rails have opposite increasing orientations, but the same undirected
connections between successive column labels.

Orient a simple cycle. Across the boundary between consecutive columns
the signed number of rail edges in the cycle is constant by conservation
at each column. The magnitude is at most two. If it is two, both rails
go the same direction across all boundaries: these edges are two disjoint
closed rails, contrary to a single cycle. If the magnitude is one,
exactly one of the two rail edges is used at each boundary. There are
nine such edges of length two and k rungs, where k is even and at most
eight. For any even k, specifying its columns and the first rail gives
exactly 2*binom(9,k) possibilities. If the signed number is zero, each
used boundary has both rail edges, one in each direction. Its set of
used columns is connected. It must miss at least one boundary, since
otherwise it contains the two whole rails, with no room for a rung.
It is therefore a rectangle on d consecutive columns boundaries, with
exactly two rungs, and length 4d+2 for 1≤d≤8. There are nine rectangles
for each d. This covers all simple cycles and gives lengths
6,10,14,18,20,22,24,26,30,34, none dyadic.

The standard-library script verify_ladder.py independently constructs the
actual slit from its marked edges and enumerates every simple cycle (count
each cycle twice, once in each direction from its smallest vertex).
The conclusion is about one retained slit bridge per fiber value, not
the original strip with both bridge families or any larger cubic graph.
No novelty or unrestricted Erdős–Gyárfás claim is made.
