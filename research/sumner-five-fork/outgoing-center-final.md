# Mixed five-core fork: complete outgoing-center finish

This closes the last optional bundle in the five-fork reduction. The core is b,d→c→w→a, with x≥2 incoming leaves at a and only outgoing leaf bundles y,z,r≥1 at b,d,c. Swap the two sources so y≥z. Let t=y+z, T=t+r, n=x+T+5, M=2n−2, and D=M−1=2x+2T+7.

Suppose a host avoids the tree. The same proper-core pivot at a used in the earlier notes gives maximum indegree at most 2T+5, hence minimum outdegree at least 2x+2. The pivot at b gives maximum outdegree at most

    F = 2x+2z+2r+5,

hence minimum indegree at least 2y+2. Indeed each pivot uses the known capacity of the proper remainder with at most four internal vertices, and demands at least n−1 total seats on the appropriate side to reserve its removed leaves. If this n−1 demand were the larger of the pivot conditions, averaging would already supply the pivot, so the displayed cap follows in any avoiding host.

For the pivot at c let

    P = max(2y, y+1+2z),       C = max(2x+2, x+r+2).

Indegree P suffices: embed the y-leaf outstar b in the predecessors, leaving at least 2z vertices among them for the z-leaf outstar d. Outdegree C suffices for the in-arborescence w→a with x incoming original leaves at a, using its bound 2x+2, and to retain r successors for c. The two sides are disjoint. If y≥2z−1 then P≤2y+2 and every vertex has enough predecessors. Minimum outdegree is already ≥2x+2, and the mean x+T+7/2 exceeds x+r+1, so some vertex meets C as well. Thus only y<2z−1 remains, in which case P=y+2z+1.

Avoidance therefore partitions the host into low L and high K:

    L = {outdegree≤C−1},       K = {indegree≤P−1} = {outdegree≥G},
    G = D−P+1 = 2x+y+2r+7.

These sets are disjoint because G>C. If L is nonempty then r>x (otherwise C=2x+2 and the a-pivot floor excludes L); induced averaging bounds |L|≤2x+2r+3 and so |K|≥2t+5. In this case take a of minimum outdegree, necessarily in L. The set S=N⁻(a) has size at least D−C+1=x+2t+r+6. Every c in K has a successor w in S: otherwise at least |S|−1 vertices of S would enter c, exceeding P−1. If L is empty, take a of maximum indegree, so |S|≥n−1.

## If z≤2x+r+5

Then G≥T+2. If L is nonempty, choose c in K with at least two K predecessors (by averaging |K|≥2t+5), use its guaranteed successor w in S, and designate the two K predecessors of c as b,d. All roles are distinct since a is low and c→w. If L is empty, choose c in S with at least two in-neighbors and one out-neighbor in S: at most three vertices have internal indegree≤1 and at most one is a sink, whereas |S|≥n−1>4. Designate b,d among its S predecessors and w among its S successors. All relevant roles are in K since K is the whole host.

In either case b,d have at least T−2 exterior successors each and one has at least T−1 (they cannot both dominate one another). Since r≥1, these bounds permit assigning the t= y+z original leaves at b,d by Hall. At c there are at most two outgoing arcs to the rest of the core (b,d are known predecessors), so c still has at least T exterior successors. Add its r outgoing leaves after the t earlier choices. The sink a has at least n−1−4=x+T exterior predecessors, completing its x leaves.

## If z≥2x+r+6

Let U be the vertices of outdegree at least n−1=x+T+4 and H the vertices of outdegree at least t+4. Then U⊆H⊆K: the first inclusion is immediate, the second uses C−1<t+4 and the low/high partition. The degree sum with F above gives

    |U| ≥ (x+t+r+4)/(x+z−y+r+2) > 3.

Indeed the mean exceeds n−2 by 1/2. The denominator must be positive in any avoiding host, since F≤n−2 would contradict the mean. It is at most x+r+2, whereas the numerator is at least 5x+3r+16 because y≥z≥2x+r+6. Thus |U|≥4.

If L is nonempty, choose c∈U with at least two K predecessors and at least one H predecessor. To see such c exists, at most three vertices of K have fewer than two K predecessors and at most one vertex of H has no H predecessor. If the union of these two bad sets covered U, then U consists of exactly the three first-type bad vertices and the fourth second-type vertex. The three first-type vertices form a directed triangle and receive no arc from any other K vertex: the three indegrees in their induced tournament sum to three and each is at most one even in K. Thus this triangle, contained in U⊆H, dominates the fourth U vertex, contradiction to its having no H predecessor. Now take the guaranteed successor w in S, and take b an H predecessor of c, d another K predecessor. None equals a (a is low), nor w (c→w).

If L is empty, choose c from U distinct from a, with an H\{a} predecessor b and a successor w in S. At most one vertex of the induced H\{a} has no predecessor there. For c∈S at most one such candidate could be a sink of S; for c outside S and different from a, c's outdegree≥n−1 exceeds the at most n−2 other vertices outside S, ensuring an S successor. Excluding also a removes at most three choices from U. Finally c has at least 2y+2 global predecessors by the b-pivot floor, so designate another predecessor d distinct from a and b; it automatically lies in K and is distinct from w.

In either case b has at least t exterior successors because b∈H; d has at least z because d∈K and G≥z+4. Assign z leaves at d first and y at b next. The chosen c∈U has at least T exterior successors (again only two core vertices can be its out-neighbors), so add its r leaves. The pivot a has at least x+T exterior predecessors, so its x leaves can be assigned last. This contradicts avoidance and completes the last fork family.

The proof is analytic and uses neither a large upper-order theorem nor additional window models.
