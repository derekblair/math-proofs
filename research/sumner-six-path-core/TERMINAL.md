# Order-21 six-vertex path core terminal finish

The [width reduction and plain directed legs](PROOF.md) account for 89 terminal classes. This note closes the other 363. Spine vertices 0..5 are in undirected path order. The spine arrows point toward sink a at position 1 (word 1) or position 2 (word 3). The short source b is at 0, the long source d at 5, and the outward-leaf-bearing second long vertex, when present, is j=4. The heart after deleting leaves has six vertices.

In the following arguments every unlabelled use of a proper shorter path core is governed by the all-order path-core-at-most-five theorem in [#271](https://github.com/derekblair/math-proofs/blob/d59663eaad6d6c0cdec60dab09e6f3e0a08ac0dd/research/sumner-five-path-core/PROOF.md) and its predecessors.

## One additional incoming leaf at the short source

There are x≥2 inward leaves at a, y≥2 outward leaves at d, and exactly one leaf e entering b. The long leg is d→u→v→w→a, the short path e→b→a. Here n=x+y+7. Choose d as a maximum-outdegree vertex. If its outdegree D≥max(2x+10,n−1), removing d and its y leaves leaves a smaller-spine tree on x+6 vertices. Embed that tree within N⁺(d), then add the y leaves using D≥n−1.

Otherwise the maximum outdegree is at most 2x+9. Let H consist of vertices of outdegree ≥y+5, the rest having outdegree ≤y+4. The mean y+x+5.5 gives

    |H| ≥ (x+y+6)(2x+3)/(2x−y+5) ≥ (7/9)(x+y+6).

The denominator must be positive in this branch. Choose a of maximum indegree and S=N⁻(a), so |S|≥x+y+6. If S∩H contains at least four vertices, use a directed path on four of them for d,u,v,w. Otherwise U=S∖H has at least x+y+3 vertices. At most two vertices of U fail to start a directed two-edge path inside U. Delete them as candidate starts. If there were no edge from H∖{a} to the remaining ≥x+y+1 starts, some such low vertex would have outdegree at least

    |H|−1+ceil((x+y)/2) ≥ (23/18)(x+y)+11/3 > y+4.

This is impossible. Thus a high d reaches a low u with a two-edge path inside U, and the last vertex enters a. The long spine and a use five vertices, leaving d at least y+1 usable successors. Place y outgoing leaves there. At most four long vertices and y leaves were removed from S, so at least x+2 remain. Take any directed pair e→b there, then x of the remaining predecessors for a. This closes all eleven actual order-21 rows of support (1,3,32).

## Extra outward bundle at the second vertex of the long leg

Let x count inward leaves at a, z outward at b, y outward at d, and w outward at j. Set t=y+z+w, n=x+t+6, Y=max(y,z). All these bundles are positive and x≥2 in the residue. The short and long legs are 1+4 for word 1, or 2+3 for word 3.

When D≥max(2(x+t−Y)+8,n−1), put the endpoint carrying Y leaves at a maximum-outdegree vertex. Its out-neighborhood hosts the remainder by the smaller-spine theorem. There are still Y successors for the removed leaves. In the other case D≤2(x+t−Y)+7. For H the vertices of outdegree ≥t+5, degree averaging gives the integer bound

    |H|≥h = ceil((x+t+5)(2x+1)/(2x+t−2Y+3)).

If the denominator is nonpositive or the quotient exceeds the host size, that low-maximum case is impossible. In all cases each high vertex has at least t usable successors after the six spine vertices are placed.

### The crossing criterion

If maximum indegree is at most n+x−2, every vertex has outdegree at least t+5. A directed Hamilton path in the predecessor set S of a maximum-indegree a supplies the legs by cutting it into two pieces of the desired sizes. Each last vertex enters a. Otherwise choose a with |S|≥n+x−1=2x+t+5. Test

    h−3+ceil((2x+t−1)/2)>t+4.

An eligible set H′ excluding at most three vertices of H must send an edge to any preferred low start set U′⊂S∖H of size ≥2x+t. Otherwise every U′ vertex dominates H′ and internal averaging contradicts its outdegree ≤t+4.

For the 2+3 case, use any directed path on five in S∩H and cut it into the two required segments if there are enough high vertices in S. Otherwise the low set U=S∖H has size ≥2x+t+1. Use an edge from H∖{a} to U for the short leg. Delete its endpoints. Start with H excluding a and the chosen short source. From this set also exclude its induced source (a vertex with no predecessor in the set), if one exists, from possible *target* vertices. Now at most three members of H were excluded. The criterion supplies j→r with j an eligible high target and r a remaining low vertex. Choose d in the remaining high set with d→j. The long leg is d→j→r→a. All three outward bundles sit high, and after placing their t leaves a has ≥x available predecessors.

For the 1+4 case also require either 2x+t−2z≥5 or h≥n−x. The first condition gives a short source b in S of outdegree ≥z+5, because at most 2z+9 vertices have outdegree ≤z+4. The second condition gives a high b in S by intersection, since h+|S| exceeds the host size. If four high vertices remain in S after excluding b, seat the long leg there. Otherwise U=(S∖H)∖{b} has at least 2x+t+1 members. Exclude its sink, if one exists, from possible low starts. In H∖{a,b} exclude its source, if one exists, from possible high targets. The criterion gives j→r with d→j from the remaining high set and r→s in U. Thus the long path is d→j→r→s→a. Seat the short source's z leaves first, then the other outward bundles at the two high vertices. The sink a again has ≥x available predecessors after those placements.

### Split at the second long vertex

If y+w≥x+z+1, there is a simpler proof that does not need the crossing inequalities. Choose j as the maximum-outdegree vertex. The already treated endpoint-removal case allows us to assume D≤2(x+t−Y)+7. Hence j has at least 2Y+2≥2y+2 predecessors, enough to contain d and its y outward leaves by induced averaging. All those images point into j. The component on spine positions 0..3 contains x+z+4 vertices. It fits in N⁺(j) by the at-most-four-internal-vertex bound, since D≥n−1=x+t+5≥2(x+z)+6 from y+w≥x+z+1. The arc into that component from j is present. At least w successors remain, since D≥(x+z+4)+w.

## Exact order-21 join

Run `sh replay.sh` to run the width-seven verifier and pass its JSON output to `terminal.js`. The latter checks all integer lifts to 15 leaves. It confirms 89 plain rows, 11 short-source inward rows, 308 rows covered by the crossing criterion and 44 by the split criterion. All 452 distinct reversal classes left by the width-seven proof are covered. This finishes the six-vertex path-spine tranche at order 21, not all order-21 trees or the mixed-sign six-spine theorem at arbitrary orders.
