# Three 25-host structural certificates from the low-degree residual atlas

All assertions are for oriented trees as subgraphs, not induced subgraphs, of tournaments. Reversing all tree arcs preserves unavoidability.

## Arbitrary no-tail sink windmill

There are r>=2 source centers c_i→p, and center c_i has s_i additional private out-leaves, where s_i>=0, S=sum s_i>=1, n=S+r+1. Every tournament on N=2n−3=2D0+1, D0=S+r−1, contains the tree. Let k be the number of positive demands.

For k>=2 set a=floor((k−2)/2), D=D0−a, H={v:d+(v)>=D}, X=V\H. Put h=|H|, m=|X|. If X is nonempty, the total X→H arcs are at most m(D−1)−m(m−1)/2, by subtracting the exact internal arc count. Thus H→X >= m(h+2a+2)/2. Also all |X|d+(v) bounds must at least accommodate the internal edges, so h>=2a+2. Hence a low vertex p has at least k high predecessors, except possibly when k is odd and h=k−1. In that exception h=2a+2, so the displayed bound forces every H→X edge; then m=2D−1 and the maximum of the low induced outdegrees is D−1=(m−1)/2. Equality of their average forces the low subtournament to be regular and D−1>=1. Take one low predecessor and k−1 high predecessors for the positive centers. Every low p has indegree >=2D0−D+1>=r, so the remaining zero-demand centers can be filled from its predecessors. If X is empty, use any p with indegree>=D0 (average), and all centers are high.

The leaf matching pools exclude p and all r centers. For a subset J of j positive centers, total demand b<=S−(k−j). An insufficient union would imply degree sum on J at most
    j(b−1) + binom(j,2) + j(r−j) + j
    = j(b+r−(j+1)/2)
    <= j(S+r−k+(j−1)/2).
These terms charge the at most b−1 usable vertices per center, all edges internal to J, edges to other centers, and edges to p. The gap from jD is at least j((k−1)/2−a)>0. In the odd exception that gap is at least j and at j=1 it is at least 2, so still strictly positive after subtracting the one low center's deficit of 1. Hall on clone parent supports gives all leaves.

If k=1 and the host is not regular, the nonempty set K={d+>=D0+1} has an arc leaving it, else its induced average outdegree is at most D0. Let this arc be c→p. Since p is outside K its indegree is at least D0>=r. The outdegree of c still gives S leaves even after removing p and r−1 other predecessors. In a regular host, choose arbitrary c. There must be an arc z→p from N−(c) to N+(c). If not, any tail of an internal edge of N+(c) would already have D0 outgoing arcs to N−(c) and another internal outgoing arc, impossible; |N+(c)|=D0>=2. Use z as a zero-demand center. Then removing p and the other centers loses at most r−1 outgoing neighbors of c, leaving S. This includes all cases, excluding only the S=0 pure directed star.

## Opposed broom joined by a short directed spine

There is a directed path x→...→y with t internal vertices, a>=1 private out-leaves at x and b>=1 private in-leaves at y, n=a+b+t+2. Assume 3t<=n. In a regular tournament on N=2n−3 vertices (out-/indegree n−2), choose any x and a directed path of t+2 vertices within N+(x), possible since |N+(x)|=a+b+t>=t+2. Use the first t+1 vertices as the internal path and y, leaving the last z outside the core. The two compatible leaf sets after excluding the core each have size at least a+b−1; z belongs to the x-pool and not to the y-pool since y→z. Thus their union has size at least a+b and two-set Hall applies. This regular-host assertion does not need 3t<=n.

For a nonregular host let K={outdegree>=n−1}, G=V\K. Both are nonempty, and G has indegree>=n−2. If |K|<=n−t−1, any x in K has at least n−|K|>=t+1 outgoing neighbors in G; take a directed path there and prepend x. If |K|>=2t, K→G contains at least |K|(|G|+2)/2>t|G| arcs (also when t=0 because K is nonempty), so some y in G has t+1 predecessors in K. Take a directed path on them and append y. The two numerical cases cover all |K| by 3t<=n. Rédei's directed Hamiltonian path property used here has an elementary insertion proof: insert the next vertex before the first path vertex it dominates, and append it if there is none. The other core vertices occupy at most t+1 out-neighbors of x and at most t+1 in-neighbors of y. Thus at least a+b outgoing leaves can be placed at x and at least a+b−1>=b incoming leaves at y. Use y's pool first.

## One modified three-seat branch

Four sources point to p. Three require exactly two private out-leaves; the special fourth has a private forest of three vertices with prescribed attachment roots pointing away from the special center. Any orientation of a forest of three vertices with those designated roots embeds entirely within any tournament of four vertices. If connected, the forest is a directed 2-edge path or a pure 2-leaf star, both found in every 4-tournament (some outdegree and some indegree are at least2, and directed Hamiltonian paths exist). If disconnected, use any edge with endpoints in the right order, or any three vertices for the edgeless forest. Each resulting attachment root is a suitable out-neighbor. By the same threshold calculation as the windmill (D0=12, D=11, r=4), a 25-tournament has some p with four eligible predecessors of outdegree>=11. Label as special one which beats another of the chosen four. Its eligible pool, excluding the other centers and p, has at least 7 vertices; embed the three private vertices there. Each ordinary center now has at least 4 suitable unused vertices, so Hall for one or two centers holds. If the union for the three ordinary centers has size at most5, their total original outdegree is at most
    3*5 mutable unused neighbor count + 3*3 already used branch seats
     + 3 internal arcs among the ordinary centers + 3 arcs to p + 2 arcs to special =32.
This contradicts total degree at least33. All three modifications therefore embed universally.

Exact helper `structure-check.js` decodes all supplied canonical keys and detects the first two families, recording their actual demand vectors or path lengths. Its bounded integer controls are independent of the median atlas and do not replace the written inequalities. The three modified-spoke keys are 1736719615776, 1745309550368, and 1805439092512. Key 1904485524608 is not covered by these three structural arguments.

## Opposed brooms with general oriented spine

Let n=h+a+b, a,b>=1, and n>=2h−2 with h>=8. The spine is any oriented h-vertex path whose first arc leaves endpoint x and whose last arc enters endpoint y. At x attach a private out-leaves and at y attach b private in-leaves. Every tournament on N=2n−3 contains this tree. The Hamiltonian path theorem of Frédéric Havet and Stéphan Thomassé, [JCTB 78 (2000), 243–273](https://doi.org/10.1006/jctb.1999.1945), gives any orientation of an h-vertex path in any tournament of order h≥8; its only exceptions have orders 3, 5 or 7.

In a regular host pick any x and h distinct outgoing neighbors (n−2≥h). Inside those h places, find the orientation of the remaining h−1 spine vertices extended by the final arc y→z. Attach x to its first vertex and reserve z outside the actual spine. The x-outleaf and y-inleaf pools outside the spine each have size at least n−2−(h−1)=a+b−1. The pool of x contains z and the pool of y does not, so their union contains at least a+b vertices. Hall on the two supports yields the leaves.

In a nonregular host let K={outdegree>=n−1}, G its complement, so both nonempty and each vertex of G has indegree>=n−2. The exact internal edge count gives E(K,G)>=|K|(|G|+2)/2. If |K|<=n−2 then |G|>=n−1 and there is some x in K with at least ceil((n+1)/2)>=h successors in G. Embed the h−1 remaining spine vertices there, using any one-vertex extension to a full oriented h-path. Otherwise |K|>=n−1 and |G|<=n−2, so there is some y in G with at least ceil((n−1)/2+(n−1)/(n−2))>=h predecessors in K. Embed the first h−1 spine vertices there and append y. The x-pool size is then at least a+b, the y-pool size is at least a+b−1>=b, so fill y first then x. The endpoint directions justify attaching the omitted boundary endpoint in both cases.

The literal key 1904485524608 has spine 3→2←1→0←7→8←9→10, out-leaves 4,5,6 at 3, and in-leaves 11,12,13 at 10. Here h=8, a=b=3, n=14=2h−2. This is the last nonstar low-sector key after the other certificates. The regular 25-tournament witness against any pure directed star does not affect this theorem.
