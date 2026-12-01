# The two high-inward rows at deficit sixteen and tree order 28

Work in a 53-vertex tournament with a leaf parent p having twelve incoming branches and at least one outgoing leaf. The strict excess is fourteen. The two possible lone large inward cases are an order-15 branch B with one outgoing leaf at p and an order-14 branch B with two outgoing leaves at p. In both cases p has eleven ordinary incoming leaves. A rootless branch witness inside the incoming set of p supplies the desired attachment for any distinguished root. The available certified universal capacities are 22 at tree order 12, 24 at 13, 26 at 14, and 28 at 15. [Pinned smaller atlases](https://github.com/derekblair/math-proofs/blob/6c29056bc65cbfdc880f53675dc106405ba34406/research/sumner-deficit15-order26-bridge/PROOF.md), [verified host-28 case](https://github.com/derekblair/math-proofs/blob/64fb09218ee28fe9c916328944b0af4567f8df94/research/sumner-b15-host28-high-inward/high-inward/PROOF.md)

## Inward branch of order 15

If some p has at least 28 in-neighbors and an out-neighbor, put B wholly in its incoming set and place the additional leaves. Otherwise a vertex of indegree at least 28 must be a global sink. Remove it if present and denote the resulting tournament by H, of size 53 or 52, with all indegrees at most 27. Let p attain the maximum m, which is either 26 or 27 by degree averaging. Let S=N⁻_H(p). If the underlying B has at most three leaves, the path or three-leaf theorem embeds all of it in S; the extra p-leaves fit.

Otherwise choose k distinct nonroot leaves of B, where k=3 only when |H|=52 and m=27, and k=2 in all other cases. This is possible because B has at least four leaves. Call a vertex of H low if its indegree is at most 13. The number of low vertices is bounded by total deficit from m divided by m−13. The four cases are:
```
|H|   m   total deficit   upper low count   |S| minus low count
 53  26         0                 0                  26
 53  27        53                 3                  24
 52  26        26                 2                  24
 52  27        78                 5                  22
```
Thus the non-low subset of S is large enough for B with the k chosen leaves deleted. For k=2 the reduced tree has order 13 and needs at most 24 seats. For k=3 it has order 12 and needs at most 22.

Extend each removed leaf against its parent image in that copy. Every such image has at least 14 incoming neighbors, and at least |H|−1−m≥24 outgoing neighbors. In the needed direction, a source leaf has at most 14−k already occupied neighbors in the reduced tree and p cannot be an incoming neighbor of a vertex in S. A sink leaf has at most 14−k occupied neighbors in the reduced tree plus p. In either case there are at least k unused suitable vertices in H other than p before reinsertion, and all k leaves can be placed greedily in different seats. The parents of the removed leaves are still present, since distinct leaves cannot be adjacent in this tree. The specified root was preserved in S. At most fifteen members of S were used, leaving at least eleven for p's ordinary in-leaves. If the original sink exists use it for p's out-leaf. Otherwise at least 25 vertices point out from p and at most k of them were used, so its out-leaf fits.

## Inward branch of order 14

If some p has at least 26 incoming and two outgoing neighbors, place B directly. Otherwise every vertex in the high set H of indegree at least 26 has outdegree at most one. Its size is at most three by internal degree averaging. The remaining vertices have total and internal indegree at most 25, so there can be at most 51 of them and |H|≥2. If |H|=2, the complementary 51-vertex tournament is regular, and every edge between it and H must point toward H since the complement already has internal indegree 25 at each vertex. If |H|=3, all H vertices exhaust their single outgoing arc within H by internal degree sum, so again the complement dominates H. The complement has size 51 or 50, maximum indegree 25 and a vertex p of indegree 25.

At most one vertex of the complement has indegree at most 12: the total deficit from 25 is either zero or 25, and each such vertex uses at least thirteen. Delete any nonroot leaf v from B and embed B−v in the incoming set of p after excluding that possible low vertex. At least 24 places remain and order 13 needs at most 24. Extend v from its parent image. For a source leaf the image has indegree at least 13 and at most twelve predecessors in the reduced copy, and p is not a predecessor. For a sink leaf the image has at least 24 outgoing neighbors in the complement and at most thirteen occupied including p. Thus an unused vertex in the needed direction is available. Its root stays in the incoming set of p, which still has at least eleven members outside the branch image, and H supplies the two out-leaves of p.

These arguments cover the exact high-inward exceptional rows at order 28 using the existing host-28 branch atlas. They do not need an order-15 host-27 atlas. Separate outward and low-excess certificates are needed for the full finite order-28 bridge.