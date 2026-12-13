# The next two polarity deletion counts: a finite-field witness at thirteen

For sufficiently large even q put M=q(q+1)²/2. At order q²+q+1−r, the maximum C4-free edge count is at most M−rq+11 for r=12 and M−rq+13 for r=13. The first bound is attained whenever an orthogonal polarity plane of order q exists; the second is attained whenever q is a power of four. For other sufficiently large powers of two, r=13 lies between M−13q+12 and M−13q+13 here. This does not settle those remaining orders or classify all equality cases.

## Complete upper-bound reduction

By [fixed-order stability](../erdos552-fixed-order-polarity-stability/PROOF.md) it suffices to bound the deletion score in orthogonal polarity graphs: deleting fewer than the claimed edge loss would put the original graph above M−rq. Use the [previous attachment partition bounds](../erdos552-exact-nine-through-eleven-deletions/PROOF.md). The variable a is the number of deleted absolute points, ν the indicator of the nucleus, b=r−a−ν the number of other deleted nonabsolutes, k the number of the latter whose unique absolute neighbors are deleted, g=(g_i) their sorted attachment fiber sizes, and m the edge count of the core on the b nonabsolutes. The score is m+k+νa−b−ν. Each fiber is independent and pairwise distance at least three inside the core, so between any two fibers the edges form a matching. The ordinary small C4 edge bounds are from [Clapham–Flockhart–Sheehan](https://doi.org/10.1002/jgt.3190130107); the new input is E(12)=21, E(13)=24.

The exact partition envelope lists just one numerical profile at each point above our desired bound. For r=12 it is ν=1,a=4,b=k=7,g=(2,2,2,1), requiring m=9. For r=13 it is ν=1,a=4,b=k=8,g=(2,2,2,2), requiring m=11. In each profile all core vertices belong to named attachment fibers; there are no extra core vertices.

For r=12, attaining nine edges saturates the pairwise matching bound. Thus the three two-vertex fibers have three perfect matchings between them, and the singleton neighbors one vertex from each. The denser part is a two-sheeted cover of a triangle, either two disjoint triangles or a six-cycle. In the first case two of the three singleton neighbors share a triangle, so have a third common neighbor. In the second, two lie in the same parity half, so have a common neighbor along the six-cycle. That pair together with the singleton and its common neighbor forms a C4 in either case.

For r=13, eleven edges means five complete pairwise matchings and a single edge between the remaining pair of fibers X,Y; call the other fibers U,V. Assign arbitrary sheet labels 0,1 inside each pair. Each perfect matching acts by an XOR bit. Along the group cycle X,U,Y,V,X the XOR sum is odd, or else the lift contains a four-cycle. But then the two three-step paths X,U,V,Y and X,V,U,Y induce different permutations from X to Y: their XOR difference is the same four-cycle parity because the two uses of the U,V matching cancel. Any edge between X and Y therefore closes one of those two three-step paths into a C4. This also rules out the saturated twelve-edge pattern, which would contain an eleven-edge subgraph of that form.

These obstructions are combinatorial and apply to non-Desarguesian orthogonal planes as well. The literal replay checks all 64 and 768 choices of signs and endpoints independently. The arithmetic envelope and local obstruction do not assume that any other profile is realizable.

## Attaining the bounds

For r=12 take the eleven-point configuration from the previous exact proof (nucleus, two triangles meeting at a nonabsolute center, and five distinct absolute neighbors), and add an unused absolute point. The new point meets the nucleus and is not adjacent to any of the already retained core vertices in the deletion set because each has its unique absolute point already included. Thus the score increases from ten to eleven. Adding a second unused absolute point gives the stated lower score twelve at r=13.

To attain thirteen at r=13, work in the standard even orthogonal polarity over GF(q), with GF(4) as a subfield. Normalize the nonabsolute projective vectors by coordinate sum one. Write them as N+v, where N=(1,1,1) is the nucleus and v belongs to the sum-zero two-dimensional space. In the basis (1,1,0),(1,0,1), the dot product of two v vectors is their binary-characteristic determinant; nonabsolute vertices N+v and N+w are adjacent precisely when det(v,w)=1. The unique absolute neighbor of N+v with v≠0 is the direction of v.

Write α²+α+1=0. Use the following eight nonzero v vectors, specified by four directions and two distinct scalar multiples on each:
```
direction  (1,0)   (0,1)   (1,1)    (1,α)
scales     1,α     1,α     1,α+1    α,α+1
```
The determinant rule gives exactly ten core edges, checked literally over GF(4) and unchanged by a field extension. Delete these eight nonabsolute vertices, the four absolute directions, and N. All eight core vertices attach once, and N attaches four times. The score is 10+8+4−9=13.

For context, in this classical geometry the specific balanced 10-edge core above cannot appear with four pairs of directions unless GF(4) is present. Among the six pairwise direction joins it has exactly four full matchings and two singles: five full matchings contain a group four-cycle; within a connected system of full matchings take the scalar ratios of each pair to be a fixed t by relabeling the two elements. A parallel full matching would require t²=1, impossible for t≠1 in characteristic two, so every full matching swaps the labels. Hence a fully matched group four-cycle would lift to a four-cycle. The four full edges therefore form a triangle with one pendant edge, say 12,13,23,14. In normalized labels the six pair determinants have d_12=d_13=d_23=d_14=h=t⁻¹, and d_24,d_34 each 1 or h². The rank-two Plücker identity gives d_24+d_34=h. Hence h²+h+1=0. This observation excludes only this balanced pattern over odd extension degrees; it does not eliminate the other possible maximizing profiles.

The finite controls are replayable with Bash and Python. The unrestricted upper bounds use the prior analytic stability theorem. No end-to-end Lean verification or Ramsey-problem resolution is asserted.
