# Arbitrary single hub of eccentricity four in diameter four

**Theorem.** Let G be a finite connected simple graph of diameter at most four, with exactly one noncubic vertex h of degree D>3. If the eccentricity of h is four, then G contains a cycle of power-of-two length. At order above 40 it necessarily contains C4 or C8. Triangles are allowed. This package does not cover a hub of eccentricity three and degree ≥6.

Assume no C4 or C8. For order at most 40 invoke Theorem 5.1(1) of *Towards a more structured search for Erdős–Gyárfás counter-examples*, https://arxiv.org/html/2609.28594v1#S5, which is not part of the replay. In the neighborhood of h the induced graph has maximum degree one: a two-edge path within the neighborhood closes a C4 through h. Each neighbor of h therefore has at least one neighbor in L2(h), and these cannot coincide for distinct neighbors of h by C4-freeness. Hence n≥1+2D. Handshaking gives n−1+D even.

For any root x in F=L4(h), all vertices in the first four rooted layers, at distances 0,...,3, are cubic. Let a_j be the number of edges inside its layer j, b_j the number of edges into that layer from layer j−1 minus its size s_j. Then
    s_(j+1)+b_(j+1)+b_j+2a_j=2s_j (j=1,2,3).
Using s_0=1,s_1=3,b_1=0 and the diameter assumption gives
    n+14a_1+6a_2+2a_3+10b_2+4b_3+b_4=46.
Thus n≤46. At n≥41 we have a_1=a_2=b_2=0. Every nonbacktracking prefix of length at most 3 from a far vertex goes strictly outward, because at distance 1 or 2 the preceding edge is the only incoming edge and no horizontal edge exists. Thus no C3 or C5 passes through a far vertex. A C6 through a far vertex forces b_3≥1; conversely a duplicated parent in layer 3 gives C6 through that root, since branching after the first edge would close C4. The count arithmetic has a kernel proof in Deficit.lean.

## Orders 46 and 45: saturation, without a search

At either n=46 or n=45 every far root has a_3=b_3=0, and b_4 is respectively zero or one. In particular no C6 meets F. Each member of F has exactly one L3(h) neighbor: two would join by a simple path of length 2,4 or 6 in a hub BFS tree, giving C4/C6/C8 through that member of F. Thus F is a 2-factor.

Pick x∈F, with far neighbors y,z in F. In x's rooted BFS tree let A,B,C be the three rim sets reached by prefixes through y,z, and its third neighbor respectively. Any rim merge is between distinct depth-three parents in the same first branch, from different sibling pairs (otherwise C8 or C4). This yields a C6 through that first-branch neighbor; since no C6 meets F, all such merges occur in C. Thus A and B have 8 vertices each; C has 8 at n=46, 7 at n=45. The hub h lies in C, since a vertex in A or B is at distance 3 rather than 4 from the relevant far neighbor.

The y-rooted ball of radius three is an exact cubic tree. Its two branches away from x consist of y's descendants in x’s chart through the eight A-rim vertices, while its branch via x consists of known vertices of x-distance at most two; these exhaust the y-radius-three tree. Thus the A-rim vertices have y-distance three, and every other x-rim vertex has y-distance four. Since a_3(y)=0, no edge joins two A-rim vertices. Their 16 rim-edge incidences reach 16 distinct vertices at n=46 and at least 15 at n=45, because b_4(y) is zero or one. In either case they hit every vertex of B∪C. At n=46 each target has exactly one A adjacency; at n=45 each has at most two. The statements with A,B exchanged also hold.

Every ordinary C vertex needs one A and one B neighbor, exhausting its at most two rim incidences. No such vertex can be joined to h inside C. At n=46, h has one parent and exactly one A and one B adjacency, so D≤3, contradiction. The finite port-saturation part of this argument has a separate kernel proof in RimSaturation.lean.

At n=45, the unique double-parent x-rim vertex must be h, since an ordinary double would have only one rim incidence. It follows also that D≤2+2+2=6. Repeat this result for every x∈F: its two geodesics to h share their first edge x–p (the last common prefix cannot be at depth 0 or 2 by C8/C4), then diverge. Hence p∈L3(h) has two distinct length-three h-rooted tree-slot paths forming a C6 wholly outside F. In particular p has at most one neighbor in F, so distinct x choose distinct p. The number of length-three nonbacktracking paths from h is at most 4D (at most D first steps, then at most two each, since the graph away from h is cubic and a simple graph has no nonbacktracking return to h by step 2). Each L3(h) vertex has at least one such path, and each chosen p has an extra one. Consequently |L3(h)|+|F|≤4D, yielding n≤1+3D+4D≤43, contradiction.

## Orders 41–44: exact rooted chart families

The following classification uses neither triangle-freeness nor a prior bound on D other than n≥1+2D and handshaking.

**If some far vertex lies on a C6**, root there. This happens only potentially for n=41 or42, because b_3≥1 consumes four units. In either order b_3=1,a_3=0; b_4 is 1 or 0 respectively. The depth-three chart is the usual full rooted cubic tree except for a single double-parent vertex D0, formed by merging two slots in different first branches (if in the same first branch, the parents share an L1 vertex and make C4). All choices of D0 are equivalent under rooted-tree permutations. D0 has just one outgoing slot, and each ordinary L3 vertex has two. For n=42 no more merger occurs, giving layers 1,3,6,11,21. For n=41 the one rim double-parent cannot have D0 as a parent, because a D0 prefix through a different first branch from the other parent's prefix would give C8. Its two parents therefore lie in the same first branch, in different sibling pairs (C8 and C4 otherwise). It can be a branch incident to D0 or the untouched third branch; these are the two types modulo the rooted-tree symmetry preserving the D0 merge. In these charts every rim location is tried for h.

**If no far vertex lies on C6**, F is again a 2-factor by the preceding argument. Pick x,y,z as above; designate first branches A,B,C. Here b_3=0, so the vertical portion through L3(x) is a full tree. An L3 horizontal inside A or B would be an edge between two points at distance exactly two from the corresponding far neighbor y or z (the chart supplies length two and their x-distances differ by two), violating its a_2=0. Thus every horizontal is between branches or lies wholly in C. Triangles are allowed in C.

For a rim merger, any pair of parents must be in the same first branch and different L2 sibling groups, to avoid C8/C4. Three parents are impossible by pigeonhole among just two sibling groups. A merge in A/B would make C6 through far y/z and is excluded, so each is in C. Two merges must share exactly one of their ordinary L3 parents: sharing both gives C4; sharing neither gives two internally disjoint length-four paths between the two L2 vertices in C and yields C8. Therefore the merges are distinct pairwise intersecting edges on the K2,2 of possible parent pairs. There can be at most two. One merge can be normalized to one chosen parent from each sibling pair in C. Two normalize to both slots of one fixed parent and one slot at each of its two opposite choices. This normalization fixes the placements of the folds first, after which all allowed placements of horizontal edges are tried. h lies in C's rim, since the chart path from y or z to any rim vertex of its own branch has length three.

Arithmetic now gives the complete list:
* n=44: (a_3,b_4)=(1,0) or (0,2). A single horizontal has four orbits: between A and B, between A and C, inside C between siblings, inside C between nonsiblings. Add one two-fold chart.
* n=42 no-far-C6: (2,0) or (1,2). Two horizontals are tried modulo the 1024 rooted-tree permutations preserving C (eight symmetries within each binary first branch, and optional swap of A/B). With two fixed folds and one horizontal, every eligible labelled edge is tried.
* n=43: only (1,1). n=41 no-far-C6: only (2,1). After fixing the single-fold parent pair in C, horizontal placements are reduced by the same 1024 permutations restricted to those preserving that unordered parent pair. All remaining horizontal sets are tried.

Any partial construction violating its prescribed degree, C4/C8, or a forbidden local C3/C5/C6 through the selected far roots can be safely discarded. None of these tests excludes triangles globally. Once the vertical and horizontal chart components are filled through L3(x), all unspecified edges join x-rim vertices, with target degree there 3+(D−3)[v=h] minus their assigned incidences. For each chart the code exhausts D in the parity fixed by handshaking, from 4 or 5 to ⌊(n−1)/2⌋.

## Exact rim completion

For each chart and fixed (h,D), branch on rim-edge subsets of the prescribed degrees. Reject any edge forming a new simple C4/C8 using exact simple path search. For pairs x,y whose chart distance exceeds four and whose minimum distances to the rim in the chart sum to at least three, any path of length at most four needs exactly one rim edge. The fixed prefix and suffix already require at least three edges, and a path using no rim edge is too long. Thus a necessary positive clause includes all candidate edges ij for which d_base(x,i)+d_base(y,j)≤3 or with i,j exchanged. For other vertex pairs no restrictive short-clause assumption is made.

The code branches by taking any unsatisfied clause or unfilled vertex and selecting the first edge used from the corresponding ordered nonempty set of candidates, excluding earlier edges within the branch. It rejects infeasible degree counts and empty unsatisfied clauses, and forces a singleton clause or a vertex whose remaining degree equals its candidate count. Saturated vertices lose all remaining candidates. Every complete degree assignment would receive the exact all-pairs BFS diameter test, though none survives even to that step in any of 4904 cases. The logs from this source-only replay account for every case:
    n41 with far C6      360
    n41 without far C6  1152
    n42                2744
    n43                 351
    n44                 297
The written reconstruction and C++ enumerations are not end-to-end Lean. There is no claim about general Erdős–Gyárfás or historical priority.
