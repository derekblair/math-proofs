# Forced external lines and the ten-clique completion threshold

Let a Kirkman triple system of order 27 have its thirteen base classes labelled by the points of PG(2,3). Assume it has one orthogonal resolution on each of the thirteen labelled lines and that all these resolutions are pairwise compatible, in [Tomar, Definition 3.3](https://hexagonmath.org/pdf/2611.00389v1) (p. 5). The 117 auxiliary classes are split into 13 shores of size nine. Let B be the graph whose edges join classes on different shores that share no triple.

1. B is automatically strongly regular with parameters (117,36,15,9), before any external lines are specified.
2. Every B-edge belongs to at most one 13-clique. Completion exists exactly when every edge belongs to one, and is unique then.
3. In any strongly regular graph with these parameters, **ten pairwise intersecting 13-cliques already force an edge partition into 27 such cliques**. The converse is immediate. This threshold does not require any shore partition. A disjoint pair of existing 13-cliques instead certifies that completion is impossible.
4. The completed graph is the block-intersection graph of an STS(27). Any partition of its vertices into independent shores of size nine is a resolution of that STS. With the original auxiliary data, the edge partition reconstructs the external lines and hence the required plane.

These are implications only. They neither assert that the full compatible input exists nor resolve existence of a projective plane of order 12. The formalized consequences and exact replay scope are below.

## Gram proof (no spectral algebra)

Let X have rows the auxiliary classes and columns the 117 original triples, with 0/1 membership entries; every row and column sum is nine. Let K be the free-point/triple incidence, C the same-base-class indicator matrix on the triple columns, S the same-shore indicator on the auxiliary rows, and J the all-ones matrix of the appropriate shape.

Two disjoint triples of distinct roles occur together at most once by compatibility and the disjointness inside each resolution. Every triple has 72 such partners (six in each of the twelve other roles). The 117 classes each supply 36 pair slots, exactly matching all 4,212 eligible pairs, so every eligible pair occurs. This gives XᵀX=12I+J−C−KᵀK, with diagonals checked as 12+1−1−3=9. Also XKᵀ is all ones, since each auxiliary class partitions the free points. Multiplying by X and Xᵀ gives Y²=12Y+48J−3S for Y=XXᵀ:
* XJXᵀ=81J by row sums;
* XCXᵀ=6J+3S, counting common allowed labels on two shores (nine on the same shore and six otherwise);
* XKᵀKXᵀ=27J.

The same role-incidence condition gives SX=XC (check the entry (u,t): it counts whether t's role is allowed on u's shore), hence YS=SY=6J+3S. Also YJ=JY=81J, S²=9S, J²=117J, JS=SJ=9J. On different shores, Y's entries are 0 or 1 by compatibility. On the same shore, off-diagonal entries are zero and diagonal entries nine. Thus B=9I+J−S−Y. The indicated products expand to B²=6B+27I+9J, which gives degrees and common-neighbor counts by reading individual entries.

For an auxiliary check in the reverse direction, a size-nine coclique D in the same parameter graph has exactly three neighbors from every outside vertex into D. For outside degrees r, direct counts give sum r=9·36=324 and sum r²=324+9·8·9=972 on 108 vertices. Consequently sum (r−3)²=0. If columns of a proposed incidence X are such cocliques, BX=3(J−X), and the reverse matrix identity for Z=XᵀX follows from XᵀYX: Z²=12Z+48J−3C, assuming the analogous row/column group identities. This gives a symmetric residual-graph test even before a free-point incidence K has been supplied.

## Uniqueness and reconstruction

For any 13-clique D, an inside vertex has 24 neighbors outside, and an inside pair has exactly four common neighbors outside. Therefore on the 104 outside vertices the analogous first and squared moments are 312 and 936. Vanishing variance shows exactly three neighbors in D for every outside vertex. Distinct large cliques now intersect in at most three vertices, since a vertex of one outside the other sees their full intersection. If they share an edge, then for intersection size a its endpoints have at least 24−a common neighbors in their union. The upper bound 15 requires a≥9, impossible. So distinct 13-cliques meet in at most one vertex.

If the 13-cliques cover all edges, their number is (117·36/2)/78=27. Each graph vertex lies in exactly three cliques (36/12=3). Make those cliques the points of a dual design and each graph vertex their incident triple. Every two cliques intersect in at most one graph vertex, and 117·3=351=C(27,2) incidences count all clique pairs exactly once. This is an STS(27) with the claimed block graph. An independent set of nine blocks covers all 27 points, so the shores resolve it. Conversely a block-intersection graph of any STS(27) has one edge-covering 13-clique at each point.

With the original compatible data put a line on each 13-clique consisting of its auxiliary classes. Each clique meets each shore once, and meets each tangent once: its thirteen disjoint lists of nine tangents cover all 117. Two such new lines meet once by the dual argument. A tangent consists of its original point, three free points, and nine auxiliary vertices; distinct tangents already meet once by the Gram pair-saturation argument. The old subplane lines are extended by their nine auxiliary classes, so old base line/tangent and base line/base line intersections remain unique by construction. There are now 157 points and 157 lines of size 13; any two lines meet once, and the count of all point pairs on the lines is C(157,2), so any two points lie on exactly one line.

## Why ten pairwise intersecting large cliques suffice

Let F be a known pairwise-intersecting family of m distinct 13-cliques. Every intersection has size one, and each vertex belongs to at most three cliques (the cliques through it use disjoint batches of twelve neighbors). Let d(v)=3−#known cliques through v and k=27−m. Then

    sum d = 13k,       sum binom(d,2) = binom(k,2).

The second identity follows by counting intersections of known clique pairs: sum binom(3−d,2)=binom(m,2), then use binom(3−d,2)=3−2d+binom(d,2). Unresolved edges are precisely ones not yet covered by F, of degree 12d at a vertex.

**Forced star.** Suppose d(u)=1. Let uv be an unresolved edge and let v belong to b known cliques. No known clique contains both u and v. Each of the two cliques through u contributes two common neighbors of u,v whose u-edge is already covered: v has three neighbors in that clique counting u. Similarly there are 2b common neighbors with v-edge covered. These sets intersect in exactly 2b distinct points, the pairwise intersections of the two u-cliques and the b v-cliques. The intersections cannot equal u or v (uv is unresolved), and any duplicate would make two u-cliques or two v-cliques share an edge. The union of covered common neighbors therefore has size four. The other 11 of the 15 common neighbors are unresolved from both sides. Since u has just 12 unresolved neighbors, each of its unresolved neighbors meets every other one. The unresolved star together with u is a new 13-clique. It meets every known clique E: if u is not in E, u has exactly three neighbors in E, and exactly two covered ones from its two known cliques through u. The third is unresolved.

**Reduction to the critical case.** If 14≤m<27 then k≤13. Unless some d=1, we have d≤2·binom(d,2) pointwise, contradicting 13k>k(k−1). Thus the forced star iterates. If 10≤m≤12 and no d=1, every pair of known cliques meets at a vertex on exactly three known cliques. These incidence triples on the m cliques are an STS(m). Impossible: each point would have (m−1)/2 blocks, ruling out 10 and 12, and 55 pairs for m=11 are not divisible by three. A forced star therefore brings us to m=13.

**Critical case m=13.** If d=1 somewhere, force a clique and reduce to m≥14. Otherwise equality 13k=k(k−1) for k=14 forces every d∈{0,2}: d=3 would make the pointwise inequality strict. There are 91 vertices of deficiency two, each in one known owner clique. The residual graph on them is 24-regular. For unresolved uv, the covered common-neighbor count is 2+2−1=3, since their two owners meet once; thus λ'=12. For vertices in the same owner, they originally have 15 common neighbors, eleven inside the owner already covered, giving residual μ'=4. For vertices in different owners originally nonadjacent, they originally have nine common neighbors, three from each other's owners with overlap one, also giving four residual. So the residual graph is srg(91,24,12,4).

Here is an elementary reconstruction in this parameter graph (no reliance on the triangular-graph recognition theorem). The local graph on 24 neighbors of a vertex is 12-regular. Three independent local vertices would have 12 local neighbors each, with at most three in any pairwise intersection (the center is already one common neighbor), so their union would have at least 27 vertices among the 24: impossible. The local complement is therefore triangle-free and 11-regular. If it were nonbipartite, a shortest odd cycle would be chordless of odd length ℓ≥5. Any vertex has at most two neighbors on this cycle: for an outside vertex with three, their successive cyclic gaps are each ≥2, and some odd gap is at most ℓ−4, yielding a shorter odd cycle through that vertex. The sum of degrees of cycle vertices would then be at most 2·24=48, contradicting ℓ·11≥55. Thus the local complement is bipartite, with equal sides of size twelve by regularity. It is K12,12 minus a perfect matching, so the original local graph is two K12s joined by a matching. Each edge of the residual graph belongs to exactly one 13-clique, the endpoint plus the appropriate K12 neighborhood side. These are the remaining fourteen cliques, completing the graph.

No sharpness claim at nine cliques is made.

## Lean replay and exact scope

The source was checked with Lean 4.27.0 and Mathlib commit a3a10db0e9d66acbebf76c5e6a135066525ac900. Run bash replay.sh from the extracted package. Provide MATHLIB_ROOT (an already built checkout of Mathlib) and optionally LEAN when using a different environment. The optional source overlay builds just the missing Mathlib modules locally and never changes the Mathlib checkout.

* Gram.lean kernel-checks the rectangular tangent and reverse Gram squaring, and the abstract noncommutative expansion for B.
* Cliques.lean kernel-checks the exterior degree-three moment arguments (clique and coclique), uniqueness through an edge, and the arithmetic of the one-missing-line case.
* Bridge.lean kernel-checks the graph/matrix bridge, the strongly regular parameters, and clique uniqueness from the polynomial. It also composes the tangent-Gram calculation and the strongly-regular conclusion from the listed entry-count identities.
* Defects.lean kernel-checks the deficient-count threshold, the k=14 equality case, and exclusion of STS sizes 10–12.

The combinatorial interpretation of the input geometry, dual reconstruction, forced-star extension, and local reconstruction at m=13 are the written proofs above; the entire ten-clique theorem is not formalized as a Lean theorem. No native proof or unchecked placeholder is used in the Lean files. No actual 117-vertex positive compatibility instance is asserted.
