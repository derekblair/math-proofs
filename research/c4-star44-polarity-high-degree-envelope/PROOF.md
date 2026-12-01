# Parity and structure of degree-preserving deletions from an odd-order polarity graph

Let q be an odd prime power, P the classical projective plane PG(2,q), and B the symmetric point-versus-polar adjacency including loops at the absolute points. The associated simple graph ER_q has degree q at an absolute point and q+1 elsewhere. If a proper nonempty deletion S leaves minimum degree at least q, then |S| is odd. There is a constructive characterization of the irregular cases, and a complete geometric characterization for q prime.

## Exact closure and matrix argument

For a point x write its polar x^⊥ and let A denote the absolute points. In odd characteristic the absolute points are a nonsingular conic; their tangent at a is a^⊥. In particular different absolute points are not orthogonal. A nonabsolute point lies on either two tangents (external) or none (internal). These facts also follow directly: its perpendicular space is a nondegenerate binary quadratic space, so has zero or two isotropic projective points. For absolute a, its polar has radical a and only one isotropic projective point. The polar of x contains the absolute points whose tangents contain x by symmetry.

A deletion is admissible exactly when (i) all absolute neighbors of a deleted point are also deleted; (ii) for every distinct pair x,y in S, the unique point x^⊥∩y^⊥ lies in S. Indeed a retained absolute point has simple degree q and can lose no distinct neighbor. A retained nonabsolute point has simple degree q+1 and can lose at most one neighbor. The intersection of two polars is a single point, and for a point outside S both incidence edges are simple, since that point is not either of the deleted pair. These two conditions are therefore necessary and sufficient.

Write M=B[S], and d_i for its row sums (loops counted once). Unique common incidence neighbors imply
`M² = J + diag(d_i - 1)`, where J is the all-ones matrix. Entrywise commutation of M with its square gives
`(d_i-d_j)(1-M_ij)=0`. Thus different row degrees imply adjacency. If all degrees equal d, taking row sums gives |S|=d²−d+1, always odd.

The size-two case can be ruled out geometrically without a choice of coordinates: the intersection of the two polars must be one of the two points, say a. Then a is absolute and x is a nonabsolute point on the tangent a^⊥; its nondegenerate polar contains a and one distinct further absolute point, which must also be deleted. This contradicts size two.

Otherwise an irregular S has at least four points (three also follows directly from the displayed row-sum identities or the following degree-class argument). A row-degree class of two or more points must contain all but at most one point: two outside it would be two common neighbors. If all classes have size one, all pairs are adjacent; for size at least four any pair then already has two common neighbors. For size three all pairs adjacent force all three loops absent since a loop creates a second common neighbor, contradicting distinct degrees. Therefore there is a class containing all but one, and the remaining point u is adjacent to the entire set T=S−{u}.

If u is absolute, T lies on the tangent u^⊥ and is nonabsolute. Each point x∈T has another absolute neighbor besides u; it is outside u^⊥ and therefore outside S, violating closure (i). Thus u is nonabsolute. For every x∈T, the common neighbor of x and u must lie in T, so each x has exactly one incidence neighbor in T. These neighbors form a symmetric permutation: fixed points are exactly the absolute points on u^⊥ contained in T, while all other vertices lie in two-cycles of the perpendicular involution within the nondegenerate binary space u^⊥. Condition (i) at u forces all its absolute neighbors into T, hence zero or two fixed points. This proves the parity claim. Moreover, each x in a two-cycle must be internal: any absolute neighbor of x would need to be in S, could not be u, and would have its own loop in T rather than being paired to x.

Conversely, take any nonabsolute u, put all its absolute neighbors into T, and include any union of two-cycles of the perpendicular involution on u^⊥ whose two ends are internal. Then S={u}∪T satisfies (i) and (ii): an absolute point in T has no other absolute neighbor, an internal point has none, each x in T has its partner (or itself) as the common incidence neighbor with u, and any two distinct points of T share u. This gives all irregular admissible sets and may also give regular admissible triples. Sets of size one are exactly single absolute or single internal points.

## The remaining regular sets and the prime-order consequence

If M is regular of degree d≥3, the sections x^⊥∩S for x∈S are |S| distinct lines each with d points. By polarity closure the line through any two points of S is among these sections, and any two of these lines have their unique ambient intersection in S. Thus they constitute a projective subplane of order d−1. For completeness there is a quadrangle: choose three noncollinear points, then the three sides have 3d−3 distinct points and `d²−d+1−(3d−3)=(d−2)^2>0` remain. Conversely an ambient subplane closed under the chosen polarity satisfies (ii), and is admissible precisely if it satisfies (i). A regular three-point set either has zero loops and is a triangle of three internal vertices, or has two loops and is the external center with both its absolute neighbors. This follows by listing the possible symmetric row-two matrices on three vertices; the triangle can only consist of internal points by (i), as it has no absolute point to include. Such a triangle is already covered by the perpendicular-pair construction with any of its points as u.

Over a prime field no proper subplane of positive projective order at least two can occur here. Projectively normalize a quadrangle in the subplane to the affine origin, the two axis directions at infinity, and (1,1). Join/meet closure gives (1,0),(0,1), the horizontal y=1 and the diagonal direction at infinity from the origin to (1,1). Starting at (j,0), join to that direction at infinity and meet y=1 to give (j+1,1); vertically project to give (j+1,0). The same by interchanging axes generates their full point sets over the prime field. Vertical and horizontal joins generate every affine point; joining each affine direction to the origin then generates the entire infinity line. Therefore in prime order the singleton and nonabsolute-center constructions are the complete list of nonempty proper admissible deletions.

## Reproducible check and catalogue scope

Run `python3 verify.py`. This enumerates the least closures under (i)/(ii) obtained by successively adjoining points, not arbitrary C4-free graphs. This generates all proper admissible sets: a closed target can be built by adding its points one at a time, because closure of every intermediate seed stays inside the target. Every resulting set is checked against the literal simple minimum-degree condition. For small sizes an independent literal subset pass agrees. For q=7 the exact histogram (including empty deletion) is `{0:1,1:29,3:42,5:21}`, so in particular no 6-deletion preserves minimum degree seven.

For [Erdős #552(i) on Left to Solve](https://lefttosolve.com/p/Erdos552.erdos_552.parts.i), write f(k)=R(C4,K_{1,k}). Boza's [2026 v2 table](https://arxiv.org/html/2409.12770v2) lists f(44)∈{51,52}. To prove f(44)=52, one must construct a C4-free graph on 51 vertices with minimum degree at least 7. This result rules out the induced-deletion route from ER_7, which would require deleting exactly six vertices; it does not rule out graph surgery or unrelated constructions and does not resolve f(44). For adjacent k=42, an [already published independent verification](https://hexagonmath.org/pdf/2611.00091v2) reports the 49-vertex min-degree-seven nonexistence, and hence exact f(42)=49; that prior result is not re-claimed. The standard use of polarity graphs for this Ramsey family is in [Zhang–Chen–Cheng (2017)](https://www.sciencedirect.com/science/article/pii/S0012365X1630406X). The exact deletion characterization here is not claimed to be a literature-first theorem; it is neither a Lean formalization nor a global catalogue solution.

## A separate general-host restriction for the order-51 target

Suppose G is any C4-free graph on 51 vertices with minimum degree
at least 7, not necessarily from a polarity graph. For any vertex v
the length-two paths starting at v and not immediately returning
have distinct endpoints, so Σ_{w∈N(v)}(d(w)−1)≤50. This proves
Δ≤8. Write H={v:d(v)=8}, L={v:d(v)=7}, h=|H|, ℓ=|L|,
and a_v=|N(v)∩H|. The handshake lemma gives h odd; in particular
h≥1. Let D be the simple graph on the same vertices with an edge
exactly when the pair has **zero common neighbors** in G. It is
not the ordinary graph complement. The local path count above gives
d_D(v)=8−a_v when v∈L and 2−a_v when v∈H, so in the latter
case a_v≤2. Summing d_D gives 408−14h≥0, hence h≤29 and ℓ>0.

Use A for the adjacency matrix in this paragraph only. Entrywise
A²=J+diag(d−1)−D gives the commutator identity
`(AD−DA)_{ij}=(d(i)−d(j))(1−A_ij)`.
Summing over i∈H and j∈L gives hℓ−e(H,L) on the right. A middle
vertex v in the left sum contributes
a_v |N_D(v)∩L|−(d(v)−a_v)|N_D(v)∩H|
= a_v d_D(v)−d(v)|N_D(v)∩H|.
Now e(H,L)=Σ_{v∈L}a_v; consequently

    hℓ = Σ_{v∈L} a_v(9−a_v) + Σ_{v∈H} a_v(2−a_v)
         − Σ_v d(v)|N_D(v)∩H|.

The last sum is exactly
`7 Σ_{v∈H}(2−a_v) + 2|E(D[H])|`: by symmetry every D-incidence
at an H vertex contributes seven, and each ordered H-to-H
D-incidence contributes one more. Thus the useful exact identity is

    (20−h)ℓ = Σ_{v∈L}(20−a_v(9−a_v))
              + Σ_{v∈H}(7−a_v)(2−a_v) + 2|E(D[H])|.

All terms on the right are nonnegative integers. Hence h≤20
and, by parity, h≤19. In the highest possible h=19 profile the
entire sum is 32. A high vertex with one high neighbor spends six
units, and one with none spends fourteen. Consequently at most five
high vertices can have fewer than two high neighbors, with the
displayed identity giving the finer simultaneous budget. This is
only a necessary restriction; no general host nonexistence or
existence is claimed.

The same commutator algebra is valid for any C4-free graph with
two consecutive degree classes. The separate exact control
`host-control.py` checks both the entries and the summed identity
on actual small graphs with both classes, including order-7 polarity
graphs on more than 51 vertices and edge deletions.

### The exact h=19 residual

For a low vertex x, summing the commutator over the high argument
gives the pointwise identity

    h−a_x = Σ_{y∈N_D(x)} a_y − Σ_{y∈N_G(x)} |N_D(y)∩H|.

At h=19 this rules out a_x=7 (one D-neighbor of a at most 7)
and then a_x=6 (two D-neighbors of a at most 6). Let x_i count
low vertices of type a=i and r_i count high ones. The number
of high–low edges is 114+r_1+2r_0. Substitute this into the
deficit 32, using 20−a(9−a)=(8−2a)+(a−3)(a−4), to get

    2x_5+2x_2+6x_1+12x_0+4r_1+10r_0+2|E(D[H])|=4.

Then r_0=x_1=x_0=0 and r_1≤1; r_1 is even by the high-induced
handshake lemma, so all high vertices have a=2. In particular
D isolates every high vertex. A low a=5 would require three
D-neighbors with a sum 14, hence at least two other a=5
vertices; but x_5≤2. This leaves exactly x_2=2, x_3=10,
x_4=20. Each type-4 D-neighborhood has types 3,4,4,4.
Each type-3 D-neighborhood has one more type-4 than type-2
neighbor. Counting the 20 type-4 to type-3 incidences therefore
gives exactly ten type-2 to type-3 incidences. The type-2 pair
must be adjacent in D (their total D degrees are 12 and there
are no type-2 to type-4 edges), with five type-3 neighbors each.

Partition the adjacency of G into blocks C,B,E on H×H, H×L,
L×L, so C is the adjacency of disjoint cycles and B is the
cross-incidence matrix. Write D_L for D on L. The matrix identities
above give

    C²+BBᵀ=7I+J,       CB+BE=J,       B(D_L+I)=J.

Thus the six low neighbors of every high vertex are an efficient
dominating set in D_L: their closed D-neighborhoods partition all
32 lows. Summing their sizes 9−a gives Σa=22. Their low types
are one type-2 plus five type-4, or two type-3 plus four type-4.
Exactly four high rows realize the first case (the two type-2
columns' four incidences are disjoint) and the other fifteen
realize the second. Distinct high code sets intersect in at most
one low vertex; when their highs share a high neighbor they are
disjoint by C4-freeness.

Since C has spectral norm at most two, BBᵀ=7I+J−C² is positive
definite. Row differences of B give an 18-dimensional subspace
of the −1 eigenspace of D_L; in particular rank(D_L+I)≤14.
Moreover for a high eigenvector x of C orthogonal to the all-ones
vector, with eigenvalue theta, the high–low vectors [x,0]
and [0,Bᵀx] span an invariant subspace of A with columns
(theta,1) and (7−theta²,−theta) in that basis. Its characteristic
polynomial is z²−7. An orthogonal eigenbasis of the 18-dimensional
high subspace gives independent two-dimensional spaces (Bᵀ is
injective), so both ±sqrt(7) must be adjacency eigenvalues of
multiplicity at least 18. These are necessary conditions only;
no infeasibility is asserted.
