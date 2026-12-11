# Fair Hamiltonian cycles with arbitrary regular fibers

For the sharper minimum-size case of odd-degree bases, see [ODD-MINIMUM.md](ODD-MINIMUM.md).

## Theorem

Let G be a finite connected d-regular graph, d≥1. Suppose at some positive integer q there is a rational distribution over connected spanning Eulerian multigraphs supported on G, of degree 2q and with equal expected edge multiplicities. Let H be any simple δ-regular graph on m vertices. If the product has at least three vertices and
~~~
m²d ≥ q(md+δ),
~~~
then G[H] has a finite fair Hamiltonian-cycle multiset, and hence Fair Traversal. No Hamiltonian-path, connectedness, or transitivity assumption is required on H.

The schedules in [PROOF.md](PROOF.md) give q=ceil(d/2) for a connected vertex-transitive base, for an even-degree connected regular base, or for an odd-degree regular base whose odd cuts have size at least d. For **every** connected regular G one can instead take q=d by doubling each original edge. In particular m≥q+1 suffices. For any base containing a bridge the bound m²≥md+δ is also **necessary**, so it characterizes fair cycles over those bases. It is not a necessary condition for fair Hamiltonian paths.

## Construct the fair cycles

For any integer k≥q, add k−q uniform 2-factor samples from a perfect-matching decomposition of the bipartite double cover, as in the original proof. This gives connected degree-2k schedules with expected multiplicity 2k/d on each base edge. Put
~~~
L = mδ/(md+δ).
~~~
Choose a common integer ℓ from floor(L), ceil(L), with rational probabilities of mean L. Conditional on ℓ choose a base schedule of degree 2k for k=m−ℓ; the stated size bound ensures k≥q. In each fiber independently choose an ℓ-edge matching with equal edge marginals. Its edges and its unmatched singleton vertices form k paths. Assign them uniformly to the k occurrences of that base vertex in an Euler tour and orient each two-vertex path uniformly. Tours and matching choices can be taken independently conditional on ℓ. Joining successive visits gives a Hamiltonian cycle because distinct fibers of successive base vertices are joined completely. It is a simple cycle since the total number of vertices is at least three.

For δ>0, each internal edge has conditional use ℓ/|E(H)|. Regularity gives a particular vertex matching probability 2ℓ/m. Its probability of being the incoming endpoint of a particular visit is
~~~
((1−2ℓ/m) + (2ℓ/m)/2) / k = 1/m.
~~~
The outgoing probability is the same. A transition joins two distinct fibers, whose local assignments are independent conditional on the tour and ℓ; it hits each of its m² edges with probability 1/m². The unconditional internal and external edge uses are respectively L/|E(H)| and 2(m−L)/(dm²), both equal to 2/(md+δ). When δ=0 use singleton visits only. All probabilities are rational and finite, so clearing denominators gives a multiset. Uniformly removing one edge of each cycle yields the fair path multiset.

## Fixed-cardinality matching distributions

We need equal edge marginals at ℓ=floor(L), ceil(L). A sufficient condition is ℓ≤floor(mδ/(2(δ+1))). By [Vizing's theorem](https://cir.nii.ac.jp/crid/1570291226292177664), a simple graph of maximum degree δ has a proper edge coloring by δ+1 colors. If two color classes differ in size by at least two, their union has an alternating path with one more edge of the larger color. Swap those two colors on the path. The sum of squared class sizes decreases, so this process terminates with equitable sizes. Choose a class with probability proportional to its size, then a uniform ℓ-subset of that class. Every edge is used with probability ℓ/|E(H)|. For ℓ=0 use the empty matching.

For d≥2 and δ>0, L<δ/2. For even δ, ceil(L)≤δ/2≤floor(mδ/(2(δ+1))) since m≥δ+1. For odd δ, m is even, and either H is complete at m=δ+1 or m≥δ+3. In the latter case mδ≥(δ+1)², so the lower bound is at least (δ+1)/2≥ceil(L). For complete H, a uniform matching of any required size has equal marginals, since permutations are edge-transitive and ceil(L)≤floor(m/2).

For d=1, the base is K₂, and when H is complete the product is complete. Otherwise, if δ<(m−1)/2, then m≥2δ+2 and the equitable coloring supports every size up to δ, including ceil(L). In the remaining dense noncomplete case put t=floor(m/2). The constant vector \(x_e=2t/(mδ)\) belongs to the [matching polytope](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf). Its vertex sums are ≤1. For an odd set S of size s≤δ, the bound \(e(S)≤s(s−1)/2\) and \(x_e≤1/δ\) give the odd-set inequality. For larger proper odd S, its complement has size \(u≤δ\), and at least \(u(δ-u+1)≥δ\) edges leave the complement. Hence \(e(S)≤δ(s−1)/2\). If the full set is odd its inequality is exact. The vector has total weight t; every matching has size at most t, so every matching in a convex decomposition has size exactly t. There is a rational decomposition because both the vector and polytope vertices are rational. Since δ≤m−2 gives L≤t, uniform subsampling gives both required integer sizes and preserves equal marginals.

## A sharp obstruction for bridges

For any nonempty proper S⊂V(G), the cut obtained by taking all fibers over S has exactly \(m²|\partial_G S|\) edges. Every Hamiltonian cycle crosses it at least twice. In a fair cycle distribution on this \((md+δ)\)-regular product, each edge has mean use \(2/(md+δ)\). Thus
~~~
m² |∂_G S| ≥ md+δ
~~~
is necessary. If G has a bridge, take the shore of that bridge. The bound is precisely the sufficient one given by the doubled base schedule q=d. For example take two K₄s, subdivide one edge in each, and join the subdivision vertices by a bridge. This is a connected cubic base. Its independent blow-up admits fair cycles at m=3 but not m=2, and fibers H=K₃ at m=3 fail while H=K₄ at m=4 pass. This uses no assumption about a Hamiltonian cycle in the base itself.

## Exact finite controls

The matching and Euler expansion replay checks 22 schedules, 440 literal cycles, and 378 matching-polytope odd inequalities. Fixtures include two disconnected regular fibers, C₃⊔C₄ and K₅⊔K₅. The cubic bridge control verifies the crossing obstruction on the exact complete bipartite bundle, then samples positive-case schedules and checks every lifted vertex and edge. The general argument above proves all equal marginals; the finite replays are controls, not a certification of full Fair Traversal. No Lean verification is claimed.
