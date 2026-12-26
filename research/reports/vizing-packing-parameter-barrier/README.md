# Exact realization of the 2/3 Vizing packing-parameter barrier

December 7, 2026 • written proof and independent exact replay; arithmetic lemmas kernel-checked in Lean. This resolves the parameter-realizability question explicitly left undecided in Remark 6.3 of Aliabadi–Krop, *A 2/3 Bound for Vizing's Conjecture*, [arXiv:2607.01109v3](https://arxiv.org/html/2607.01109v3). It does not prove or disprove Vizing's conjecture or show the actual product domination ratio is 2/3.

## Theorem
For each integer k>=3 there is a connected finite split graph F_k with
```
gamma(F_k)=k,
rho(F_k)=1,
rho^{ {2} }(F_k)=k,
gamma_f(F_k)=k/2.
```
Here rho is the maximum distance-two packing (disjoint closed neighborhoods), rho^{ {2} } is the maximum nonnegative integer weight with closed-neighborhood sum at most 2, and gamma_f is fractional domination. Consequently for every rational 0<p<=1/3 there exists a finite graph G with
```
rho(G)/gamma(G)=p,
rho^{ {2} }(G)/(2 gamma(G))=1/2,
gamma_f(G)/gamma(G)=1/2.
```
The entire minimizer segment in Proposition 6.1 is realized exactly at rational p by G=H, and asymptotically for irrational p. In particular p=1/4 is exactly realized by a connected graph on 108 vertices. Even replacing the lower bound on fractional domination by its actual value does not eliminate these examples.

## Construction
Let T be a k-element set and J a disjoint 2k-element index set. The independent part of F_k consists of the k vertices T and one vertex u_A for each (k+1)-subset A of J. The clique part consists of c_{j,P} for each j in J and unordered 2-subset P of T. Each c_{j,P} is adjacent to precisely the independent vertices in P and the u_A with j in A. It is adjacent to every other clique vertex. The order is k + binom(2k,k+1) + 2k binom(k,2).

## Domination number
For an upper bound, select k centers whose indices are distinct; assign their pairs to cover T (e.g. pairs consecutive around a cyclic listing of T). Every (k+1)-subset A intersects the selected k indices, and the clique is covered. Thus gamma<=k.

For a lower bound, take an arbitrary dominating set with d centers, and let t<=d count the distinct indices used by these centers. If t>=k then d>=k. Otherwise there are binom(2k-t,k+1) vertices u_A avoiding all selected indices. Since independent vertices have no edges between themselves, each such u_A must itself be selected. This binomial is at least k-t: fix a k-element subset of the unused indices and add each of the remaining k-t indices in turn. Therefore the dominating set has at least d+(k-t)>=k vertices. Equality follows.

## Packing numbers
Any two vertices have intersecting closed neighborhoods. For two vertices in T choose a center with their pair. For T and u_A choose an index of A and a pair containing the T vertex. Two distinct A,B intersect because each has k+1 elements in a 2k-set, so a center at their common index covers both. Two centers are adjacent, and a center and an independent vertex have a common neighbor in the clique. Thus the graph is connected, has diameter at most two, and rho=1.

For rho^{ {2} }, weight 1 on each vertex of T and zero elsewhere is feasible and has value k. Conversely take any integer 2-packing f.
- If its total clique weight d is positive, d<=2 since the clique is contained in a center's neighborhood. A center witnessing any positively weighted pair of independent vertices sees both and d. In particular when d>=1 there cannot be two distinct positively weighted independent vertices. For any single independent vertex choose an incident center; the sum of its weight and d is at most 2. So the total is at most 2.
- If the clique weight is zero but some vertex has weight 2, pair intersection prohibits any other positive vertex. Total is at most 2.
- Otherwise all positive weights are 1 on independent vertices. A mixed triple (one or two members of T and the rest outside T) has a common center: choose an appropriate pair of T and an index in A, or choose an index in A intersect B. Consequently a mixed support has size at most 2. A support wholly within T has size at most k. A support entirely outside T, of size s, meets each index j in at most two memberships (use any center at j). Counting incidences gives s(k+1)<=4k, so s<=3<=k.
All cases give upper bound k, and the exhibited weight attains it.

## Fractional domination
Weight 1/2 on T is a fractional packing: every closed neighborhood contains at most two members of T, so weak LP duality gives gamma_f>=k/2. Put equal fractional dominating weight on all 2k binom(k,2) centers, with total k/2, and no weight on the independent part. Each T vertex occurs in 2/k of the centers, giving neighborhood weight 1. Each u_A sees (k+1)/(2k) of centers, giving (k+1)/4>=1. Each center sees the whole clique, weight k/2>=1. This is feasible, proving gamma_f=k/2 exactly.

## Full parameter segment and exact multicover
All four parameters are additive over disjoint unions. For rational p=a/b in (0,1/3], put b=qa+r, 0<=r<a and q>=3. Take a-r copies of F_q and r copies of F_{q+1}. Then gamma=b, rho=a, rho^{ {2} }=b, gamma_f=b/2. This yields the claimed ratios. Irrational p follows by rational approximation. In particular F_3 alone realizes the endpoint p=1/3, F_4 the explicitly mentioned p=1/4, and F_k has p approaching zero.

The exact integer multicover parameter used by Hou–Lu can also attain its fractional lower bound along a blow-up in the number of components (not in vertices within a component). For fixed k take G=H as t disjoint copies of F_k, with t a multiple of 4 binom(k,2). Let m=gamma(G)-rho(G)=t(k-1). The fractional center weight in F_k is 1/[4 binom(k,2)]; multiplying it by m gives an integer m-dominating function. Its total on H is m gamma_f(H) and the dual gives the matching lower bound. Thus gamma^{ {m} }(H)=m gamma_f(H). In this family the exact Hou–Lu expression normalized by gamma(G)gamma(H) is (1+1/k)/2<=2/3.

The published Proposition 6.1 maximum of lower-bound expressions is exactly 2/3 at (p,1/2,p,1/2) for p in (0,1/3]. Our construction thus closes its explicit parameter-realizability caveat and shows that adding universal relations involving only these normalized packing/fractional parameters cannot exclude that extremal segment. It says nothing about whether any actual Cartesian product achieves the bound; stronger structural or product-sensitive inequalities are still needed.

## Verification and scope
- `vizing-packing-replay.cjs` constructs the literal graphs for k=3..7, checks their closed neighborhoods, all index-subset domination lower-bound cases, explicit dominating sets, fractional primal/dual feasibility, triple incidences for k<=5, and exhaustive two-vertex domination and four-vertex binary packing failure for the 36-vertex F_3. Output: 6,186,433 exact checks passed. The universal argument is written independently of the finite replay.
- `VizingPackingBarrier.lean` verifies general arithmetic used for the outside-support and mixed-support bounds and exact disjoint-union interpolation, using ordinary Lean kernel tactics and no admitted statements. The complete graph incidence argument is not yet end-to-end formalized in Lean.
- Source checked: Aliabadi–Krop [arXiv:2607.01109v3](https://arxiv.org/html/2607.01109v3), Proposition 6.1 and Remark 6.3; earlier Steiner [arXiv:2606.14414v1](https://arxiv.org/html/2606.14414v1). A targeted literature search found no direct answer to this remark, but novelty remains unverified. Independent peer review pending. No full conjecture claim or external submission.
