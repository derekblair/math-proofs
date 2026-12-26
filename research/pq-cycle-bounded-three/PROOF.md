# Three-slot archives on a cycle: a stronger quadratic lower bound and explicit compression

## Ideal model, unchanged

In the fixed-support witness model, the n public slots have cyclic order; authorized classical replies are singletons and endpoint XORs of cycle edges (the path plus its one closing exception). A whole raw archive can expose any R of at most three slots, jointly realizably with any such edge/singleton replies. The count M_3(n) is the least size of a fixed sufficient family of supports. This is a combinatorial witness-count result, not a count of retained keys in every model, a new KEM, or a practical security or Lean claim.

The ideal binary-span argument says that for each nonempty maximal cyclic run I of V\R a sufficient family contains some H with I⊆H⊆V\R. Necessity follows by releasing a tree on I and one unit row at every other live slot; sufficiency follows because the exposed span's orthogonal space has a basis of indicators of unanchored components of the observed pair graph. Such a component is contained in some maximal run of V\R. In particular the full V is necessary, and each proper I must occur as a maximal run of at least one witness, by exposing its immediate exterior boundary. Its length is denoted by ℓ. If a proper I is not itself a witness (a standalone), it must appear as an exact run in at least two witnesses: for one witness H, expose both boundary slots and one slot of H\I. Moreover, if exactly two proper supports H,H' carry a non-standalone I as a maximal run, their extras H\I and H'\I are disjoint. Otherwise their shared extra slot together with the boundary would destroy both. Long runs of length n−1 or n−2 are necessarily standalone since there is no place for an extra run. For these arguments the boundary has two vertices whenever extras can exist.

## Baseline and accounting slack

A proper support H has physical capacity C(H)=Σ_J(|J|+1)≤n, summing over all its nonempty maximal cyclic runs J; after each run assign the first gap vertex clockwise. Its gap deficit D(H)=n−C(H) is the sum of (gap length−1) over its maximal gaps.

Charge demand c_I=min(n,2(ℓ+1)) per proper run I. If I is a standalone support, allocate c_I to that support only; otherwise pick any two distinct witnesses carrying I as a maximal run, and charge c_I/2 to each occurrence. At any non-standalone support a run receives at most its capacity, and a standalone support has total charge at most n. Thus the row-slack W(H)=n minus its total charge is nonnegative. Let W=Σ W(H) over proper supports. The forced V is separate, so
```
n (|F|−1) = Σ_I c_I + W.
```
The baseline Σ_I c_I/n is (3/4+o(1))n², by the Riemann sum of min(1,2x) for the n intervals of each length. Here we prove that W itself has positive cubic leading order.

For an exact-two non-standalone run I in H,H', their extras are disjoint. Every run J of H other than I is then contained in a gap of H'. Within a gap of length g, the sum over these disjoint J of (|J|−1) is at most g−1 if there are any, and zero otherwise. Consequently
```
Σ_{J maximal run in H, J≠I} (|J|−1) ≤ D(H').
```
The same holds in reverse. Such H,H' each have at least two runs and therefore are not standalone supports in the accounting, so D≤W for these two rows. We need not assume D≤W for a standalone row.

## Improved lower bound: 167/216

Fix any 0<η<1/8 and an integer k≥1/η. Consider interval lengths x=ℓ/n in [η,1/2−η]. Set s(x)=min(x,1−2x) and θ_I=max(0,s(x)−η). Call a witness high for I if its accounting slack is at least nθ_I. A standalone is high for I once n≥2/η, since n−c_I≥n(1−2x)−2. If I has at least three occurrences and no standalone, at least one is uncharged, with slack at least ℓ+1≥nθ_I. (This row cannot itself be standalone.) It remains to analyze exact-two runs with both rows low; θ_I is then positive.

An H with W(H)<nθ_I has charge exceeding n(1−θ_I). Its charge from I is at most ℓ+1. Each other run of length >k has capacity at most (1+2/k)(|J|−1), and the gap-deficit bound in the other row controls the sum of their capacities by (1+2/k)nθ_I. Thus the charge in H made by lengths ≤k is strictly greater than
```
n[1−x−(2+2/k)θ_I] − 1 ≥ ηn−1.
```
For the inequality, 1−x−2s(x)≥0 on [0,1/2] (it is 1−3x below 1/3 and 3x−1 above), s(x)≤1/3 and k≥1/η. All length-≤k runs together get total charge at most n·Σ_{j=1}^k 2(j+1)=O_k(n). Hence only O_η(1) distinct witnesses can have such a large small-run charge. Each contains at most 1/η intervals with length at least ηn, so only O_η(1) considered intervals fail to have a high witness.

Assign each other considered interval to one high witness. Within any particular row, assigned intervals are disjoint maximal runs, with summed lengths at most n. Each of their θ_I is at most W(H)/n, even though θ_I varies with interval length. Thus Σ assigned ℓ θ_I≤W(H) in each row. Summing, taking n→∞ with η fixed, and then letting η↓0 proves
```
liminf W/n³ ≥ ∫_0^(1/2) x min(x,1−2x) dx = 5/216.
liminf M_3(n)/n² ≥ 3/4+5/216 = 167/216.
```
This bound rules out matching the old 3/4 leading coefficient by any sufficient fixed family in this model, not just families with exactly two copies.

## Upper bound from disjoint interval packs and antichain codes

Start with V and each proper interval as a separate support. For any chosen exact length ℓ and integer m, write q=floor(n/m) and assume ℓ≤q−1. For each i=0,…,q−1 take the m starts i, i+q,…, i+(m−1)q, with cyclic step at least q. They define a pack of pairwise disjoint nonadjacent intervals, and their union has exactly m runs. The n−mq remaining starts stay standalone. Set r(m)=min{r: binom(r,floor(r/2))≥m}; assign the m runs distinct subsets of [r(m)] of cardinality floor(r(m)/2). Instead of using the m standalone runs, use r(m) supports, one for each code coordinate, containing the union of precisely the runs whose code includes it. Omit empty rows and deduplicate.

If R is a legal three-slot raw union and one packed run I is maximal in V\R, its two boundary slots lie in R but outside all other pack members. There is at most one additional raw slot, so at most one competing run in this pack is hit. Distinct equal-weight codewords are incomparable, giving a coordinate containing I and excluding that competitor. If no run is hit, any coordinate containing I works. This proves sufficiency, independently for every exact length packed. Choosing (m,r)=(20,6),(10,5),(6,4),(5,4) for increasing disjoint length ranges [1,floor(n/20)−1], [floor(n/20),floor(n/10)−1], [floor(n/10),floor(n/6)−1], [floor(n/6),floor(n/5)−1] saves (4/45+o(1))n² supports, so limsup M_3(n)/n²≤41/45.

For an explicit stronger finite list, set a_m=max_{5≤j≤m}(1−r(j)/j) for 5≤m≤64. On the length fraction band [1/(m+1),1/m), use the group size j attaining a_m; on [0,1/65), reuse a_64. Total savings tend to Σ_{m=5}^64 a_m/[m(m+1)]+a_64/65, giving an upper bound below 0.901401. Exact integer implementation at length ℓ chooses a maximum gain among 5≤j≤64 with ℓ≤floor(n/j)−1, handling boundaries directly. The controls verify exact rational inequality with no floating-point dependence. These lower and upper bounds do not imply the existence or exact value of a limiting leading constant.
