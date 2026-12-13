# Coordinate-structure obstructions to a 683-edge square-free Q8 graph

These are necessary conditions, not a proof that 683 is impossible. The first uses [Zhou et al., Theorem 1.1](https://arxiv.org/html/2611.27284v2) (`ex(Q7,C4)=304`) and the star-capacity method in their Lemma 2.3. The second is independent of the Q7 bound. Neither concerns equality of **defect** facets, which is different from the equality of physical edge facets treated here. No Lean verification or literature-priority claim is made.

## 1. Physical facet disagreement and the signed crossing defect balance

Split along any coordinate of a square-free Q8 graph with m edges. Identify the resulting Q7 facets by the natural coordinate reflection, and call their physical edge sets F0,F1. Let S be the vertices of the projected Q7 above which the connector is chosen, T its complement, c=|S|, M=|F0|+|F1|=m-c. Let z,w count all horizontal facet edges, with multiplicity across the two facets, lying internally in S and T respectively. An internal S edge is never in both F0 and F1, because the two connectors would complete a square. Therefore the physical edge symmetric difference Δ=|F0 xor F1| satisfies Δ>=z>=z-w.

Let D_S be the sum of horizontal degrees over S in both facets. An S–T edge contributes one, an S–S edge two, and a T–T edge zero, so D_S=M+z−w. For every integer degree d from 0 through 7 the terms
```
a(d) = binom(d,3) − (6d−20)
b(d) = binom(d,3) − (10d−40)
```
are nonnegative (discrete convexity, with tangencies across 4–5 and 5–6). Define P as the sum of a(d) over the two copies of S and b(d) over the two copies of T, using horizontal degrees. The **exact** aggregate three-star count in the two facets is then
```
6 D_S + 10(2M−D_S) + 40c − 10240 + P
  = 16M − 4(z−w) + 40c − 10240 + P.
```
There are 560 coordinate 3-cubes in each Q7. At most **one** root of a given parity can have a full three-star in one 3-cube: any two distinct same-parity vertices have distance two and share two cube neighbors, so the two stars would contain a square. This gives at most 2240 total stars for the two facets. For m=683 we obtain
```
z−w >= 6c − 388 + ceil(P/4).
```
Since c>=683−2·304=75, **every physical opposite facet pair differs in at least 62 edges**. In particular a coordinate reflection alone cannot be an automorphism of any example on 683 edges.

There is also a direct parity-defect interpretation. Write E_i for the number of even crossing squares on this axis and D_i for its signed crossing count (#empty minus #exactly two opposite retained edges). Let a_S count the internal S base edges with no horizontal edge chosen, b_T the internal T base edges with an even number of chosen horizontal edges, and p_T the internal T base edges with both horizontal edges chosen. Then z=e(S)−a_S, w=e(T)−b_T+2p_T. Internal S crossing squares contribute −a_S to the signed statistic, internal T contributes b_T−2p_T, and S–T crossing squares contribute zero. Since e(S)−e(T)=7(c−64) by degree regularity,
```
D_i = z−w − 7(c−64), and hence
D_i >= 60−c + ceil(P/4)   if m=683.
```
In particular a focal small-crossing model must have `P <= 4(c+E_i−60)`. This test uses the candidate's local horizontal degrees and actual connector positions, not only the number of even squares. It need not eliminate a model all of whose global degrees are 5 or 6 (then P=0). The physical disagreement also obeys `E_i=448−|(F0 xor F1) xor cut(S)|`, because a crossing square is even exactly when its two horizontal bits and its two connector bits have the same parity.

For comparison across all axes, if n_odd is the number of odd squares and n_adj the number of exactly-two-adjacent-edge squares, then `sum_i Δ_i = n_odd+2n_adj`: a square contributes one for each directional pair of horizontal counterparts which is unequal. A square-free graph has no four-edge square; empty and two-opposite-edge squares contribute zero. Summing the individual lower bounds alone does not contradict the possible profiles of a hypothetical 683-edge graph.

## 2. Obstruction to containing coordinate parity templates

For each selected axis i, choose one parity b_i for the other coordinates. The **template** in direction i consists of the 64 ambient edges in direction i on that chosen parity; call them mandatory, without assuming they are retained. The other edges in those selected directions are optional. The holes h are the number of mandatory edges not retained.

In any square whose two directions are selected, exactly one edge per direction is mandatory. Hence two mandatory edges and two optional edges each form a wedge (two adjacent edges). Every wedge of retained optional edges is therefore a witness that at least one of the other two square edges is a mandatory hole. One missing mandatory edge belongs to at most k−1 squares in the k selected directions, so charge at most k−1 optional wedges to that hole. Remove one selected optional edge from every original such wedge (unions of nominated deletions only help). At most (k−1)h optional edges are removed and the remainder is a matching. No maximum matching algorithm hypothesis is used.

### Six directions: at least five holes

Fix six axes and partition into their four Q6 fibers. In each fiber the template is governed by a parity vector of six bits, adjusted for its fixed coordinates. A translation t changes these bits by `parity(t)·1+t` over F2. This map is injective for even dimension: if every coordinate of t equals parity(t), their sum is zero, hence t=0. Thus any choice normalizes to a common parity. The optional ambient graph lies between alternating consecutive Hamming-weight layers. Per fiber, its matching size is bounded by the sum of the smaller layers, at most `1+15+6=22` or `6+15+1=22` depending on the chosen alternating side. Across the four fibers there are at most 88 matching edges. The six selected directions contain at most
```
384 − h + 88 + 5h = 472 + 4h
```
retained edges. The other two directions lie in 64 Q2 fibers and hence contain at most 192 retained edges. In all,
```
m <= 664 + 4h.
```
Therefore any 683-edge example leaves at least five holes among **every** choice of six selected directions and template parities. In particular it cannot fully contain six directional parity classes.

### Eight directions: at least 23 holes

For all eight axes, use the same invertible translation to normalize all mandatory edges to run from an odd lower layer to the next even layer. If h_j is the number of holes between layers j and j+1 for j=1,3,5,7, their sum is h. Let y_i be the number of selected optional edges in the pair of consecutive layers i and i+1 for i=0,2,4,6. Put N_k=binom(8,k), the size of layer k. Its optional-degree sum is y_i if k belongs to that pair. The minimum possible number of optional wedges there is
```
W_n(y) = n*binom(q,2)+r*q, where y=n*q+r, 0<=r<n,
```
because moving a unit of degree from any larger degree to a degree at least two smaller never increases the sum of binomials.

A mandatory hole in layers j,j+1 occurs in j squares whose optional wedge center lies in layer j−1 and 7−j squares whose optional wedge center lies in layer j+2. Indeed at the upper endpoint (weight j+1) the second mandatory edge goes down along one of the other j ones; at the lower endpoint (weight j) it goes up along one of the other 7−j zeros. These are all its square choices. For each layer separately the total number of optional wedges is therefore at most the corresponding component of
```
(h1, 0, 3h3, 6h1, 5h5, 4h3, 7h7, 2h5).
```
For fixed h1,h3,h5,h7, bound each y_i separately by the largest integer with both layer wedge inequalities, and by the number of ambient edges N_i(8−i) of that block. Maximize the sum over the weak compositions of h. The displayed exact script uses only integers and gives these upper bounds on the total selected optional edges, in order for h=0 through 23:
```
93 100 107 114 119 123 129 132 139 142 148 152
157 162 165 169 171 175 178 180 185 187 191 194
```
For h<=22 the total bound `512−h+sum_i y_i` is strictly below 683. Thus a 683-edge example leaves at least 23 holes from **every** choice of all eight parity classes. At h=23 the **relaxation** permits 683; neither attainability of this relaxation nor existence of a graph is asserted.

## 3. When the even-square defect count is small

Let M be any full eight-axis template, with 512 edges, and let X be the symmetric difference of G with M. It has t=m−512+2h edges. Every square has exactly two M edges, so the number E of even squares of X is that of G (square-freeness of X is not necessary). On a square with k edges of X the number of adjacent X pairs is at most k−(k mod 2). The shortfall is one for exactly two adjacent X edges, two for exactly two opposite X edges, and zero otherwise. Thus, writing e_X(2adj), e_X(2opp) for the respective counts, the exact identity is
```
sum_v binom(d_X(v),2) + e_X(2adj) + 2 e_X(2opp)
     = 7t −1792 + E.
```
The sum of binomials is at least 4t−768 by the degree supporting line binom(d,2)>=2d−3. Dropping the nonnegative shortfalls gives `E>=1024−3t`. At m=683 this implies `E>=511−6h`; in particular **if E=41 then h>=79**.

There is a refined version using the physical defect profile. Write `E0,O,A` for the empty, two-opposite and two-adjacent retained-edge squares of G. An empty G square or a two-opposite G square produces two adjacent X edges. A two-adjacent G square produces either 0, 4, or 2 opposite X edges: the first two cases occur when its wedge equals the M wedge or the complementary wedge. Let B count the last (mixed) case. The odd squares of G stay odd. The exact identity therefore has shortfall `E0+O+2B`. Subtracting this from the total even count gives
```
A >= 511−6h + 2B       if m=683.
```
Using the square degree identity (Zhou et al., Lemma 2.4), `E0−O = 1 + V` at m=683, where `V=sum_v ((d_G(v)−5)(d_G(v)−6)/2)` is the nonnegative degree-variance excess. Equivalently
```
E >= 512−6h + 2O + V + 2B.
```
Keep the exact convex slack `U=sum_v ((d_X(v)−2)(d_X(v)−3)/2)`. The complete relation reads
```
E = 512−6h + V+U + 2O + 2B       at m=683.
```
It is an equality, not an approximation. The following degree coupling strengthens the 79-hole bound to **92** at E=41. Normalize the complete template to odd-to-next-even layers as above. At layer ℓ, a vertex has k mandatory positions, where k=8−ℓ for odd ℓ and k=ℓ otherwise. If a mandatory edges incident there are holes, and s optional edges are retained, then g=d_G=k−a+s and x=d_X=a+s. All possibilities satisfy the pointwise exact inequality
```
((g−5)(g−6)+(x−2)(x−3))/2  >=  b_ℓ + alpha_ℓ a + [ℓ even] g
b     = (−2,  4, −5,  1, −6, 0, −5, 1, −2)
alpha = ( 0, −3,  3, −1,  1, 1, −1, 3, −3)
```
(the replay checks the complete bounded table 0<=a<=k, 0<=s<=8−k). The b baseline sums to −608. The a-terms vanish because alpha has opposite signs across each mandatory layer-pair, and both endpoints of a hole contribute once. The sum of g on even layers is m. Hence V+U>=75.

The layer-zero wedge condition gains two further units. If there are q selected edges out of the layer-zero vertex, its slack in the displayed inequality for q=0,...,8 is (20,12,6,2,0,0,2,6,12). Its q chosen layer-one endpoints have s=1; there their slack is exactly a(a−1). Every unordered pair of chosen endpoints forms an optional wedge at layer zero. Its square must have a missing mandatory edge incident to one of those endpoints. Distinct pairs require distinct holes: the mandatory edge's layer-two endpoint identifies the pair of directions. Hence the sum of a at those q endpoints is at least binom(q,2). By `a(a−1)>=2a−2` their total slack is at least `max(0,2*binom(q,2)−2q)`. Adding the layer-zero slack is at least 2 for each q; all other local slack is nonnegative. This proves `V+U>=77` and
```
E >= 589−6h       at m=683.
```
Thus E=41 forces h>=92; the maximum overlap with a directional parity template is at most 420 edges. To compute the minimum h over all choices, maximize separately on each axis: subtract the sum of the eight directional parity-majority edge counts from 512. No 2^8 template search is needed. This is an obstruction near a simple level-based template, not a claim that all near-extremal graphs are near one. The controls check all sixteen square-edge patterns, both known witnesses, all four possible mandatory wedges in one square, and the exact slack-weight table and bound.

## Replay and known examples

Run `python3 control.py` in this directory (Python 3.10+ standard library only). The exact check covers 17,550 weak compositions for the eight-axis bound (including h=23), all 256 parity-template shifts and the complete mandatory-hole coface census. Two actual square-free 682-edge controls are included with source pointers and reproduce the axiswise identities and margins: Minamoto's published odd-square graph and the non-odd graph in PR #293's kernel certificate. The latter has physical opposite-facet differences 215–241, not near the lower bound 62; its best directional-parity template misses 160 of the 512 edges. The odd graph's differences are 196–240 and its best template misses 158 edges. These tests illustrate that the exclusions are genuinely scoped and do not nearly determine the unrestricted maximum.


## 4. Coupled wedge certificate: at least 98 holes at E=41

The previous section did not account for how many of a missing mandatory edge's possible cofaces use an actually retained optional edge. A stronger linear relaxation counts these. For layer ℓ=0,...,7 define j(ℓ)=ℓ+1 when ℓ is even and ℓ−1 otherwise. Then
```
W_ℓ = sum_{v in layer ℓ} binom(s_v,2) − sum_{v in layer j(ℓ)} a_v s_v <= 0.
```
Indeed charge each retained optional wedge to a missing mandatory edge of its square, together with the selected optional wedge-edge incident to that hole at the intermediate layer j(ℓ). A pair of this kind determines the square uniquely, and it is associated to only one of the two possible wedge centers (at the fixed level ℓ). Thus at most the right-hand product budget can be used. We need not count unused or multiply available charges.

Use nonnegative multiplicities of the 165 local states (ℓ,a,s) above. The eighteen exact equality rows, in this order, are (1) the nine layer sizes; (2) equality of the hole degree sum at the lower and upper layers of each mandatory pair (1,2),(3,4),(5,6),(7,8); (3) equality of the optional degree sum at the lower and upper layers of each optional pair (0,1),(2,3),(4,5),(6,7); (4) the G degree sum on even layers, equal to 683. Let q(ℓ,a,s) be the combined per-vertex penalty V+U from the previous section. Add nine inequality rows, in order: (1) q minus six times the hole count on odd layers, with global right side E−512 from the exact identity and nonnegative O,B; (2) the eight wedge rows W_ℓ<=0. The number h of holes is the sum of a on odd layers because every mandatory edge has an odd lower endpoint.

The following integer weights give a verified dual certificate against objective 1800h. They are multiplied by the rows in the order just specified:
```
equalities:
(-3696,1056,-5328,368,-6090,-1116,-7128,-3750,-8976,
 -576,-576,-546,-264,528,104,-744,-2007,1320)
inequalities:
(-264,-528,0,-528,-424,-342,-372,-318,-669)
```
All inequality multipliers are nonpositive, and for every local state the weighted column sum is at most 1800 times its contribution to h. The complete pointwise checks use integers only. The weighted equality right side is 50380, and the weighted inequality right side is −264(E−512). Therefore every square-free 683-edge graph satisfies
```
450h + 66E >= 46387
```
for every choice of full directional parity template. At E=41, h=97 falls short by 31, so **h>=98**; equivalently at most 414 edges coincide with a directional parity template and the sum of the directional parity imbalances is at most 145. This supersedes the 92-hole bound in Section 3 while retaining its simpler elementary certificate. These are necessary conditions on a structured subset, not a claim that every hypothetical 683-edge graph is template-close. The final replay also evaluates the sharpened wedge rows on both actual 682-edge fixtures.
