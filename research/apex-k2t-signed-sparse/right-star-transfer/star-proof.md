# Exact signed sparse counting with a connected right shore: K2,t plus a star forest

Fix t≥2 and a star forest J on t right roles (isolated vertices are allowed). Let H have two independent left roles A,B, all 2t cross edges, and exactly J within the right shore. On an unrestricted m-edge loopless structural host, with independently signed ordered weights on every role-edge and arbitrary unaries/role masks, exact weighted H-homomorphism counting takes O(n+m^(2−1/(4t)+ε)) arithmetic operations for each fixed ε>0. For t=5 an explicit threshold schedule gives O(n+m^(1.829+ε)). Hence the eleven-edge K2,5 plus one right edge is included; for t=5 the same exponent also covers two disjoint right edges and a two-edge right path. Exact injective counting attains the same respective bounds when J has at most two edges; no injective guarantee is asserted for general J. The host has no sparsity promise besides the input m-edge measure. The optional n term is for reading explicitly supplied isolated labels. Live structural edges with numerical zero weights stay live for scheduling. Bounded signed integer weights use the same exact good-modulus arithmetic model as the earlier signed clique kernels. This is not a bound for arbitrary K5 or for the different motif apex(K2,3) plus a right edge.

## Degree partition and both-low signatures

Let left roles be low at original structural degree ≤m^L, high otherwise, with h=1−L. Each high left domain has O(m^h) labels. Low retags do not change host labels or nonadjacent equality: weighted homomorphisms may have A=B. When both left roles are low, independently for each left role enumerate all ordered t-tuples of right labels from each low label's appropriate structural neighbors (honoring the separate right domains). Add the left unary times all its t ordered edge factors to the corresponding signature table. The cost of both streams is O(∑_{v low} d(v)^t)=O(m^(1+(t−1)L)), with exact sorting or hashing. Join the signature tables and multiply the two accumulated sums with every right unary and every right internal edge factor exactly once. For missing right support insert zero; no need to enumerate unaccepted full assignments before the join. These weights do not separate across individual right vertices unless their component is a singleton—an internal edge is checked on its two fixed signature entries.

## Exactly one left role low: pin it, retain all right couplings

Fix low a of degree around g=m^ℓ with 0≤ℓ≤L, taking its left unary once. Every right domain clips to that label's actual structural neighborhood of width at most g. The other left role b is high and is nonadjacent to a in H, so do not clip it: its global width is O(m^h). Suppose right component has center Y and leaves R_1,…,R_k. For each leaf, form
```
X_j[b,x]=u_{R_j}(x) f_{A R_j}(a,x) f_{B R_j}(b,x),
M_j[b,y]=Σ_x X_j[b,x] f_{R_j Y}(x,y).
```
This is a single rectangular matrix product in dimensions capped by (h,ℓ,ℓ), with construction and output included. Multiply those leaf-sum columns pointwise with the center unary and its two left incidence factors, and sum across y for each b to obtain the complete component contribution. A singleton uses just its one weighted sum over the clipped domain, also within that cost (a direct product of vectors or loops through b and y). Only after forming each component contribution multiply independent components and the remaining left unary and sum over b. Choose L≤1/2 so h≥ℓ, and use
```
W(h,ℓ,ℓ)=h+ℓ+ℓ²/(4h).
```
For a degree bin there are O(m^(1−ℓ)) pins, hence maximum charge 1+h+L²/(4h). The opposite pinned orientation uses the same exact formula with swapped ordered factors. Zero-degree pins contribute nothing.

## Both left roles high: actual tagged-center axes and sparse leaf witness balancing

We compute a full left-pair moment for each right component, by factoring over the leaves **only once the right center is fixed**. Suppose Y has at least one leaf; use actual oriented structural edges (a,y) between high A labels and center-role candidates as first matrix axis, size O(m), and high B labels as the other output axis, size O(m^h). This is an edge-indexed axis, not the Cartesian product of the full A and Y domains. For each fixed leaf role R_j compute its exact moment
```
T_j((a,y),b)=Σ_x u_{R_j}(x) f_{A R_j}(a,x) f_{Y R_j}(y,x) f_{B R_j}(b,x).
```
Split x at the low threshold m^T on the sum of its structural degrees into the allowed A, B, Y domains. The sum of these restricted degrees over x is O(m), with multiplicity between domains allowed and only constant many such sides. For a low x enumerate its **actual ordered tripods** (a,b,y) from those neighbor lists, keeping only (a,y) on the tagged axis. Accumulate the same signed product in the moment table. The number of operations over all low x is O(m^(1+2T)), as a candidate of restricted degree g produces at most g³ tripods. For high x there are O(m^(1−T)) witnesses; build
```
G[(a,y),x]=u_{R_j}(x) f_{A R_j}(a,x) f_{Y R_j}(y,x),
H[x,b]=f_{B R_j}(b,x)
```
and multiply with W(1,h,1−T) including setup. Add the low moment. For each (a,b), sum over the tagged y rows of a the product of all leaf moments times u_Y(y) f_{AY}(a,y) f_{BY}(b,y). This costs at most m^(1+h), already covered by W, and evaluates each coupled center–leaf edge exactly once. There is no assumption that y adjacent to b before clipping the output; absent by edges have zero weight. Center factors are not incorrectly multiplied once per leaf.

For a singleton right component use signed left-pair moments directly: low right witnesses enumerate actual neighbor pairs in O(m^(1+T)); high witness matrix multiplication uses W(h,h,1−T)≤W(1,h,1−T). Each pair output is O(m^(2h)), also covered. Multiply all component pair moments, both left unaries and masks; sum over the two left labels. This covers repeated right labels in different components (homomorphism semantics). Numeric zeros in independent projections never serve as structural omission rules.

## Exact exponent bounds and injectivity scope

The complete exponent upper is
```
max(1+(t−1)L, 1+h+L²/(4h), 1+2T, W(1,h,1−T)).
```
For each fixed t≥2 take L=1/(2t), T=1/2−L/4. Then h=1−L≥3/4, 1−T=1/2+L/4≤h. The first term is ≤3/2; the second is ≤2−L/2 because L²/(4h)≤L/2; the third is exactly 2−L/2. For the fourth use the ordered rectangular formula with x=1,y=h,z=1−T:
```
W=1+h+(max(z(1+h)−h,0))²/(4hz).
```
The bracket is L−L²/4, and the added penalty is at most L²/(2(1−L))≤L/6 for 0<L≤1/4. Consequently ≤2−L/2. At t=5 the sharper L=.207,T=.414 yields branch charges 1.828, <1.807,1.828, and W(1,.793,.586)≈1.828726569; all are <1.829, exactly checked by integer rational cross-products. Computing degrees and role domains, constructing actual edge-indexed axes and dictionaries, and separately summing the fixed number of component costs introduce only smaller terms or absorbable polylogarithms. Dyadic width bucket rounding can use a finite fixed rational shape grid to absorb approximation into ε.

Any nonzero map has different left and right images because all cross edges are present in H and host loops are absent. For injectivity apply partition-lattice Möbius inversion within each shore. A quotient with a collapsed edge vanishes; parallel contributions are the pointwise product of their weights, with unaries multiplied when roles are identified. If there were at most two original right edges, every surviving simple right quotient still has at most two edges and hence is a star forest; in particular two disjoint edges can become a genuine two-edge shared-center path, covered by the regime above. If both left roles are merged, pad a unique dummy second left role with all its incident weights one to each allowed right label. If right identifications reduce t, pad unique singleton dummy right roles with unit cross factors. Implement dummy roles via tagged labels and never admit them as original role images. After ignoring original structurally isolated labels, each dummy consumes only O(m) edges and the oracle is used at the original fixed t, with exact sum preserved. General star-forest quotients need not be star forests, so only the stated injective extension follows.

## Matched comparator and exact finite controls

The [matched-treewidth framework of Finding and Counting Patterns in Sparse Graphs](https://arxiv.org/html/2301.02569) applies to a width-three decomposition: each right star uses a bag {A,B,y,x} per leaf x containing matching A–y, B–x, attached around shared {A,B,y}; singleton bags {A,B,y} have a matched edge and the other left role adjacent to y. Join component subtrees along overlap {A,B}. Thus it gives an Õ(m²) hom baseline, not just its eleven-edge blanket bound. Exact signed baseline can also be seen directly by enumerating edge-pair assignments within each matched bag (at most m²), dynamic-programming their intersection keys, and multiplying the signed factors; fixed many right and left factors and numerical cancellation pose no issue. The current bound strictly improves that matched comparator for the stated unrestricted motif but is not a survey priority claim against all possibly specialized algorithms.

The primary rectangular bound is [Amanov–van den Berg–Zuiddam Theorem 1.2](https://arxiv.org/html/2610.30054v1), with the 9/4 frontier and asymmetric formulas, and [Uznański](https://arxiv.org/html/2610.10494v1). Detection, modular-parity and approximate options are not treated as exact signed comparators. The native Node arithmetic replay compares 195 signed small fixtures across singles, matching edges and genuinely multileaf stars, separate low/high witness moments, and 30 injective partition checks including 210 quotient appearances with two edges merging to a common center. Exact BigInt verifies the t=5 threshold charges. The proof supplies asymptotics; the control implements literal contractions, not fast matrix multiplication times.
