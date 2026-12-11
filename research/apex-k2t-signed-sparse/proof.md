# Subquadratic exact signed counting of apex(K2,t) on unrestricted sparse hosts

Let H_t have three roles A,B,C forming the two-edge path A–B–C and t independent right roles R_1,…,R_t, each joined to all three left roles. This is the apex of K2,t with B as apex; H_3 has six vertices and eleven edges. For each fixed t=3,…,9, count exact weighted homomorphisms or injective copies on any m-edge loopless structural host with independently signed ordered role-edge factors and arbitrary vertex masks/unaries in O(n+m^(F_t+ε)) exact arithmetic operations, for fixed ε>0. Every factor can vanish on a structurally live edge, without modifying inputs for scheduling. For bounded integer weights use a sufficiently large good prime-power ring and centered extraction as in the prior signed engines. The optional additive n is for explicitly listed isolated labels. There is no promise on host density, edges, rankings, or weights. Exponents:
```
t      3       4       5       6       7       8       9
F_t  1.829   1.881   1.916   1.942   1.962   1.977   1.991
```
The result does not improve arbitrary K5 counting or every graph of a given number of edges.

## Exact four-way partition

For a host vertex's original structural degree d(v), set cutoffs m^L at B, m^σ at A and C, and split ties deterministically (low at or below each cutoff). Order the disjoint branches by whether B is low, and if not by how many outer roles are low. For a fixed exact same tag there is no need to identify different host labels: homomorphisms may repeat at nonadjacent roles; injective counts are collected below.

### B low: pin the center

For each allowed B label b of degree g≤m^L, every other role is adjacent to B, hence clipped to one of its at most g structural neighbors. Fold its incident edge factors into all other vertex unaries, preserving roles and masks. For each R_j independently compute an A×C weighted matrix of sums over its clipped right role, via a g×g×g product. Multiply the t matrices entrywise, weight the A,C unaries and the fixed B unary, and sum. There is no A–C edge. Cost O(g^(9/4+ε)) using the standard modern square exponent. The sum of g over all b is at most 2m; this branch charges 1+(5/4)L. Processing g=0 is unnecessary since H_t is connected.

### B high and both endpoints low: distinct weighted tag streams

For every allowed low A label a, enumerate all ordered signatures S=(b,z_1,…,z_t) chosen from the appropriate structural neighbors of a, with b in the allowed high B role set, and z_j in its own role domain. Add u_A(a) f_AB(a,b) ∏_j f_{A R_j}(a,z_j) to a table indexed by S. Independently enumerate C signatures, using u_C(c) f_BC(b,c) ∏_j f_{C R_j}(c,z_j). After summing each side by tag, multiply the matching two side totals times
```
u_B(b) ∏_j (u_{R_j}(z_j) f_{B R_j}(b,z_j))
```
and sum over matching tags. The B-to-right factors are indispensable and are evaluated once at the final join. An A/C label pair is allowed to coincide here; there is no A–C edge. Zero numeric sums do not erase any structural phase or weight. The two side streams contain at most ∑_{low v} O(d(v)^{t+1})=O(m^(1+tσ)) records, processed by deterministic sorting or exact dictionaries with polylog overhead. There is no repeated combinatorial work after aggregating identical tags.

### B high and exactly one endpoint low: clip only the actual neighbors

Suppose A is the low endpoint fixed to a, with degree around m^ℓ, and C is high. The B and all right domains clip to structural neighbors of a of width m^ℓ. C is nonadjacent to A in H_t, so **do not clip its domain by a**: use all allowed high C labels, axis cap m^h where h=1−σ. Fold A's incident edge factors into the B and right unaries. Independently for each right role compute a B×C matrix of right moment sums in shape W(h,ℓ,ℓ), and multiply them, both B,C unaries, the BC edge factor, and the pinned A unary. This costs W per pin including construction and a final pair aggregation. At most O(m^(1−ℓ)) degree-ℓ labels are pinned. Since h≥σ≥ℓ in our ranges,
```
W(h,ℓ,ℓ)=h+ℓ+ℓ²/(4h)
```
by the modern rectangular bound, so total charge ≤1+h+σ²/(4h). The branch with C as low endpoint is identical with correct reversed orientation. This deliberately handles the unmatched nonneighbor domain and does not falsely apply the low-center g^ω count to an endpoint.

### All three left labels high: right-witness tripods and a dense rectangular back end

The allowed high A,C domains have size O(m^h), and high B domain O(m^b) where b=1−L. For each independent right role R_j, compute the exact weight moment
```
M_j(a,b,c)=Σ_z u_{R_j}(z) f_{A R_j}(a,z) f_{B R_j}(b,z) f_{C R_j}(c,z).
```
Classify z by its **total number of structural incidences in the three clipped left role domains**, with multiplicity for different roles. Sum of these degrees is O(m); the right-low condition is at most m^T. Right-low candidates enumerate all actual ordered triples of their three neighbor lists (not a generic Cartesian cube), in O(m^(1+2T)) time, and add exact products to the triple-index moment table. Right-high candidates number O(m^(1−T)). For them form the two input factors
```
X[(a,b),z]=u_{R_j}(z) f_{A R_j}(a,z) f_{B R_j}(b,z),
Y[z,c]    =f_{C R_j}(c,z)
```
and multiply, then add the right-low table. This rectangular cost is W(h+b,h,1−T), covering array assembly and output. Multiply the t independent moments for each ordered left triple, weight the left unaries and the AB and BC factors once, and sum. Final aggregation costs m^(2h+b), already included via the grouped output pair sum of W. Any numerical cancellations in a right moment are preserved; independent right roles may repeat witness labels for the homomorphism scalar.

## Rational budget and quotients

Use scale 10^4 and the exact tuple rows (t,σ,L,T,F):
```
[[3,2760,6625,4140,18290],[4,2190,7040,4380,18810],[5,1830,7310,4540,19160],
 [6,1560,7530,4680,19420],[7,1370,7680,4800,19620],[8,1220,7812,4830,19770],
 [9,1096,7916,4940,19910]]
```
The verifier checks every arithmetic branch by integer cross-products. For t=3, representative charges are 1.828125,1.828,≤1.751,1.828, and W(1.0615,.724,.586)≈1.828332793. Input traversals, exact dictionaries and dyadic degree processing contribute only polylogs. Rounding to a fixed finite fine grid of prescribed matrix dimension exponents, using continuity, is absorbed in ε. Primary modern W is [Amanov–van den Berg–Zuiddam Theorems 1.1,1.2](https://arxiv.org/html/2610.30054v1); also [Uznański](https://arxiv.org/html/2610.10494v1). Coefficients and signs are general for the chosen counting model.

Injectivity: because every left role is adjacent to every right role, a nonzero scalar cannot identify a left image with a right image. Within the left shore only A and C can coincide (B adjacent to both); within the right shore use ordinary partition-lattice Möbius inversion. Each quotient with a collapsed edge contributes zero. Combine parallel edge factors by pointwise products and multiply unaries at any merged role. The quotient still has cross adjacency all over its two shores and either the same left path or only A'=C tied and its adjacent B. Pad a tied-left quotient to three left roles by attaching a unique dummy at the missing outer role, joined to B and every right role, with all new weights 1. Pad back to t right roles when needed by adding unique dummy right labels joined to all allowed left labels. These are independent role-tagged dummy vertices in an auxiliary host, not extra available labels for original roles; arbitrary original role masks are preserved. Each added role has O(m) edges because original eligible labels are incident to structural edges and t is fixed. Thus every quotient is mapped back to the same matched counting engine at O(m) scale, with exact scalar identity. Standard automorphism division converts ordinary signed-free injective embeddings to unlabeled copies if desired.

### Primary comparison and exact control

The generic decomposition baseline is [Finding and Counting Patterns in Sparse Graphs, STACS 2023 / JCSS](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2023.40). The pattern bags A,B,C,R_j form a matched tree decomposition of width 3: each bag has the perfect matching AB and CR_j and their overlap is A,B,C. Thus the primary matched-bag homomorphism framework already gives an Õ(m²) baseline, not merely its broader eleven-edge Õ(m³) theorem. There is also an explicit same-model weighted lift of that m² comparison: enumerate bag assignments via its two actual matching edges, accumulate the signed right moment on A,B,C, and combine fixed-many moment dictionaries and shore weights. In fact our 1.829 bound is a stronger unconditional two-shore signed algorithm for H_3. This is a proven strict comparison to the transparent m² baseline, not a claim no specialized prior anywhere improves it. The general exact motif lower-bound/detection literature and K5-specific publications do not by themselves yield this weighted exponent.

Native Node differential control checks 224 signed fixtures, 739 low and 1,089 high live right-witness instances, 14,567 low-low tag contributions, 5,825 high left triples, 24,598 live zero tuples, and 36 injective partition identities. The control uses literal scalar contractions and exact rational test routines, not timed fast multiplication.
