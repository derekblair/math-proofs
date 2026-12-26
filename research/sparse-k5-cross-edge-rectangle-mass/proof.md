# Cross-edge incidence batching for exact sparse K5 with one rectangle-partitioned factor

In a five-partite structural graph with m edges, count a labeled K5 with independently signed integer weights on nine role-edge tables and arbitrary unary factors on all five roles. The remaining prescribed ordered A–B edge table is Boolean. Assume it is given as a disjoint partition of its ones into all-one rectangles, listed as two label lists per nonempty rectangle. Each A label occurs in at most polylog(m) left lists, and each B label at most polylog(m) right lists. Assume the partition can be constructed from input in O((n+m)polylog(n+m)), or that the partition is supplied. The list representation here is certificates of exact disjointness, not an unchecked arbitrary sum of rectangles. We prove O(n+m^(1.8076+ε)) exact arithmetic operations for each ε>0. The additive n term is needed for explicitly listed isolated labels; after discarding them the dimension-based polylogs are in m. The result is strict subquadratic over all sparsities in this structured model. It includes every fixed-dimensional orthogonal range incidence on the designated factor, even when the designated matrix itself has full rank and the other nine support graphs are arbitrary. No new bound for general unrestricted K5 is asserted.

All absent structural edges are arithmetic zeros; present edges may also be zero. The designated edge is identically one on its structural support. We use adjacency lists plus exact structural dictionary lookup; building a dense table globally is not part of the sparse algorithm. The other edge factors preserve ordered role indexing. The target for an ordinary five-partite graph is the ordinary number of K5s: each clique occupies all five roles uniquely. To calculate bounded integer results, use the same exact good-modulus arithmetic circuits and centered reconstruction as the pinned weighted sparse engine (O(log m)-bit inputs); numerical zeros or cancellation never control structural scheduling.

## The rectangle promise includes orthogonal range incidences

Give B several total orders, a fixed number d independent of n. Each a in A specifies one interval in each order, and its adjacency to b is exactly satisfaction of all the intervals. Use the full dyadic position tree of each order, zero padding unused positions. An interval has a disjoint decomposition into its maximal fully contained dyadic nodes, at most two at each depth: a maximal nonroot node's adjacent sibling is not fully contained, so it must be first or last among fully contained nodes at that depth. Each a selects the product of its d node lists; for each node tuple gather a left list of rows selecting it, and the right list of all column labels simultaneously in the d nodes. This yields disjoint rectangles: for one a, each b satisfying all intervals belongs to exactly one product of its canonical coordinate nodes.

At a fixed depth vector, each a occurs in at most 2^d left lists and each b occurs in at most one right list (the depth-vector cells partition the columns). There are O(log^d n) depth vectors. Thus the individual occurrence bound holds for both sides. Generate left incidences directly; for right incidences scan the columns at each depth vector and hash or sort the node tuple. Do not enumerate empty node tuples. This costs O(n polylog n) for fixed d. Removing arbitrary A/B labels preserves the rectangle promise by intersecting each rectangle's two lists, or the order promise by taking induced orders. To specialize to a local neighbor subset without scanning the full input, store the reverse rectangle memberships per label; collect only the selected labels and their memberships in O(g polylog m) work when the subset has g surviving labels. Orthogonal ranks and induced interval endpoint binary searches also give that charge. Fully ranked Boolean matrices can satisfy the promise, for example lower triangular prefix row supports in one order.

## General mass split and exact box cost

Suppose both designated domains have O(M^a) labels, where M is a size parameter. Choose a small-side cutoff M^s. Expand each rectangle with a side of size at most M^s into actual designated ordered pairs; discard an empty rectangle. By summing the opposite side occurrence mass, the combined list has O(M^(a+s) polylog M) pairs, and these pairs are globally disjoint. The remaining rectangles each have both sides above M^s, so there are O(M^(a−s) polylog M) of them. In a dyadic size bucket where one side has about M^t labels, there are in addition at most O(M^(a−t) polylog M) boxes by incidence mass. Both left and right membership totals are O(M^a polylog M). Existing factors outside the designated pair can be looked up exactly wherever needed.

For one unexpanded rectangle A'×B', the designated factor is the constant one. With the three other roles C,D,E, compute the two independent sums
```
P_A(c,d,e)=Σ_{a∈A'} u_A(a) f_AC(a,c) f_AD(a,d) f_AE(a,e)
P_B(c,d,e)=Σ_{b∈B'} u_B(b) f_BC(b,c) f_BD(b,d) f_BE(b,e).
```
Multiply these by one another and the six factors on the triple C,D,E, and sum. If those three domains each have O(M^b) labels and a twin domain has size O(M^t), assemble the input indexed by ((c,d),a) as u_A(a)f_AC(a,c)f_AD(a,d), and that indexed by (a,e) as f_AE(a,e). The product shape is W(2b,b,t), including all input construction and final triple output. For t≤2b/3 it is 3b. For 2b/3≤t≤2b its formula is (3t+2b)²/(8t). In the second range, W+a−t has derivative 1/8−b²/(2t²)≤0. If the cap a≤2b, total coarse exponent after independent side-size aggregation is thus ≤max(3b+a−s,a+7b/3). The first bound uses the total retained box count, the second uses the bucket incidence count. The two twins may have different domain sizes; sum their costs separately. Logs and rounding to a fine fixed grid of rectangle shapes are absorbed in ε.

### New core algorithm: budget cross-edge occurrences instead of writing every triple table

The two-twin oracle above remains useful on a small set of rectangles. For every retained coarse rectangle R=A'_R×B'_R, define two structural axes:
```
X_R = { (a,c) : a∈A'_R, c∈C, AC(a,c) is a live structural edge },
Y_R = { (b,d) : b∈B'_R, d∈D, BD(b,d) is a live structural edge }.
```
Include structurally present numerical zeros. Iterate over the actual AC and BD edge lists once, appending each edge to precisely the retained rectangles of its A or B endpoint, via its preprocessed reverse label memberships. The occurrence promise makes total list sizes Σ_R |X_R| + Σ_R |Y_R| at most O(m polylog m), and computes both sizes and contents within the same charge. An empty axis contributes nothing and may be dropped.

Fix a threshold m^z. If both axes are at most this size, group roles as (A,C),(B,D),E. Those groups are indexed by X_R,Y_R and the E labels. For x=(a,c), y=(b,d), and e∈E, the scalar contribution in this rectangle is
```
Σ_{x,y,e}  L[x,y] P[x,e] Q[y,e]
L[x,y] = u_A(a)u_C(c) f_AC(a,c) · u_B(b)u_D(d)f_BD(b,d)
         · f_AD(a,d)f_BC(b,c)f_CD(c,d)
P[x,e] = u_E(e) f_AE(a,e) f_CE(c,e)
Q[y,e] = f_BE(b,e) f_DE(d,e).
```
The factor f_AB is identically one throughout the rectangle and has no numerical data omitted. All nine other pair factors and all five unaries appear exactly once, even where the structural support allows cancellations. Construct the three factor arrays by exact table lookups; their dimensions and final dot are dominated by the rectangular product W(z,z,b). Each live tuple in the rectangle contributes once; missing AC/BD pairs cannot contribute. The total number of coarse rectangles remains O(m^(a−s)polylog m), so this case costs exponent a−s+W(z,z,b).

If either axis exceeds m^z, total cross-edge occurrence mass gives at most O(m^(1−z)polylog m) such rectangles. Count them by the previous two-twin method. In a size class for either twin, the box count simultaneously has exponent ≤1−z and ≤a−t. For t≤2b/3 the per-box charge is 3b, leading to total ≤3b+1−z. For 2b/3≤t≤a≤2b use the earlier decreasing W(2b,b,t)+a−t calculation, giving ≤a+7b/3. The aggregate heavy case is therefore max(3b+1−z,a+7b/3). No regularity of numerical weights or assumed independence between the two packed axes is used. The light and heavy masks, and their choice of algorithms, depend only on structural edge counts in the clipped core. This extra incidence argument is only for this coarse case; the local K4 bounds and small-rectangle residual accounting need not change.

For the expanded residual, group the actual ordered AB pair list on one axis, two of C,D,E on a second pair axis, and the remaining role on a singleton axis. Each of the fifteen factors is either internal or between exactly two groups. Build the three group arrays, including all tags and weights, take a single matrix product and evaluate the final dot, costing W(a+s,2b,b); setup is at most the pair dimension sums. The other two independent roles may additionally be grouped on their actual supported structural edge (when useful), but this saving is not needed for the stated exponent.

For a dense instance with all five domains at most n, take M=n,a=b=1,s=.489. The coarse charge ≤max(4−s,10/3), and the residual W(2,1+s,1) ≤3.511. In particular the same dense theorem applies for every fixed d with this exponent, with all nine other weights independent and signed.

## Range-preserving local K4

If a K4 subinstance has the same designated AB promise and its four domains have at most g labels, instead use M=g,a=1,s=.411. In a coarse rectangle there are two common roles C,D, so each twin contribution is a rectangular product W(1,1,t), with t its size exponent. The formula is 2 up to t=.5 and 1+t+1/(4t) otherwise. The small-t coarse charge is ≤3−s, and at t≥.5 the side-size incidence sum gives W+1−t≤2.5. The residual uses its explicit AB pair axis and two singleton axes W(1+s,1,1)≤2.589. Thus the local exact signed K4 costs O(g^(2.589+ε) polylog m), including remapping the original rectangle lists to the four clipped neighbor domains by scanning only their labels and occurrence lists. No bounded-neighborhood assumption on the other factors is made.

## Asymmetric sparse peeling

Maintain current structural degrees and remove a vertex when it is eligible for its role's threshold, in any fixed tie order. A/B have threshold m^(1−a), other roles threshold m^(1−b). On deleting v of current degree g, count the contribution where that role is v using the remaining four role-neighbor sets. Each incident factor is folded once into its neighbor's unary factor, and v's unary is applied once. This counts exactly assignments whose first deleted image is v; the core counts the rest. The sum of degrees over removals is at most m, because an edge disappears at its first endpoint removal, and the graph can be peeled with O(n+m) bookkeeping.

For A/B deletion the local K4 may lose the designated promise. Its ordinary signed grouped algorithm costs O(g^(25/8+ε)), since W(2,1,1)=25/8. Its total exponent is 1+(17/8)(1−a). If C, D, or E is deleted the promise survives on A/B: current degree clipping intersects the original rectangle lists with the two respective neighbor sets. Use the promised local K4 above, giving total exponent 1+1.589(1−b). Pinning one of C,D,E folds incident edge factors into unary weights on A and B but does not change the Boolean AB factor. Support-based filtering does not discard present zero-weight edges before the proof's branch count.

All survivors in each A/B role have degree greater than m^(1−a), hence O(m^a) labels; likewise each other role has O(m^b). Their core scalar is computed as above with M=m. Use (a,b,s,z)=(.6200,.4918,.1995,.6680), so a≤2b. The exponent charges are
```
A/B peel        1.8075000
C/D/E peel      1.8075298
light coarse    a−s+W(z,z,b)   <1.807133
heavy coarse    max(3b+1−z,a+7b/3) =1.8074
core residual   W(.8195,.9836,.4918) <1.807208
axis and input list setup O(m polylog m)
```
All are below 1.8076. Exact BigInt cross-products check every matched branch and the unchanged local K4 bound. Sorting live vertices and dictionaries adds polylogs only on m accounts; reading explicitly listed isolated labels is O(n). For an arithmetic circuit model ε accounts for fixed-shape field/ring multiplication instantiation and rational rounding; no claim about realized timings.

## Primary comparator and replay

[Dalirrooyfard–Mathialagan–Vassilevska Williams–Xu, Example 3.4](https://arxiv.org/html/2307.15871v2) uses the standard two-pair-plus-single grouping and low-degree/sparse framework for detection; replacing Boolean products with independent exact signed factors gives the straightforward weighted counting version of that grouping. [Amanov–van den Berg–Zuiddam, Theorem 1.2](https://arxiv.org/html/2610.30054v1), also [Uznański, Sections 5–6](https://arxiv.org/html/2610.10494v1), supplies W. The matched prior for this exact promised factor class is the 1.8217+ε common-neighbor/box-peeling algorithm; this proof modifies only its coarse core grouping by reusing structural cross-edge incidences. The pinned unrestricted signed comparison is #260 exponent 2.001109+ε, not a claim of the strongest unconditional published literature exponent. [Williams–Zamir §6](https://arxiv.org/html/2611.09764v1#S6) mentions progress on finding a 5-clique, not a directly published matched weighted exact K5 exponent. This work is a strict structured-case bound relative to the general engine, not a priority claim; interval-graph clique algorithms do not cover nine independently arbitrary other factors.

The native Node control verifies full multirank box partitions, residuals, separately grouped signed light contractions with independent structural AC/BD masks and live arithmetic zeros, and the exact edge occurrence mass bounds. It compares the combined light + heavy + residual result with literal direct K5 on 405 cases. It additionally checks the preserved local K4 and 144 exact first-deleted + core comparisons. The exact arithmetic budget is separate from finite signed equality tests. No fast multiplication wall-clock promise.
