# Exact signed sparse K5 with a locally listed rank-one rectangle term and arbitrary sparse edits

The host has five roles A,B,C,D,E and a loopless structural support envelope with m edges, including the pairwise support lists. The nine non-designated role factors and all vertex masks/unaries are arbitrary independent signed weights. Suppose the designated factor, on ordered AB pairs, is supplied in the form
```
F_AB(a,b) = Σ_R 1[a∈A_R]1[b∈B_R] u_R(a)v_R(b) + E(a,b).
```
The rectangles need not be disjoint, rank-one weights may be signed, and numerical cancellations are allowed. Each A or B label participates in at most polylog(m) rectangle lists. Every listed rectangle pair and every listed correction pair belongs to the structural support envelope whose size m is charged. The sparse correction E is entirely arbitrary signed data with at most m^μ supported ordered entries; corrections can add, delete, or change the base values. Define O(n) to cover explicitly supplied isolated vertices; all other incidences/dictionaries can work on O(m) live labels. If a canceled term lives outside a smaller final graph, use the envelope m, not that smaller final graph, in the result. This caveat is essential.

For μ≤.746, exact signed K5 counts cost O(n+m^(1.8076+ε)), matching #277's exponent on a strictly broader class. More generally, μ≤.998 still gives strict subquadratic worst-case arithmetic, with the tradeoffs below. Arithmetic is exact with the same field/odd good-modulus backend as #277; for signed bounded integers the explicit component weights and their polylog sums remain O(log m)-bit, allowing exact centered reconstruction. There is no assumption about the other nine factors and no general K5 claim.

## Rank-one sum and support audit

The exact weighted K5 scalar is linear in exactly this one designated factor:
```
Σ_α [Π unaries and other nine pair factors] · F_AB(α_A,α_B).
```
Thus calculate the weighted rectangle-sum branch and independent correction branch once each and add. One need not convert the overlapping family into a disjoint partition, nor enumerate global tuples per rectangle. In the #277 rank-one branch put u_R(a),v_R(b) into the A/B unaries for the rectangle-local weighted contraction, consuming each exactly once. Earlier clipping intersects a label list and does not increase occurrences. Weighted pair supports of each rectangle are structurally permitted even if the numeric factor is zero.

Check specifically the three accounts in the pinned #277 exact rectangle engine (archive source SHA256 ba7db37749bcfdc763767e7b14342f0be52cde1b8ca74c40d431413f621188e0). First, each small rectangle's actual listed ordered pairs are enumerated with its weight product; aggregate equal ordered pairs by addition, or leave duplicate tagged incidences on the axis. Their total occurrence mass counts repeats and is still m^(a+s) times polylogs. Second, the number of retained coarse rectangles and restricted AC/BD edge occurrence mass bounds depend only on per-label membership, not on disjointness. Include the two signed unary multipliers in the light-axis contraction and heavy two-twin contraction once each. Third, after peeling a non-AB vertex, the same independently clipped weighted rank-one sums can be evaluated by the local K4 engine; the clipped correction is not required anywhere in this branch. Peeling a designated endpoint simply folds the explicit exact base table entry into its neighbor unary, evaluated by intersecting two polylog-length lists or using checked sparse table lookup. Consequently the exact existing (a,b,s,z)=(.6200,.4918,.1995,.6680) budget is unchanged. Multiple-hits linear additivity replaces the disjoint partition, and numerical cancellations never control structural schedule.

One can verify the support condition without expanding large rectangles. Count total multiplicities of listed rectangle pairs by Σ_R|A_R||B_R|, using exact nonnegative integer sizes. Scan the actual AB envelope list, intersect each endpoint's polylog occurrence lists, and sum those shared membership counts. Equality of the nonnegative totals is equivalent to every listed pair being in the envelope. Also look up every sparse correction pair. If a final numeric designated table is independently provided, optionally check the represented sum on each envelope entry by the same intersection. All such auditing costs O((n+m)polylog(m+2)).

## Arbitrary sparse designated correction

Use the other nine factors as given and only the actual correction AB axis, with structural set contained in the m-edge envelope. At threshold m^L, partition assignments by the first tagged role whose image is low structural degree, or all high. Equivalently, this simple correction bound can use only designated singleton E as pin/external selector; the five-role first-low version makes every clipped domain explicit, and is verified in the control. For a low role pin v of degree g≤m^L, all four other roles are adjacent to it in the K5 pattern, so all surviving domains have size at most g. Fold in its incident weights, enforcing earlier high masks, and count exact signed K4 on those clipped domains. A (2+1+1) grouping uses W(2,1,1)=25/8 in g. Repeat for the constant five roles; Σ_v d(v)≤2m, so the low charge is 1+(17/8)L. This uses no low-occurrence or other promise on the correction.

In the all-high case choose groups (A,B),(C,D),E. The first axis is the actual supported ordered correction list of size at most m^μ, the second is the actual structural ordered CD edge list of size at most m, and the high singleton has O(m^(1−L)) labels by incidence mass. Each of the ten edge factors and five unaries lies internally or between two groups; form the three grouped factors and evaluate the product/dot in W(1,μ,1−L), including explicit array construction. This correctly treats signed corrections, and neither moment independence nor arbitrary copies of AB support are assumed. Even if C and D are high, using the structural CD axis is essential here rather than their padded Cartesian m^(2−2L) array. Hence the sparse component charge is
```
G(μ,L)=max{1+(17/8)L, W(1,μ,1−L)}.
```
Combine with the 1.8076 rectangle charge and absorb polylogs into ε. The following exact scale-10^4 schedules have μ≥1−L in all rows, so both explicit W branches have the stated shape:
```
 μ      L       total bound
 .746   .3800   1.8076
 .900   .4300   1.9164
 .950   .4500   1.9572
 .990   .4660   1.9925
 .998   .4705   1.9999
```
Exact integer cross products check all rows. Use monotonicity for smaller μ; strict at .998 is only the stated threshold, and no extrapolation of this numerical table to μ→1 is made.

## Strict broader Boolean supports, deterministic example

For integer k≥2, let A consist of the k³ distinct lines y=ax+b with a∈{1,…,k}, b∈{1,…,k²}. Let B be the 2k³ integer lattice points {1,…,k}×{1,…,2k²}. Use equality incidences as the Boolean designated factor. Each line contains exactly k of these points, so there are k⁴ edges, and no distinct pair of lines contains two common points. Hence every all-one rectangle is a star: one side has at most one vertex. Its endpoint-list mass is at least the number of its edges. Every rectangle cover (even overlapping) or partition therefore has total mass Ω(k⁴). A polylog per-label cover would have total O(k³ polylog m), impossible as k grows. Complete all other role pairs on Θ(k³)-size domains, to give m=Θ(k⁶). The designated factor can be supplied entirely as the arbitrary correction k⁴=Θ(m^(2/3))≤m^.746 for large k. Thus even Boolean instances can require this genuine extension; changing from Boolean to signed alone is not the separation.

## Matched and primary comparison

The exact same-model restricted comparator is #277's 1.8076 bound for one Boolean disjoint locally listed factor; the unrestricted comparison on this input class is the pinned signed #260 2.001109 engine. The general low-vertex / two-edge-plus-single contraction originates in the modern [Dalirrooyfard–Mathialagan–Vassilevska Williams–Xu Example 3.4](https://arxiv.org/html/2307.15871v2) for detection; the weighted analogue here uses the actual correction and ordinary signed ring sums. The shape bound is [Amanov–van den Berg–Zuiddam Theorem 1.2](https://arxiv.org/html/2610.30054v1) with the 9/4 frontier and [Uznański](https://arxiv.org/html/2610.10494v1). [Williams–Zamir §6](https://arxiv.org/html/2611.09764v1#S6) discusses finding a five-clique, not a directly published matching exact signed sparse theorem. Low-rank linearity and the ordinary grouping are not individually novel; the claim is the explicit retained exact exponent under this edit/correction promise, with deterministic separation and matched finite controls.

Native Node exact control uses overlapping signed rank-one terms, actual structural zero cancellations, sparse positive/negative corrections, independently random signed other factors, and both first-low and structural grouped high correction cases. It checks the support-mass certificate, combines the rectangle and correction branches, and compares against direct exact scalar evaluation. Separate BigInt verifies all arithmetic caps; no fast matrix multiplication timing claim.
