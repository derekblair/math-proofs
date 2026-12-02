# Bordered median allocation and a conditional score partition for diameter five

Fix a designated central edge c→d, with every other vertex at distance at most two from its closer endpoint. An arm is a neighbor of its endpoint other than the opposite center, with at least one original leaf attached to it. Original leaves can also attach directly to the centers. Let A be the number of arms entering their centers, B the number leaving, and q=A+B. Either group can be empty.

**Established scope.** The Sumner bound 2n−2 holds if each sign present on a crossing original leaf has an aligned original leaf of the same sign. It also holds for the fully crossed bare-center family when only one core-arm direction occurs. The arbitrary two-direction fully crossed case below contains a conditional degree-partition result, not a full embedding theorem.

Here a leaf sign is incoming or outgoing relative to its parent. It is aligned if its parent is a center, or if its incoming/outgoing sign agrees with whether its parent arm enters/leaves its center. Otherwise it is crossing. The scope includes arbitrary degrees, distributions of arms between c,d, and positive bundle sizes. It is not the full diameter-five class.

## 1. The aligned-leaf theorem

Write I,O for the numbers of incoming and outgoing leaves. Take a maximum-forward order. Its interval-endpoint feedback follows by moving an endpoint across the interval. Reserve 2I left seats, a middle of 2q+2 positions, and 2O right seats. This totals 2n−2. Seat c,d at consecutive middle positions p=2A and p+1, whose arc must go forward.

For every 1≤t≤A, both centers have at least t predecessors among the last 2t positions of the middle's left block: for d use its feedback with the additional earlier center c, then subtract the occupied c. Dually both have at least t successors in the first 2t positions of the right-middle block, for 1≤t≤B. Thus we can seat all arm roles by assigning each at chronological rank t within the respective nested 2t slot range, respecting its specific incident center arc and excluding the t−1 previous images. **Choose crossing roles first**, independently on each side; do not swap roles between different centers after seating. The sorted actual left positions l_i and right positions r_j satisfy

    l_i >= 2i−2,       r_j <= 2A+1+2j     (i,j start at 1).

Use disjoint leaf pools: left wing plus unused left-middle positions for incoming; right wing plus unused right-middle positions for outgoing. Aligned jobs each have the full side's leaf count as an available pool. Indeed for a left arm feedback earlier gives at least I+ceil(l_i/2), and discarding the i−1 occupied arms leaves I. For a right arm feedback later gives O+ceil((2q+1−r_j)/2), and discarding B−j occupied arms leaves O. At each center the same statement follows from feedback in its side interval (subtract the other center if it occurs).

For a left crossing role at actual position l, full later feedback, excluding all positions from l+1 through d and the B occupied right anchors, gives at least

    O + ceil((2q+1−l)/2) − (2A+1−l) − B
      = O−A+floor(l/2).

At chronological crossing rank t, l≥2A−2t, so this is at least O−t. For a right crossing role at position r, full earlier feedback, excluding all positions starting with c up to r−1 and the A left anchors, gives at least

    I + ceil(r/2) − (r−2A) − A = I+A−floor(r/2).

At chronological crossing rank t, r≤2A+1+2t, so this is at least I−t. For each sign separately, schedule crossing leaf jobs in reverse chronological rank, and then aligned jobs. At rank t, at least t−1 other crossing leaves still follow, and one aligned leaf also follows by hypothesis, so cumulative demand through the crossing job is at most the sign total minus t. Every aligned job can then use the full side guarantee. If a sign has no crossings it requires no aligned reserve.

The earlier [diameter-four theorem](../sumner-radius-two/PROOF.md) is used below for small center-and-root skeletons.

## 2. Fully crossed; the one-direction theorem and two-direction reduction

Both centers bare. Entering arms are sources with positive outgoing leaf sizes y_1≥...≥y_A; leaving arms are sinks with positive incoming sizes x_1≥...≥x_B. Write Y=sum y_i, X=sum x_i. Then n=X+Y+q+2, host order M=2(X+Y+q+1), and total semidegree D=M−1. Each arm remains attached to its designated center.

A monochromatic star with k>0 leaves embeds in 2k seats by averaging. Accordingly the decreasing source-star queue needs

    P_Y = max_j(2y_j + sum_{i<j}(y_i+1)) = Y+u,

with P_Y=u=0 if A=0. Define P_X=X+v dually. We have A≤u≤Y, B≤v≤X, and when A>0, u≤y_1+A−1; similarly for v. The first ratios use k+1≤2k, and the expression for u is max_j(y_j+j−1−sum_{i>j} y_i). If both desired centers each have at least P_Y+1 predecessors, all source stars can be packed greedily in their respective center neighborhoods: for each step subtract the other center and all previously placed stars. The analogous single-sign outgoing statement also holds.

**Only one direction.** Suppose A=0 without loss of generality. If two vertices have outdegree ≥P_X+1, their edge can serve as the center edge and the outgoing queue works. Otherwise at most one host vertex is high-out. Let L be the vertices of outdegree at most P_X. Anchor the largest sink at a maximum-indegree vertex a*. Its predecessor set S has at least n−1=X+B+1 seats; intersecting with L leaves at least X+B≥2B. The two centers and the other B−1 sink-arm roots form a tree of diameter at most three with B+1 vertices, so by the diameter-four theorem it embeds in S∩L. Both centers point to a*, satisfying its designated arc. Every other sink has indegree ≥D−P_X. After excluding B+1 other core seats, it has at least X+B−v≥X−x_1 exterior predecessors. Allocate all other sink leaves first; a* has at least n−1−(B+1)=X exterior predecessors, so its last job fits. Reverse for B=0. If both vanish only the central arc is needed.

**Two directions, conditional reduction.** For A,B>0, call a host vertex good if its indegree ≥P_Y+1 and its outdegree ≥P_X+1. The following arguments assume that **at most one host vertex is good**; this is not inferred from avoidance. Then all remaining vertices split disjointly into L={outdegree≤P_X} and H={indegree≤P_Y}. They are disjoint because P_X+P_Y≤2(X+Y)<D. With l=|L| and h=|H|, induced averaging gives l≤2P_X+1, h≤2P_Y+1, hence

    l >= 2X+2q−2u,     h >= 2Y+2q−2v.

Every H vertex has outdegree ≥D−P_Y, and every L vertex has indegree ≥D−P_X.

*Moderate case.* Assume u≤X+A−1 and v≤Y+B−1. Then l≥2B+2,h≥2A+2, and the relevant degree of every H source and L sink is at least n−1. Either h≥P_X+A or l≥P_Y+B, since if neither held then l+h≤X+Y+u+v+q−2<M−1. In the first case embed the two centers and all B sink-root skeleton in L by the diameter-four theorem; this skeleton has B+2 vertices and diameter at most three. Each center has at least h−P_X≥A predecessors in H, so all source roots can be placed greedily in H. In the second case embed the two centers plus source skeleton in H and reverse this selection. All roots now have at least X+Y exterior sign-compatible seats (exclude q+1 other core vertices). Greedy places all original leaves without needing disjoint original in/out pools.

*Nonfirst extreme.* Suppose u≥X+A and a maximizing source queue index j is ≥2, or the dual. Then y_j≥X+A−j+1, and Y≥j(X+A−j+1)≥2X+2A−2 (the last difference is (j−2)(X+A−j−1)≥0). Therefore h≥2Y+2q−2X≥P_X+A, for A≥2. Choose a maximum-outdegree vertex s for the largest source and let S=N⁺(s), so |S|≥n−1. This vertex could be the exceptional good vertex; membership in H is not required. If |L∩S|≥2B+2, embed centers and B sink-root skeleton there. Each center has at least h−1−P_X≥A−1 predecessors in H minus {s}; together with s this seats all source roots. Every chosen L sink has indegree ≥D−P_X, at least X+q+1, so all X sink leaves go first. (Use v≤X and the above large Y.)
If |L∩S|≤2B+1, then

    |H∩S| >= |S|−(2B+1)−1 >= X+Y+A−B−1 >= 2A.

Embed centers+the other A−1 source-root skeleton on 2A such seats, and assign s as the largest source. Each center in H has outdegree ≥2X+Y+2q+1−u≥P_X+A+1, so we can pack all sink stars in their respective prescribed successors using the joint queue, after excluding the A source roots and the other center. This is disjoint from the already placed source roots. In either branch, after the X sink leaves and q+1 other core vertices, each H source has at least X+Y+q−u≥Y−y_1 exterior successors. Seat their outgoing leaves first, then use s with outdegree≥n−1 for its last y_1 leaves.

Thus this is a provable host-side reduction when the good score class has size ≤1; first-index extremes, and the good-pair allocation issue below, are not silently removed.

## 3. Explicit gap in a naive two-center pivot

Two vertices meeting both aggregate thresholds, P_Y+1 and P_X+1, do **not** by themselves provide a joint embedding through their edge. Let A=B=1, y_1=x_1=3, with the source tied to c and sink tied to d, and target center arc c→d. The host order is 18 and P_X=P_Y=6. Arrange a set Z of seven vertices with d→Z→c and a set W of nine with c→W→d; arcs within or between Z,W are arbitrary. Then c and d each meet both threshold seven requirements. But the entire source star would have to be placed inside Z=N⁻(c), and the sink star would likewise have to lie in Z=N⁺(d). Their eight vertices cannot be disjoint in seven seats. This is an obstruction to **this pivot**, not a counterexample to embedding the tree somewhere in the host. It invalidates any unconditional inference from nonembedding to at most one good vertex. A joint separation or other allocation argument is required before using the conditional score classes as a full proof.

## Baseline and scope

[Reid–Wormald](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/) covers directed spines and diameter-at-most-four caterpillars, not this general two-center presentation. [Kühn–Mycroft–Osthus](https://arxiv.org/pdf/1010.4430) Lemma 6.5 is related two-vertex Δ-core work under a large-order parameter hierarchy; the Δ-core is defined by edge weights and need not be this designated central edge. Their global theorem proves all sufficiently large n. A focused literature check found no directly corresponding all-order proof for the full diameter-five class. No priority, full-diameter-five, or Lean claim is made.
