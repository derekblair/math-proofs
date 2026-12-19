# Near-extremal C4-free graphs at every fixed deficient order

Fix integers r≥2 and B≥0. For all sufficiently large even q, every C4-free graph G on q²+q+1−r vertices with at least M−rq−B edges, where M=q(q+1)²/2, is a spanning subgraph of an orthogonal polarity graph of a projective plane of order q with exactly r points removed. The edge lower bound alone supplies the recognition hypothesis. The cutoff may depend on r and B.

In particular, whenever a plane of order q has an orthogonal polarity, the extremal number is exactly the maximum edge count of an r-point restriction among all orthogonal polarity graphs of order q, and every extremizer is an entire maximizing restriction. This follows since deleting r absolute points in that orthogonal graph gives M−rq, while the theorem embeds every extremizer back into a polarity graph. This is a geometric reduction for general fixed r, not a formula for the finite geometry optimization at every r.

At r=3 and r=4 this gives exact M−rq+(r−2) for all sufficiently large powers of two. More generally the same number is an upper bound for all sufficiently large even q. Each graph attaining it is an entire restriction of an orthogonal polarity graph with its nucleus and any r−1 absolute points deleted. Conversely these restrictions all attain the count. This classifies three-point equality (left open in the preceding result) and closes the remaining two edges at four-point deletion.

## Degree control and bounded-deletion recognition

Write z_v=q+1−d(v), Δ=Σz, W={z=0}, L={z>0}, R={z<0}, P=Σ_R(−z_v), p=|R|, σ=Δ+P−|L|, a_v=Σ_{u∼v}z_u and r_v=|N(v)∩L|. The [unrestricted fixed-offset estimates](../erdos552-unrestricted-fixed-offset-extremal/PROOF.md) at u=r−1 imply Δ=(r+1)q+c for bounded c, P=O_{r,B}(1), and minimum degree q−O_{r,B}(√q). Here and below all constants may depend on r,B. The zero-common-neighbor graph D on distinct pairs has row degree qz_v+a_v−r. Exactly |W|=q²−rq+1−r−c+σ−P−p.

A bounded vertex deletion S that leaves q²−(r+|S|−1)q−O(1) full vertices suffices. [Sun B.3](https://hexagonmath.org/pdf/2611.00176v1) recognizes the remaining graph within a polarity graph with s=r+|S| omitted points, at threshold q²−(s−1)q+1−s+binom(s,2)−t for bounded t. In this representation the chosen full vertices form a clean set C; [Sun B.2](https://hexagonmath.org/pdf/2611.00176v1) bounds the number of points outside C on each polar line by a constant. The [bounded reinstatement in the two-point proof](../erdos552-exact-two-point-deletion/PROOF.md) applies uniformly: a removed vertex has q−O(√q) old neighbors, whose lines meet pairwise outside C. By the bounded pencil lemma the lines are concurrent. An old center already has q−O(1) neighbor lines with indices in C; their overlap with the removed vertex's list is at most |R|, since an old full neighbor of a removed vertex was originally surplus. Thus the center is omitted. Distinct removed vertices cannot have the same center, since their neighborhoods share at most one point. The old host has at most M−sq+binom(s,2) edges, while G−S has at least M−sq−O(1), so only O(1) old host edges are missing. If restored vertices are joined in G but not in the polarity graph, the polar-line bijection from Sun's reinstatement yields q−O(√q) distinct nonloop old edges between their respective old neighbor sets. All would have to be missing to prevent C4. Thus every edge is respected. Only finitely many bounded pairs s,t are used.

If v∈R has H=−z_v>0, then a_v≥qH+r, and a_v≤r_v+σ. Therefore d_W(v)≤σ+2−r−(H−1)(q−1)≤σ. With S={v}, the surviving full set is already large enough. This gives the embedding, which in fact excludes the presence of surplus vertices. Assume from now on R is empty.

## Compress the helper set, not its estimate

Let T=q−σ. We have |W|=q²−(r−1)q−T+O(1). If T is bounded above, take S empty. Otherwise apply the local proof in [fixed deletion recognition](../erdos552-fixed-deletion-recognition/PROOF.md), keeping the full bounded-c term instead of imposing a sign on it. In detail, with η=Σ_W(a_v−r−1), χ=Σ_L z_v(z_v−1), Ω=Σ_L z_v r_v, the exact identity is
```
η+χ+Ω=(c+r(r+1))q+(r+1)(c+r−1−σ).
```
The full-vertex neighborhood matching guarantees η≥0. Each of η, Ω is O(q), since all three terms are nonnegative and σ≥0.

A tight full vertex has a_v=r+1, hence a unique zero-codegree partner that is adjacent to it. Among tight fulls, a mutual pair is its endpoint's only tight full adjacency by the three-walk commutator and C4-freeness. Thus there are O(1) mutually partnered tight vertices: each has q−O(1) nontight full neighbors in a layer of size O(q), and the neighborhoods have pairwise intersections of size at most one. The remaining full/full partner incidences use nontight full vertices of total D-degree at most 2η. For Z the tight full vertices partnered in L, this gives |W∖Z|=O(q) and Σ_{v∉Z} r_v=O(q). Write X for the image of Z under its partner map. Every vertex in Z neighbors only its own partner in X, again by the commutator and C4-freeness. As each member of X has at most q preimages, |X|≥q−O(1), and at least T−O(1) members of X are unit-deficit.

For T above a sufficiently large constant, choose a unit-deficit x∈X with helper set H=N(x)∖Z of size e≤Cq/T, for a fixed positive constant C, by averaging the total O(q) exceptional incidences. For v in H set b_v=r_v−1+z_v−1_{v∈W}. The exact local row and coverage computation in the fixed-deletion proof gives Σ_{v∈H} b_v≥|X|+r−1−2e≥q−O(1)−2e. To recall it: the q−e neighbors of x in Z are zero-codegree partners of x and have no other neighbor in X, whereas the D-row of x has size q+a_x−r. Hence at least |X|+r−1−a_x−e other members of X share a common neighbor with x, all via H. These are covered by at most Σ_H(r_v−1) incidences, and a_x=Σ_H z_v. Importantly, *any subset* S⊆H costs at most |S|q−Σ_S b_v full vertices, by the exact individual bound d_W(v)+1_{v∈W}=q−b_v.

Only T−O(1) total helper weight is needed, not q. Choose a fixed integer k≥2C. If T>q/2, all e≤2C helpers form a bounded deletion set and the weight is at least q−O(1)≥T−O(1), since σ≥0. If T≤q/2, enlarge the prior fixed lower cutoff on T so the total helper weight is at least q/2. When e≤k take all helpers. When e>k select the k largest weights: their sum is at least k/e times the total, hence at least kq/(2e)≥T. This averaging works for signed weights as well. In both cases the bounded chosen S leaves at least q²−(r+|S|−1)q−O(1) full vertices. Sun B.3 and reinstatement complete the proof.

## The host is orthogonal throughout the window

Let A be the absolute set in the restored polarity graph. Sun Lemma 2.6 gives at least q+1 absolute points (equivalently at most M ambient edges), and the number of edges is exactly M−(|A|−q−1)/2. Since removing r vertices costs at least rq−binom(r,2), the assumed edge bound forces |A|=q+1+d with 0≤d≤2B+2binom(r,2).

Every line meets A in an odd number of points. The polar of an absolute point contains exactly that absolute point. On the polar line ℓ of a nonabsolute point x, the map y↦π(y)∩ℓ is well-defined (y cannot equal x), is an involution by symmetry of the polarity and uniqueness of line intersection, and fixes exactly the absolute points on ℓ. The line has q+1 points, an odd number. If there were no all-absolute line, for any line ℓ take a nonabsolute p∈ℓ. The other q lines through p partition the absolute points off ℓ into at least q points, so |A∩ℓ|≤d+1. Then
```
binom(q+1+d,2) = Σ_ℓ binom(|A∩ℓ|,2)
              ≤ (d+1)/2 · Σ_ℓ (|A∩ℓ|−1)
              = (d+1)/2 · [q+d(q+1)].
```
This is impossible for large q with bounded d. There is therefore an all-absolute line. If any absolute point lay off it, choose a line through that point avoiding the other d−1 off-line absolute points, possible for large q. This line would meet A twice, contrary to oddness. Hence d=0 and the polarity is orthogonal.

## Three- and four-point optima and equality

A polarity graph has at most M edges, and the degree of a point is q if absolute and q+1 otherwise. No two absolute points are adjacent, and an absolute point cannot lie in a triangle: either event would contradict the uniqueness of the intersection of two distinct polar lines, including the absolute point's self-incidence. Thus an r-point deletion with j nonabsolute points loses rq+j−e(S) edges.

For three deleted points, the only way to have e(S)−j≥1 is j=1 and both possible absolute/nonabsolute edges present. For four deleted points, at most four edges can be present, since every five-edge graph on four vertices contains a C4. With j=0 there are no edges. With j=1 at most three are possible. With j=2 four edges would force either a C4 or a triangle through an absolute point, so at most three are possible. With j≥3 the score is at most one. Thus score two requires j=1 and all three possible absolute-to-nonabsolute edges. Equality at either order forces the host to have M edges and no missing retained edges. By Sun Lemma 2.6 its absolute points make a line. The only point adjacent to two distinct absolute points is that line's pole, the nucleus, since its polar would otherwise meet the absolute line at most once. Conversely the nucleus is nonabsolute and adjacent to all absolute points, proving achievability and the classification.

## Scope and prior results

[He–Ma–Yang](https://arxiv.org/abs/1912.00986) obtain stability at the full order; [Sun](https://hexagonmath.org/pdf/2611.00176v1) proves edge-count stability at one deficient point and gives B.3 for arbitrary fixed deficiency from full-degree counts. The bounded top-helper selection supplies that count from the edge window at every fixed deficient order. The conclusion above is independently reviewed analytic mathematics, not end-to-end Lean verification. No claim about the broader Ramsey problem, odd q, growing r, uniqueness of the representing plane, or literature priority is made.
