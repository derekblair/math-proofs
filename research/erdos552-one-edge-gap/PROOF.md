# A one-edge extremal gap at order q²+q−1

For sufficiently large even q let n=q²+q−1 and M=q(q+1)²/2. Every C4-free graph on n vertices has at most M−2q+1 edges. For powers of two the standard deletion attains M−2q, so only the one-extra-edge case remains open. Any graph attaining that extra edge has maximum degree at most q+1 and between Ω(q^(1/8)) and O(q^(15/16)) degree-(q−2) vertices. Each degree-(q−2) vertex has Ω(q^(1/16)) neighbors outside its set of tight full-degree partners as defined below. These are asymptotic statements with no finite-order threshold asserted. [Draft PR #276](https://github.com/derekblair/math-proofs/pull/276) · [Prior structural tranche](https://github.com/derekblair/math-proofs/commit/5ff543c4c54197e96e4d664c87e95d35c414775d)

## Signed degree surplus is impossible

Keep the notation of the [signed second-moment tranche](../erdos552-gap-degree-qminus2/PROOF.md). Thus z_v=q+1−d(v), W,L,R are the zero, positive and negative deficit layers, P=Σ_R(−z), p=|R|, Q=Δ+P, σ=Q−|L|, r_v=d_L(v), and a_v=(Az)_v. An above-construction candidate has Δ=3q+c with c∈{−5,−3}. The near-equality estimates give P=O(1), minimum degree q−O(√q), and |W|=q²−2q−1−c−P+σ−p.

If a vertex v has surplus h_v=−z_v≥1, its nonnegative missing-codegree row degree gives a_v≥qh_v+2. Also a_v≤r_v+σ: the sum of positive deficits in the neighborhood is at most its number of low neighbors plus all the excess positive deficit mass, and negative deficits only decrease a_v. Therefore r_v−1−h_v≥q−σ+(h_v−1)(q−1)≥q−σ. As d_W(v)≤q−(r_v−1−h_v), deleting v loses at most σ full vertices and leaves at least q²−2q−O(1) full vertices. Apply Sun B.3 with three omitted points and constant clean-set deficit, then reinsert v by the pencil argument in the prior tranche. The resulting even polarity graph with two points omitted has at most M−2q edges, a contradiction. This one-vertex argument works for either candidate c. [Sun, Theorem B.3 and the reinsertion proof of Theorem 1.3](https://hexagonmath.org/pdf/2611.00176v1)

## The two-extra-edge candidate fails a second-moment inequality

Now R is empty. For c=−5, the exact charge gives η+χ+Ω=q−12−3σ, where η=Σ_W(a_v−3), χ=Σ_L z_v(z_v−1)≥2σ, and Ω=Σ_L z_v r_v. In particular σ≤q/5. Use weights w_v=r_v−3 on W and r_v on L. Their positive sum is at most η+2e(G[L])≤η+Ω≤q−5σ.

The prior signed moment and its negative-square bound give Σ(w_v^+)²≥(q−σ)²−2qJ₃−O(q), where J₃ counts z_v≥3. Since J₃≤σ/2 this is at least q²−3qσ+σ²−O(q). On the other hand the sum of the squares is at most the square of the positive sum, hence at most (q−5σ)². The difference of these main terms is 7qσ−24σ²≥(11/5)qσ over this range. Thus σ=O(1) and J₃=O(1), contrary to the already proved J₃=Ω(q^(1/8)) in any above-construction graph. This excludes c=−5. The calculation leaves c=−3 unresolved.

## Every degree-(q−2) vertex needs many exceptional neighbors

Call a full vertex tight if a_v=3. It has a unique vertex f(v) with no common neighbor, and f(v) is adjacent to v. For a vertex x with z_x=3 let Z_x be its tight full neighbors having f(v)=x and no neighbor in R. Every v∈Z_x has x as its sole low neighbor. Put H_x=N(x)∖Z_x and e=|H_x|.

Let C_x count distinct other low vertices with a common neighbor with x. By C4-freeness C_x=Σ_(v∈H_x)(r_v−1). The missing-codegree row of x is 3q+a_x−2 and at least q−2−e of its missing partners are in Z_x. Thus C_x≥q−σ+c+P−a_x−e−1. Give each vertex the weight b_v=r_v−1+z_v−1_(v∈W). The helper total is Σ_(v∈H_x)b_v=C_x+a_x−|H_x∩W|≥q−σ+c+P−2e−1. As d_W(v)+1_(v∈W)≤q−b_v, deleting H_x leaves at least q²−(e+1)q−2e−p−2 full vertices.

This meets Sun B.3 with s'=e+2 omitted points and t'=binom(e+2,2)+e+p+1. Its sufficiency bound q≥10^6(s'+t'+1)^8 holds for e≤c₀ q^(1/16) with c₀ small enough, by the verified estimates in the earlier proof. Reinsertion still holds with a growing removed set in this range. Each removed vertex has at least q−O(√q)−e old neighbors. Old polar lines have at most s'+t'=O((e+1)²) points outside the clean set. These meet the pencil and distinctness inequalities for all sufficiently large q. The old restriction is missing only O((e+1)²) graph edges, because deletion loses at most e(q+1)+P edges and the ambient even polarity has at most M edges. A failed edge between two restored points would yield q−O(√q)−O(e) pairwise distinct old edges absent by the usual incidence bijection. Hence reinsertion contradicts the edge count. Every x therefore has e=Ω(q^(1/16)).

To sum e over x, define E to consist of L,R and the full vertices that are nontight, have f(v) in W∪R when tight, or have a neighbor in R. The full part of E has O(q) vertices by η, u_WW, ρ and P=O(1). Its total r_v is O(q) by the same charge, since r_v≤3+(a_v−3)+Σ_(y∈R,y∼v)(−z_y). The L and R contributions are O(q) from e(G[L]) and p. For each x with z_x=3, H_x=N(x)∩E because membership outside E and adjacency to x force x to be the sole low neighbor. Thus Σ_x e_x≤Σ_(v∈E)r_v=O(q). Combined with the per-vertex lower bound, this gives O(q^(15/16)) such x. The Ω(q^(1/8)) lower bound is from the prior tranche.


## Replay and limits

Use `bash replay.sh` with Node.js. The literal fixtures check the derived equalities and cutoff arithmetic, not existence of graphs attaining the remaining edge count. The analytic argument is not an end-to-end Lean proof and makes no literature-priority claim. The stronger d≤q+1 bound, the one-edge gap, and the q−2 degree interval all concern the exact stated order and sufficiently large even q. The one-extra-edge case is not excluded.
