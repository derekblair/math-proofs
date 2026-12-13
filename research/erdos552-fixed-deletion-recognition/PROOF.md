# Recognition at any fixed deleted order in a sharper high-edge window

Fix an integer r≥2. Let q be sufficiently large and even, define n=q²+q+1−r and M=q(q+1)²/2, and let G be C4-free on n vertices. If
```
e(G) ≥ M−rq + binom(r,2)−1,
```
then G embeds into a polarity graph of order q with exactly r points omitted. This is a recognition implication, not an equality classification outside the stated edge window. For r≥4 the condition is impossible: deleting r vertices costs at least rq−binom(r,2)+2, since an induced graph on r≥4 points with at most one missing pair would contain a C4. In particular the new unrestricted upper at r=4 is M−4q+4, two edges above the geometric construction M−4q+2.

The result gives a common local proof of the previous r=2 and strict-above-construction r=3 cases. See the [two-point proof](../erdos552-exact-two-point-deletion/PROOF.md), [three-point proof](../erdos552-exact-three-point-deletion/PROOF.md), and [Sun's recognition theorem](https://hexagonmath.org/pdf/2611.00176v1). Those exact edge counts are stronger than substituting the general numerical relaxation for r=2 or r=3.

## Proof

Use z_v=q+1−d(v), Δ=Σz, W={z=0}, L={z>0}, R={z<0}, P=Σ_R(−z_v), p=|R|, σ=Δ+P−|L|, a_v=Σ_{u∼v}z_u, and r_v=|N(v)∩L|. The edge condition gives Δ=(r+1)q+c with c≤3−r². The [prior unrestricted fixed-offset bound and defect estimates](../erdos552-unrestricted-fixed-offset-extremal/PROOF.md) at u=r−1 make c bounded below, give P=O_r(1), and give d_min≥q−O_r(√q). Then |W|=q²−rq+1−r−c+σ−P−p. The row degree in the graph D of distinct zero-common-neighbor pairs is qz_v+a_v−r.

After deleting a bounded S, it suffices to retain q²−(r+|S|−1)q−O_r(1) full vertices. Sun B.3 recognizes a plane with s=r+|S| omitted points using the threshold q²−(s−1)q+1−s+binom(s,2)−t for bounded t. The bounded-pencil and line-intersection reinsertion in the two-point proof applies without changing any asymptotic estimate: the old clean full vertices fail to index only O_r(1) points on each polar line; every removed vertex has q−O_r(√q) old neighbors; a shared index with the clean set must come from the O_r(1) original surplus vertices; only O_r(1) old host edges can be missing by the edge window and the ambient bound M. This embeds all S back as distinct previously omitted points, with the original edges. The implied constants can depend on fixed r, not on G or q.

If v∈R has surplus H≥1, its D-row gives a_v≥qH+r while a_v≤r_v+σ. Thus d_W(v)≤σ+2−r−(H−1)(q−1)≤σ. Deleting v leaves the required full set with s=r+1. Now assume R is empty.

A full vertex has odd neighborhood and therefore an isolated vertex within its induced matching, so its D-degree is at least one and a_v≥r+1. Write η=Σ_W(a_v−r−1), χ=Σ_L z_v(z_v−1), Ω=Σ_L z_v r_v, and T=q−σ. Counting the a_v by columns gives
```
η + χ + Ω = qΔ − (r+1)|W|
           = (c+r(r+1))q + (r+1)(c+r−1−σ).
```
Since χ≥2σ, this implies η+Ω≤(r+3)T+O_r(1) using c+r²−3≤0, and T≥−O_r(1). If T is bounded, use S empty.

Otherwise a full vertex with a_v=r+1 is tight and has an adjacent unique D-partner f(v). For two tight vertices, the adjacency commutator gives A_(u,f(v))=A_(f(u),v), independently of r. As in the two-point proof, a mutual tight-full pair has no other tight full neighbor; each endpoint has q−O_r(1) nontight full neighbors; pairwise intersections have size at most one. The nontight layer has O_r(q) vertices, so there are O_r(1) endpoints by fixed-size inclusion–exclusion. Other full/full D-edges incident to tight vertices go to nontight vertices, whose total D-degree is at most 2η. With Z the tight full vertices partnered in L, it follows that |W∖Z|=O_r(η+1) and Σ_{v∉Z}r_v=O_r(T+1), because r_v≤a_v on W and Σ_L r_v≤Ω.

Put X=f(Z). Each x∈X has at most q preimages, so |X|≥q−O_r(1). At most σ vertices have deficit above one. Thus for T above a sufficiently large fixed threshold, averaging the exceptional-neighbor sum supplies an x∈X with z_x=1 and e=|N(x)∖Z| bounded. Set S=N(x)∖Z. A vertex in Z has only its own partner among X, by the commutator and C4-freeness. The q−e neighbors of x in Z lie in its D-row. Since the row has size q+a_x−r, at least |X|+r−1−a_x−e other members of X share a common neighbor with x. Every such common neighbor is in S. Their number is at most Σ_{v∈S}(r_v−1), and a_x=Σ_{v∈S}z_v. Hence Σ_{v∈S}(r_v−1+z_v−1_{v∈W})≥ |X|+r−1−2e. The deletion of v costs at most q−(r_v−1+z_v−1_{v∈W}) full vertices. Summing gives at least |W|−eq+|X|+r−1−2e≥q²−(r+e−1)q−O_r(1) full vertices, as required.

## Four-point scale

The ambient optimum among four deletions is precisely M−4q+2 in an even orthogonal polarity plane. If only one deleted vertex is nonabsolute, there are at most three deleted adjacencies. If two vertices are nonabsolute, four edges among the four would be either a prohibited C4 or a triangle using an absolute, also prohibited. If three or four are nonabsolute the four points have at most four edges by C4-freeness. If all are absolute there are no edges. Thus the loss is always at least 4q−2, attained by deleting the nucleus and three absolute points. Neither of the two remaining unrestricted edge counts above this geometric lower bound is excluded by the general theorem.

This proof is analytic, not an end-to-end Lean proof. Its local row and weighted argument has a separately staged, not yet kernel-verified Lean interface. No literature priority assertion is made.
