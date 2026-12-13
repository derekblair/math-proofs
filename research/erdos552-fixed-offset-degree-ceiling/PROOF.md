# Parity-sensitive edge bound at fixed orders below q²+q

Fix integers u≥0 and T≥1. Let G be a simple C4-free graph on N=k(k−1)−u vertices with minimum degree at least k−T. Put epsilon=k mod 2, τ=u+1+epsilon, A₀=T(2T+1), and
    k₀=max((T+1)²+1,16 A₀,4τ+4,2u+2),
    B=τ²+32 A₀ τ.
For k≥k₀ the total signed deficit from k-regularity satisfies
    Δ=kN−2 e(G) ≥ τ k−B.                                         (1)
In particular the correction to the kN baseline is at least (u+1)k−O_(u,T)(1) for even k and (u+2)k−O_(u,T)(1) for odd k. This result assumes the explicit minimum-degree floor; it is not a statement bounding ex(N,C4) for graphs of arbitrary minimum degree. It applies to the unrestricted witness graphs at the threshold N=d²+(2t−1)d by putting k=d+t, T=t and u=t(t−1). No ambient geometry or q being a prime power is needed for the upper bound. It does not eliminate every Ramsey witness and does not prove Erdős #552(ii).

The estimates are uniform in their explicit parameters. In particular for fixed u and T=o(√k), (1) still gives the same leading coefficients, since k₀=o(k) and B=o(k), and the odd-k examples still meet the floor. More generally keeping k≥k₀ and τ+T(2T+1)=o(k) gives an o(τk) error. The leading coefficient u+2 for odd k is sharp for every fixed u,T along k=q+1 with q sufficiently large power of two. The even-k construction given below for T≥2 achieves u+2 rather than u+1, so the leading gap of one remains open here. For u=0 and even q, [Firke–Kosek–Nash–Williford, Thm. 1](https://arxiv.org/html/1201.4912) already give a stronger exact extremal theorem with no minimum-degree promise. [He–Ma–Yang](https://arxiv.org/abs/1912.00986) treat q²+q+1 in their stability theorem; [Sun](https://hexagonmath.org/pdf/2611.00176v1) treats exactly q²+q and a small edge-deficit window for even q. These endpoint results do not directly apply to a fixed positive offset u below q²+q, and no exhaustive worldwide priority audit is claimed. The even examples are a Parsons-style deletion, overlapping known lower-bound corridors reported in [Chen et al., §2](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile).

## 1. Controlling the high-degree exceptions
Write z_i=k−deg(i), P=sum_i(-z_i)_+, Q=sum_i(z_i)_+, Δ=Q−P, β=Δ/N and ell_i for the degree in the zero-common-neighbor deficit graph D (on distinct pairs, not the complement). Let A be the adjacency matrix of G. Since two distinct vertices share at most one common neighbor,
    A²=J+diag(deg(i)−1)−D,
    ell_i=(k−1)z_i+(Az)_i−(u+1).
A vertex of degree a yields at least a(k−T−1) distinct length-two endpoints other than itself, so a(k−T−1)≤N−1. Because (k+T+1)(k−T−1)=k²−(T+1)²>N−1 at the stated k₀, all degrees are in [k−T,k+T]. Thus |z_i|≤T. Double-counted wedges and Jensen show mean degree <k, since k(k−1)>N−1. In particular β>0.

For every f perpendicular to 1, the matrix identity and −2 f_i f_j≤f_i²+f_j² on each edge of D give
    ||Af||²≤ sum_i [deg(i)−1+ell_i] f_i² ≤ (2T+1)k ||f||².
Indeed deg(i)−1+ell_i=N−2+deg(i)−sum_(j~i)(deg(j)−1)≤N−2−(k−T−2)(k−T)≤(2T+1)k.

If β>2τ/k then Δ>2τN/k≥τk at the stated threshold and we are done. Otherwise take f=z−β1, so
    ||f||²≤sum_i z_i²≤T(P+Q).
For a vertex with z_i=−h<0, ell_i≥0 gives
    (Af)_i≥(k−1−β)h−kβ+u+1 ≥ (k/2)h.
The last inequality uses kβ≤2τ, β≤1/2, h≥1 and k≥4τ+4. Thus (k²/4)P≤||Af||². Since Q−P=Δ≤2τN/k≤2τk, we obtain
    (k/4−2A₀) P ≤ 2A₀ τ k,
hence P≤16 A₀ τ by k≥16 A₀. In particular near the upper envelope there are only O_(u,T)(1) above-k vertices, a stronger structural statement than O(k) total atypical vertices. More generally the same proof only uses β=O(1/k) here, so fixed O(k) total signed deficits give bounded positive exceptions.

## 2. Local parity supplies the leading deficit
Let W be the degree-k class. The induced graph on any neighborhood G[N_G(i)] is a matching plus isolated vertices: a path of length two there would produce a C4 through i. A neighbor of i has a common neighbor with i exactly when it belongs to that matching. Thus ell_i≥epsilon on W. The row formula now forces (Az)_i≥τ for i∈W. Summing and dropping negative z terms gives
    τ |W| ≤ sum_(i∈W)(Az)_i ≤ (k−1)Q,
since each vertex with z_j>0 has degree at most k−1. All numbers are integer, so |W|≥N−P−Q. Rearranging proves
    Δ=Q−P ≥ τ N/(k−1+τ) − [1+τ/(k−1+τ)] P.
Now N/(k−1+τ)=k−(τk+u)/(k−1+τ)≥k−τ, using u≤τ(τ−1). The bracket is at most 2. Substituting P≤16 A₀ τ proves (1). For k=d+t,u=t(t−1), this removes the full leading c0/2 Jensen degeneration: c0=u+1. For comparison even the integer Jensen bound only yields Δ≥(u+1)N/(2k−2), asymptotically (u+1)k/2, by d_i(d_i−1)≥k(k−1)+(2k−2)(d_i−k) for integer d_i.

At near-equality Δ=τ k+O_(u,T)(1), the above also forces all but O_(u,T)(k) vertices to have degree k *and* deficit degree exactly epsilon. Indeed P=O(1), Q=τ k+O(1), |W|=N−O(k), and
    0≤sum_(i∈W)(ell_i−epsilon)≤(k−1)Q−τ|W|=O(k).
When epsilon=0 those vertices are isolates of D. When epsilon=1 their one D-neighbor is also an actual G-neighbor (the unique unmatched vertex in their neighborhood). This is not a general completion theorem; in the odd-degree case the other endpoints can concentrate on higher-deficit exceptional vertices, so no assertion of a large induced matching in D is made.

For T=1 and u≥2 the positive exceptions vanish exactly: a degree k+1 vertex would require (Az)_i≥k+u from ell_i≥0, impossible since all z_j≤1 and it has only k+1 neighbors. Thus (1) can be strengthened in this slice to Δ≥ceil(τ N/(k−1+τ)), rounded further upward to the parity kN. If k is even, each degree-(k−1) vertex also has an actual incident edge with no common neighbor. Writing L for those vertices, its certificate can either be an edge inside L, which charges one to the 2e(L) budget, or an edge to W, which charges once to sum_(i∈W)ell_i. Since the total charge is at least |L|=Δ, the summed exact row identity gives (k−1)Δ≥(u+1)(N−Δ)+Δ, hence Δ≥ceil((u+1)N/(k+u−1)) with the same parity rounding. No k-threshold beyond the initial degree cap is needed for these T=1 arguments. This strengthens the constant term in the even-k case, not the leading coefficient.

## 3. Sharpness and remaining gap
For q even a large power of two, let k=q+1 and use the standard orthogonal polarity graph of PG(2,q). The absolute points form a line L and are independent; its pole is its unique nucleus. Choose an absolute p and delete p plus u nonabsolute, non-nucleus points of p^perp. For q sufficiently large depending on u, choose the latter points independent (the induced matching in N(p) has an independent set of size at least q/2, and omitting the nucleus loses at most one choice). Every deleted nonabsolute point has unique absolute neighbor p: its polar line is not L, hence meets L exactly once. Retained absolute vertices therefore have unchanged degree q. Any retained nonabsolute's line meets the entire deleted tangent in at most one point, unless it is the pole p, which is already deleted. Hence δ≥q=k−1, every fixed T≥1 is allowed. Exactly (u+1)q edges are removed: sum of degrees of deleted points is q+u(q+1), and exactly u edges among them connect to p. Since the full graph has q(q+1)²/2 edges, the resulting signed deficit is
    Δ=(u+2)q−u=(u+2)k−(2u+2).
This also handles u=0 with the known single-absolute deletion. It proves sharpness of leading coefficient τ=u+2, not optimality of the written constant B.

For odd prime-power q, take k=q+1 and delete any u+1 absolute points of the conic. Every retained absolute has unchanged degree q; every nonabsolute loses at most two points on its polar line. Thus δ≥q−1=k−2, valid for T≥2. Exactly (u+1)q edges are removed because the absolute points are independent. The same deficit (u+2)q−u follows, while (1) only imposes leading u+1 in this parity. Neither a sharp even-k coefficient nor any stability-to-polarity theorem is claimed. Both examples are geometric only for sharpness and do not enter the universal inequality.

## Reproduction
Run the companion Node control. It checks 150,500 exact integer parameter/cutoff tuples and 57 finite-field deletions (24 even, 33 odd) with 20,739 actual adjacency row identities, local parity bounds and the T=1 formula where applicable. All even examples attain their asserted exact deficit and degree floor T=1; all odd examples meet T=2. This is a proof-supported verification, not a record of unrestricted exact extremal values for finite q.
