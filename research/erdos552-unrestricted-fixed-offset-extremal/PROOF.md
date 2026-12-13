# Unrestricted C4 edge bound at fixed offsets below q²+q

Let u≥0, k positive integers. Set N=k(k−1)−u, epsilon=k mod 2, g=u+1, and τ=g+epsilon. For every C4-free simple graph G on N vertices, with **no** restriction on minimum or maximum degree, put Δ=kN−2e(G). For k≥8τ+4,
    Δ ≥ τ k − B,
    L=ceil(2 sqrt(τ)), K=16τ(1+L), M=2τ+2K, B=τ(u+2M).               (1)
Here Δ is an integer congruent to kN modulo 2, so its lower bound may always be rounded up to this parity. This is uniform in u, with B=O((u+1)^(5/2)).

For q=k−1 even and q a sufficiently large power of two, the leading term is sharp:
    ex(q²+q−u,C4) = q(q+1)²/2 − (u+1)q + O_u(1).                  (2)
More precisely, the lower side comes from a polarity deletion, and (1) bounds its error above by B/2−(u+1). Along powers of two the leading coefficient remains sharp uniformly for u=o(q^(2/3)), with error o((u+1)q). For all large even q regardless of any plane, (1) supplies the upper bound in (2), but the matching lower side above only invokes powers of two. For odd q, (1) instead gives upper bound q(q+1)²/2−(2u+1)(q+1)/2+B/2, and the analogous projective-plane examples give q(q+1)²/2−(u+1)q when q is a large odd prime power. The gap of about q/2 there is not closed.

This improves the previous minimum-degree-dependent offset bound in [#276](https://github.com/derekblair/math-proofs/pull/276). The comparison is local and scope-pinned. [Füredi 1996](https://doi.org/10.1006/jctb.1996.0052) bounds the *larger* order q²+q+1 by q(q+1)²/2; [Füredi 1983 pp. 188–189](https://kam.mff.cuni.cz/~chvatal/Fur83) already uses neighborhood matching parity when the maximum degree is q+1. [Firke–Kosek–Nash–Williford, Thm. 1](https://arxiv.org/html/1201.4912) gives the stronger exact u=0 upper q(q+1)²/2−q for even q, and equality when the requisite plane exists. For u≥1, (1) retains a further leading deduction u q compared with directly applying that theorem by adding u isolated vertices. [He–Ma–Yang](https://arxiv.org/html/1912.00986) gives structural stability at q²+q+1 under its hypotheses. [Sun, Thm. 1.3](https://hexagonmath.org/pdf/2611.00176v1) gives stability at exactly q²+q for even q with a restrictive edge-deficit window. Neither cited stability result directly covers this fixed-offset unrestricted theorem: padding a typical u≥1 example to q²+q still has defect of order u q, not the stated small-deficit window. No claim of worldwide priority or exact finite ex for u≥1 is made.

## 1. Frobenius control from a total deficit, not minimum degree

Let A be the adjacency matrix, 1 the all-ones column, J=11^T, d_i the degree of vertex i, and z_i=k−d_i (signed). Define the symmetric zero-diagonal 0/1 matrix D to mark pairs of distinct vertices with no common neighbor, and r_i=sum_j D_ij. It is not the adjacency of the ordinary complement. Since G is C4-free, distinct vertices share at most one common neighbor. Diagonal entries of A² equal d_i, while off-diagonal entries are 1−D_ij. Thus
    A²=J+(k−1)I+F,   F=−diag(z)−D.
Also
    r_i=N−1−sum_(j~i)(d_j−1)
       =(k−1)z_i+(Az)_i−g.
The global offset g=u+1 arises from N−1=k(k−1)−u−1. Summing over i, and using sum_i (Az)_i=sum_j d_j z_j=kΔ−sum_j z_j², gives
    sum_i z_i² + sum_i r_i = (2k−1)Δ−gN.                          (3)
In particular Δ>0. If Δ>2τ k the theorem is immediate. Work henceforth with Δ≤2τ k, so the nonnegative terms on the left of (3) are at most 4τ k² in total. The diagonal and off-diagonal supports of F are disjoint, and D entries square to themselves, so
    ||F||_F²=sum_i z_i²+sum_i r_i ≤ 4τ k².
For any f perpendicular to 1, symmetry of A gives
    ||Af||² = f^T A² f ≤ (k−1+||F||_op) ||f||²
            ≤ (1+L) k ||f||².
This bound uses only the total defect, even if one row of D is huge (e.g., because of an isolated vertex).

Let P=sum_i(-z_i)_+, Q=sum_i(z_i)_+, and β=Δ/N. Since k≥8τ+4 ensures N≥k²/2, we have β≤4τ/k<1/2. Take f=z−β1, so ||f||²≤sum_i z_i²≤4τ k². At a high-degree vertex z_i=−h with h≥1, r_i≥0 yields
    (Af)_i ≥ (k−1−β)h+g−kβ
             ≥ (k−1.5−4τ)h ≥ (k/2)h.
Consequently P≤sum_(high) h²≤4||Af||²/k²≤K k. Then Q=P+Δ≤(2τ+K)k and P+Q≤Mk. This conclusion does not presume there are no high-degree vertices; their contribution can be large before the equation is used.

## 2. Charge high-degree requirements as well as degree-k vertices

Partition the vertices as W={z_i=0}, H={z_i<0}, and Lw={z_i>0}, and put U=W∪H. For each i∈W the induced graph on its k neighbors is a matching with isolated vertices: a path of length two there would form C4 with i. An isolated neighbor is a D-neighbor of i. Hence r_i≥epsilon, so (Az)_i≥τ. For each i∈H, z_i=−h and r_i≥0 give (Az)_i≥(k−1)h+g. The aggregate lower bound is
    sum_(i∈U)(Az)_i ≥ τ |W| + g |H| + (k−1)P.
Conversely, write the same sum by its source columns. The positive z_j occur only at vertices of degree k−z_j≤k−1. Negative z_j can only lower the sum. Therefore
    sum_(i∈U)(Az)_i ≤ (k−1)Q.
Redistributing the explicit high-vertex term cancels P:
    (k−1)Δ ≥ τ |W| + g |H|
            = τ N − τ |Lw| − epsilon |H|
            ≥ τ(N−Mk).
Finally N/(k−1)=k−u/(k−1) and Mk/(k−1)≤2M, giving (1). Counting only the W rows, rather than all U rows, would not cancel the high-vertex term and would leave the older minimum-degree restriction.

## 3. More structure near equality

For fixed u,C≥0, suppose Δ≤τk+C and k≥max(8τ+4,C/τ) so the preceding near branch applies. Let deg_X denote actual graph degree into the subset X. The exact column-sum loss is
    sum_(i∈U)(Az)_i = (k−1)Q − V,
    V=sum_(j∈Lw) z_j(z_j−1)
      +sum_(j∈Lw) z_j deg_Lw(j)
      +sum_(j∈H) (-z_j)deg_U(j).
All three sums are nonnegative. Hence
    V≤(k−1)Δ−τN+τ|Lw|+epsilon|H|
     ≤ (C+τu+τM)k = J₀ k.
Every high degree surplus h is individually ≤Q/(k−1)≤2(2τ+K) by its row lower bound. High vertices having deg_U≥k/2 contribute at most 2J₀ to P. Every other high vertex has at least k/2 low neighbors. Sets of unordered pairs of those low neighbors are disjoint between distinct high vertices (else C4), and each has size at least k²/16. Since |Lw|≤(2τ+K)k, there are at most 8(2τ+K)² such highs. Thus P=O_(u,C)(1). Equation (3) was only a quadratic variance bound; now the first loss term and Q=O(k) improve sum_i z_i² to O_(u,C)(k), and in particular the minimum degree is k−O_(u,C)(sqrt(k)) even without imposing it. The stronger old constant-deficiency minimum-degree assumption does not automatically follow.

Also the actual row slack across U satisfies
    sum_(i∈W)(r_i−epsilon) + sum_(i∈H)r_i
      ≤ (k−1)Δ − τ|W| − g|H| = O_(u,C)(k).
As all summands are nonnegative integers and |W|=N−O(k), all but O_(u,C)(k) vertices have degree k and deficit degree epsilon. When k is even, most rows are deficit isolates; when k is odd, their unique missing-common-neighbor pair is an actual adjacency. These are structural conclusions, not a completion or uniqueness theorem.

## 4. A cleaner exact eventual integer bound

The same argument gives, for each fixed u and either parity, the following sharper integer inequality for all sufficiently large k:
    Δ ≥ τ(k−τ),
rounded upward to the parity kN modulo two. This assertion is an eventual upper bound on edges, not an exact determination of the constant gap.

Explicitly, set J₁=τu+τM and P₀=2J₁+16(2τ+K)³. For k≥max(8τ+4,(τ+epsilon)P₀+2), we may assume Δ≤τk (otherwise this improvement is trivial). The previous section with C=0 gives P≤P₀: high vertices with at least k/2 neighbors in U contribute ≤2J₁, while each of at most 8(2τ+K)² other highs contributes at most 2(2τ+K). Now retain |Lw|≤Q=Δ+P and |H|≤P rather than bounding them by M k. The aggregate charge yields
    (k−1+τ) Δ ≥ τ N − (τ+epsilon)P.
Since N=(k−τ)(k−1+τ)+τ(τ−1)−u and τ(τ−1)≥u, the right side after division gives
    Δ ≥ τ(k−τ) − (τ+epsilon)P₀/(k−1+τ) > τ(k−τ)−1.
Integrality proves the stated bound. For odd k (even q) and u≥1 its upper edge count exceeds the lower construction by at most ((u+2)²−2(u+1))/2=(u²+2u+2)/2 before integer/parity rounding. No exact extremal value is claimed within that bounded gap. For u=0 use the stronger known exact result rather than this gap.

## 5. Sharp lower family and Ramsey scope

For even prime powers q let k=q+1. In PG(2,q) with standard orthogonal polarity, absolute points form an independent line whose pole is the nucleus. Choose an absolute point p. Its q distinct neighbors lie on p^perp. Remove p and u independent nonabsolute non-nucleus neighbors on this line, possible for all u≤q/2−1 because the neighborhood induces a matching with isolated vertices. The removed neighbors are adjacent to p, each has degree q+1 and has no other absolute neighbor (its polar is not the absolute line and meets it in exactly one point). No retained absolute loses an edge. Every retained nonabsolute loses at most one edge because its polar, different from p^perp, meets p^perp in at most one point. Thus the retained minimum degree is at least q; the graph has N=q²+q−u vertices. The sum of deleted ambient degrees is q+u(q+1) and there are exactly u edges among the removed vertices, hence (u+1)q edges are removed. The original edge count is q(q+1)²/2; this proves the lower bound in (2). For odd q instead delete u+1 independent absolutes from the conic, which gives the same edge count and retained minimum degree at least q−1 for fixed u. These polarity constructions support sharpness or the remaining gap, not the proof of the universal upper.

The historical problem [Erdős #552(ii)](https://lefttosolve.com/p/Erdos552.erdos_552.parts.ii) asks for indefinitely large negative additive departures of R(C4,K1,n) from n+sqrt(n). A Ramsey obstruction there need only meet the minimum degree N−n, and can have kN−2e(G) much larger than the near-ceiling scale in this theorem. This result controls the edge extremum at a different family of host orders and does not rule out the needed witnesses. No solution to #552(ii) or Lean theorem is claimed.

## Replay
The companion Node check verifies 20,000 exact parameter cutoff/corollary tuples and computes literal zero-common-neighbor rows for five actual graphs (4,772 vertices across the five). These include a GF(32) construction switched into a graph with two degree-(k+1) vertices at N=1055,k=33,u=1,Δ=159, and a different near-budget graph with minimum degree zero and Δ=161. The switch removes all 33 middle edges of length-three paths between a selected nonadjacent pair before adding that pair; an independent wedge audit ensures the result is C4-free. This directly checks the high-degree branch and that no minimum-degree premise is being smuggled in. A GF(23) example exercises the other parity. The control is proof support, not a finite exact extremal enumeration.
