# Concrete width ceiling for a hypothetical 1/3–2/3 counterexample

**Written extraction, December 8, 2026.** Assume the inequalities in Max Aires, [Proof of the Kahn–Saks Conjecture](https://arxiv.org/html/2609.30895v1), v1, used below. Every finite nonchain poset with no 1/3-balanced pair has width less than 4×10^15. The qualitative bounded-width result and asymptotic estimates are already due to Aires (Theorems 1 and 3, §6, and (49)). This note extracts a deliberately loose explicit number from the pair case, using elementary height separation instead of the general Komlós selection argument. No priority or full-conjecture claim; no Lean verification.

## Notation and source dependencies

Adjoin a least and greatest element; this preserves width and relative comparisons of original elements. Use the augmented size n throughout. Let F be the uniform order-polytope vector and Z=(n+1)F, h(x)=E Z_x, Δ(x,y)=|h(x)-h(y)|, d(x,y)=sd(Z_x−Z_y). Let c_x denote the expected one-sided conditional window as in Aires §1. Let G be the largest consecutive expected-rank gap, including the outer gaps (which equal 1 after augmentation), and R=max({1} ∪ {d(x,y): Δ(x,y)≤d(x,y)}). Set M=max(G,R). The dependency list is Aires (3), (5), (6), (9), (10), (12), Lemma 12, the trimming argument of Lemma 13, and the antichain width estimate in §6. Equation (12) uses Haqi's rank inequality, credited in that source.

## Pair separation and a macroscopic gap

The log-concave difference density satisfies the one-sided mean tail bound 1/e and sup density ≤√2/d. Moving the threshold from its mean to zero gives δ(x,y)≥1/e−√2 Δ/d. If every pair has δ<1/3, then Δ/d>(1/e−1/3)/√2>1/42, since e<2719/1000 and √2<1415/1000. The first estimate follows by summing the exponential series through 6! and bounding the remaining tail by 8/(7·7!); the second is a rational square comparison. Thus d<42Δ for distinct vertices.

If R>1, choose an attaining pair x,y and the consecutive height-ordered path between them. By (9), R²≤Σ d_i²<1764Σ Δ_i²≤1764GΔ(x,y)≤1764GR. Hence G≥M/1764 (also immediate if R=1). The paper's width estimate is w≤2√3 M. We show M<10^15.

## Explicit trimming constants

Suppose M≥10^15, so the gap g=G is internal. Partition at consecutive gap endpoints u,v into lower-height ideal I and its complement J. Set L=64 M(log M)², natural logarithm. Adjoin the within-I comparisons z<u when h(z)≤h(u)−L and within-J comparisons v<z when h(z)≥h(v)+L. Conditioning on their simultaneous satisfaction gives precisely the uniform order-polytope law of the augmented-relation poset Q; call the failure probability q.

Lemma 12 bounds each length-M height interval by 8M+1 vertices, and d(x,y)²≤4M(Δ+M). For H=Δ≥jM, j≥1, H/d≥√j/3. The log-concave tail (4) and union bound give
q ≤ 2(8M+1)e Σ_{j≥floor(L/M)} exp(−√j/3).
For T=floor(L/M)−1 and s=√T, decreasing summands are bounded by the integral from T to infinity, 6(s+3)exp(−s/3). As 7.5 log M≤s≤8 log M, using e<3 and 8M+1≤9M gives
q ≤324 (8 log M+3) M^(-3/2) < 10^(-14).
This bound decreases for log M≥1. At M=10^15, use log M<35 and M^(3/2)>10^22, so the numerator is <324·283<10^8.

For any lower/upper pair, H≥g≥M/1764. Consequently d/H≤2√(1764·1765)<3600. Equation (10) bounds the relative conditional mean change by (d/H)√(q/(1−q))<1/100. All cross-height gaps in Q are at least 0.99g. The new comparisons remain inside their shores, preserving the ideal I. By (12) the sum of |max_Q I| and |min_Q J| is at least 0.99g+1; one of these antichains B has m≥0.99g/2≥M/3600, and all its original heights lie in an interval of length L by trimming. An antichain in Q is also one in the original augmented-relation-free poset.

## Spacing contradicts large M

At least m/2 elements of B have (n+1)c_x≥m/4: otherwise the q_0>m/2 remaining elements form an antichain with sum of scaled windows <q_0 m/4, contradicting (6), whose lower bound is q_0²/2. For distinct high-window elements, (5) yields d≥m/(4√3), and the pair separation above yields Δ>m/(168√3)>m/292. Sorted by height, their total span is at least (m/2−1)m/292≥m²/600, since m≥75. Thus
M²/3600² ≤ m² ≤600 L = 38,400 M(log M)²,
or M≤497,664,000,000(log M)². At M=10^15 this fails because log(10^15)<35, and M/(log M)² increases for M>e². Contradiction. Hence M<10^15 and w≤2√3 M<4×10^15.

## Verification status

Independent written source-and-constants reviews passed for the original 4×10^18 ceiling and the tightened 4×10^15 ceiling before this revision was prepared. The reviewer checked the cited source identities and inequalities, augmentation, tail integral, conditioning, spacing and monotonic endpoint. The argument depends on those source results and does not independently reprove them. This is a quantitative consequence, not a resolution of the unrestricted conjecture, not a Lean certificate, and not a novelty or priority assertion.

The small accompanying arithmetic check verifies conservative rational constants only; it is not a theorem prover.
