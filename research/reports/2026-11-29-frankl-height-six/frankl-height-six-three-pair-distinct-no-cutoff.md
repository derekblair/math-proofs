# Three distinct pair planes give a near two-thirds upper bound

Let G be an intersection-closed family on n labels, containing ∅ but not U, of inclusion rank at most five, with each label in at least half the members. Let H₁,H₂,H₃ be distinct rank-two closed lines with closed constituent singletons. Assume all three pair closures are distinct rank-three planes. Let U₀ be the union of the lines, u=|U₀|, and let kᵢ′ be the number of points of Hᵢ lying on neither of the other two lines. If each kᵢ′≥3, set η=Σᵢ1/kᵢ′≤1. Then
```
(6−η)u ≤ 4n+η.
```
In particular u<0.67n if all three private portions have size at least 1,000. This refinement has no separate lower cutoff on n. It only applies to three distinct pair planes; the [90% theorem](frankl-height-six-three-pair-planes-final.md) also applies to other arrangements.

Write |G|=2t. Let R be the number of members containing no full line, S the number containing exactly two, and J the number containing all three. Any member with exactly two lines is a pure pair-plane container. The singleton members on U₀ and ∅ give R≥u+1. For each Hᵢ, any private point x in a member containing another full line Hⱼ forces the entire Hᵢ: intersect that member with the plane containing Hᵢ,Hⱼ, where Hⱼ and x generate the plane. Thus only the R members can supply private points not already in containers of Hᵢ, and each contributes at most one. Summing private-point marginals gives g(Hᵢ)≥t−R/kᵢ′. Consequently
```
3t−ηR ≤ Σᵢ g(Hᵢ) = 2t−R+S+2J,
S ≥ t+(1−η)R−2J.
```

Write M for the union of the three planes and E=U−M, with e=|E|. Each pure container has trace on M fixed to its plane, since intersecting with either other plane contains their shared line but cannot strictly extend it without containing the other plane. If E is empty, there are at most three pure containers, and J=0 because U is absent. This contradicts S≥t≥(u+1)/2≥5.

Otherwise, if the closure C of all three marked lines exists, then it contains M, has rank at least four and is proper. Choose y outside C; then y∈E and at most one triple container contains y (the closure of C+y has rank at least five). If C is absent, choose any y∈E, since J=0. In both cases J≤e+1 by disjoint strict excesses above C. For any pure plane at most e pure containers contain y: its fixed-M subfiber has minimum of rank at least four and disjoint strict excesses in E−{y}. The remaining class has size 2t−S−J and contains all u singleton members and ∅, all avoiding y. Hence
```
t ≤ g(y) ≤ 3e+1+(2t−S−J−u−1),
S ≤ t−J+3e−u.
```
Combining the two bounds on S yields (1−η)R+u≤J+3e≤4e+1. Use R≥u+1, e≤n−u and η≤1 to obtain the stated inequality.

An interactive Gemini 4 Neon XHigh pass independently pointed out the residual line-marginal and outside-closure ideas. The proof here was independently checked, including the need to count only private line points when lines meet. The [full Lean companion](./frankl-height-six-three-pair-distinct-no-cutoff-full.lean) kernel-verifies the finite-family theorem, including the closure and incidence steps, with a strictly inclusion-increasing natural-number rank map bounded by five. It assumes the three rank-three pair containers and one unequal pair of planes, and derives the required pair closure property. The exact theorem uses only standard Lean axioms. No priority claim.
