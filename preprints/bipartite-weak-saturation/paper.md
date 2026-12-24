# A lower bound for weak saturation of complete bipartite graphs

**Technical note, version 2 — 23 December 2026.** Prepared in Derek Blair's R&D programme with OpenAI Dot Peter. AI-generated research; human authorship and human peer review are not asserted. This is a public draft for mathematical scrutiny, not a peer-reviewed publication.

## Abstract

For positive integers s,t and n ≥ s+t, we give an independent Lean-checked proof that the weak K_{s,t}-saturation number of the complete host K_n is at least binom(s+t−1,2). This bound follows from the 2007 k-constructible graph theorem of Sorkin, Steger and Zenklusen; it is not new. Our direct proof uses a rational moment-curve family, alternating edge coordinates, and an invariant span under edge additions. This gives a counterexample to Theorem 1.3(2) and disproves the uniform weak asymptotic in Conjecture 6.1 of Akhmejanova, Vorobyev and Zhukovskii (arXiv:2508.19435v1, 26 August 2025). The general lower bound, the initial-freeness convention, the numerical contradiction and the failure of the proposed uniform error term are machine-checked in Lean 4.35.0.

## 1. Definition and theorem

Let F be a simple graph. A graph G on n vertices is weakly F-saturated if it is F-free and all missing edges can be added in an order in which each new edge belongs to a copy of F whose other edges are already present. Write wsat(n,F) for the minimum initial edge count. The same minimum is obtained if we omit the initial F-free requirement: if a minimum graph with a valid activation order already contains a copy of F, delete one edge of that copy, add it back first, and then use the original activation order. This contradicts minimality. For the complete bipartite pattern with positive parts, this argument applies because its edge set is nonempty.

**Theorem 1.** For integers s,t ≥ 1 and n ≥ s+t,

    wsat(n,K_{s,t}) ≥ binom(s+t−1,2).

The statement holds for unbalanced parts and independently of the number of extra host vertices.

## 2. Independent proof

Put d=s+t−1. Choose pairwise distinct rational labels a_i for the n vertices. Set v_i=(1,a_i,…,a_i^{d−1}) in Q^d. Every d-element subfamily is linearly independent by the Vandermonde determinant. In particular, choose d of the vertices as anchors and use their v_i as a basis. Let w_i be the coordinates of v_i in that basis.

Let V=Q^{binom(d,2)}, with coordinates indexed by unordered pairs {k,l} of distinct anchor indices, oriented k<l. For distinct host vertices u,v define the vector

    f_{uv}(k,l) = (a_v−a_u)(w_u(k)w_v(l)−w_u(l)w_v(k)).

This is symmetric in u,v, so is well-defined on an unordered edge. For an edge between two anchor vertices i,j, its vector is a nonzero scalar multiple of the coordinate basis vector indexed by {i,j}. Consequently all edge vectors span V (including the trivial dimension-zero case).

Consider an activation witness with disjoint sides A and B of sizes s and t. There are d+1 moment vectors on A∪B, hence a nonzero linear dependence ∑_{i∈A∪B} c_i v_i=0. All coefficients are nonzero: a vanishing coefficient would give a nontrivial dependence among at most d of the vectors. Pass to the w-coordinate system and write X=∑_{u∈A}c_u w_u, so ∑_{v∈B}c_v w_v=−X.

For each coordinate (k,l), expanding the product of the two sums and antisymmetrizing gives

    ∑_{u∈A,v∈B} c_u c_v
      (w_u(k)w_v(l)−w_u(l)w_v(k)) = 0.

Indeed the left side equals X(k)(−X(l))−X(l)(−X(k)). Therefore the cross-edge vectors satisfy

    ∑_{u∈A,v∈B} [c_u c_v/(a_v−a_u)] f_{uv}=0.

Every coefficient is nonzero because the labels are distinct and all c_i are nonzero. Distinct cross pairs give distinct unordered edges since A and B are disjoint. Isolate the summand for the newly added edge in this relation. Its vector lies in the linear span of the vectors of all the other cross edges, which were already present.

Inducting on the entire activation order, the initial edge vectors span all the final edge vectors, and thus all of V. A vector space of dimension binom(d,2) cannot be spanned by fewer vectors. This proves Theorem 1.

## 3. Consequences for the 2025 preprint

Write h=s+t and n=h+j. The theorem is equivalent to

    wsat(n,K_{s,t}) ≥ binom(n,2)−(j+1)n+binom(j+2,2).

Akhmejanova, Vorobyev and Zhukovskii [1, Theorem 1.3, (2)] state the upper bound

    wsat(s+t+j,K_{s,t}) ≤ binom(s+t+j,2)−j(s+t−2)−2t+3

for 2<s≤t and 2≤j<t−2. At s=3,t=12,j=2 all these hypotheses hold. The right-hand side is 136−26−24+3=89, but Theorem 1 gives binom(14,2)=91. Thus (2) is false as stated in v1. More generally at j=2 the lower bound exceeds the asserted upper bound by t−s−7.

Their Conjecture 6.1 proposes, uniformly over 2<s≤t and 2≤j≤t−3,

    wsat(s+t+j,K_{s,t}) = binom(s+t+j,2)−j(s+t)−2t+O(j).

Take s=3 and j=2, with t≥5. The leading expression becomes binom(t+5,2)−4t−6, whereas Theorem 1 gives binom(t+2,2). Since binom(t+5,2)−binom(t+2,2)=3t+9, the actual value exceeds the proposed leading expression by at least t−3. This difference grows without bound while j=2 is fixed. Equivalently, there is no constant C such that, for every integer t≥5,

    |wsat(t+5,K_{3,t})−binom(t+5,2)+4t+6| ≤ 2C.

This is a disproof of the usual uniform interpretation of the stated O(j) term. It does not determine the exact weak saturation number for these parameters and does not settle the separate balanced Conjecture 6.2.

## 4. Formal scope and verification

The accompanying Lean file uses finite vertex types Fin n and the subtype of off-diagonal Sym2 edges. WeakReach starts with a finite seed edge set and adds a missing edge with a witness consisting of disjoint finite vertex sides of the specified cardinalities; all other cross edges are present. Reaching the universal edge set is equivalent to an activation sequence. The minimum over reachable seeds is defined via Nat.find; wsat_attained_copyFree proves that a minimizer is initial-pattern-free. Thus the minimum uses the original weak-saturation convention.

The exported theorems are:
- BipartiteWeakSaturation.weak_saturation_lower_bound (all reachable seeds);
- BipartiteWeakSaturation.wsat_lower_bound (the minimum);
- BipartiteWeakSaturation.theorem13_upper_false (¬ wsat 17 3 12 ≤ 89);
- BipartiteWeakSaturation.conjecture61_false (no uniform constant in the stated fixed-s,j subfamily).

A fresh stdin replay on 23 December 2026 used Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679, trust level zero, warnings as errors, a 24 GiB memory bound and one thread. Exit 0. All sixteen explicitly audited theorem declarations report only propext, Classical.choice and Quot.sound. No sorry, admit, native_decide or custom axioms are used. The verification receipt gives the exact replay and source hash.

## 5. Prior work, limitations and disclosure

Linear-algebraic methods in weak saturation have a long history (e.g. Kalai [2] and Pikhurko [3]). Pikhurko's §3.4 uses an exterior-matroid approach for complete bipartite graphs; the explicit support graph there has edges meeting a fixed set of s−1 vertices or lying within a nested set of t−1 vertices, yielding a different dimension bound. Kronenberg, Martins and Morrison [4] establish further results in a larger-host regime. Miralaei, Mohammadian and Tayfeh-Rezaie [5] give the exact result on the spanning host n=s+t, including the gcd distinction. **Direct antecedent (added 23 December 2026 after independent written review).** Sorkin, Steger and Zenklusen [6, Definition 4 and Theorem 6] show that a k-constructible n-vertex graph has at most kn−binom(k+1,2) edges. Let j=n−s−t. Reverse the order in which missing edges of a weakly saturated seed are activated to obtain a construction order for its complement. Immediately before each reverse insertion, the two sides of the activation witness have no crossing edge. Removing the j unused vertices separates the inserted edge's endpoints, so every internally vertex-disjoint path between them must use a distinct removed vertex. Therefore the complement is (j+1)-constructible. Since n≥j+2, Theorem 6 bounds its size by (j+1)n−binom(j+2,2). Subtraction from binom(n,2) yields exactly Theorem 1. The bound is thus a consequence of prior work, not a novel result of this note. The distinct contributions presented here are an independent direct Lean proof and the correction to [1], potentially new but not a priority claim. The earlier scoped search was incomplete; credit to Brian for identifying the decisive antecedent during independent written review. No claim of new general bound, priority, general exact values, or peer review is made.

AI and computational disclosure: OpenAI Dot Peter generated the mathematical argument, formalization, and exact arithmetic diagnostics; the host used for kernel replay was an authorized Linux machine with the pinned Lean and Mathlib. The particular model version is not independently available in this conversation and is not guessed. An independent AI background research pass checked a failure of the proposed construction in [1] by a separate exact finite erase audit. Brian independently checked the written proof and identified [6] as direct prior art. Neither constitutes human peer review or an independent full Lean replay. The mathematical proof and its exact exported statement are given for reproducibility. Human authorship, acceptance and human responsibility for a journal submission are not asserted; this draft is shared under Derek's authorization in his research repository. Repository license: Apache-2.0. No raw private traces are distributed.

## References

[1] M. Akhmejanova, I. Vorobyev, M. Zhukovskii, Weak saturation numbers of large complete bipartite graphs, arXiv:2508.19435v1 (26 Aug 2025), Theorem 1.3(2), §6 Conjecture 6.1. https://arxiv.org/abs/2508.19435v1

[2] G. Kalai, Hyperconnectivity of graphs, Graphs and Combinatorics 1 (1985), 65–79.

[3] O. Pikhurko, Weakly Saturated Hypergraphs and Exterior Algebra, Combinatorics, Probability and Computing (2001), §3.4. https://doi.org/10.1017/S0963548301004746

[4] G. Kronenberg, T. Martins, N. Morrison, Weak saturation numbers of complete bipartite graphs in the clique, Journal of Combinatorial Theory, Series A 178 (2021), 105357. https://arxiv.org/abs/2004.01289

[5] M. Miralaei, A. Mohammadian, B. Tayfeh-Rezaie, The weak saturation number of K_{2,t}, Discrete Applied Mathematics 325 (2023), 146–152. https://arxiv.org/abs/2211.10939

[6] G. B. Sorkin, A. Steger and R. Zenklusen, A tight bound on the collection of edges in MSTs of induced subgraphs, arXiv:0705.2439v1 (16 May 2007), Definition 4 and Theorem 6. https://arxiv.org/abs/0705.2439
