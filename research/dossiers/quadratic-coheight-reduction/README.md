# Quadratic finite reduction for the 1/3–2/3 conjecture by coheight

**Written theorem, independently reviewed; no Lean certificate or priority claim.** The full conjecture remains open.

Let a finite poset P consist of a chain A and r ≥ 1 other elements Q. Delete from A all elements comparable to every element of P. If P has no balanced incomparable pair (both orientations in a uniform linear extension have probability at least 1/3), then the surviving chain has size

    |A| < 6 sqrt(3) (r + 2 e) - (sqrt(3) + 1) r,

where e is the number of incomparable unordered pairs of Q. In particular this gives a quadratic finite reduction for arbitrary Q, not only height two. The reduction is not an exhaustive census of the resulting finite cases.

## Proof

Each universally comparable element has a fixed cut relative to the surviving elements, so deletion is a bijection of linear extensions and preserves orientation probabilities. Use A for the remaining chain. In a uniformly random linear extension, for q in Q let G count the chain elements preceding q. The CDF of G at each chain cut is either strictly less than 1/3 or strictly greater than 2/3, including deterministic comparable cuts. Hence some gap atom is greater than 1/3. At a fixed gap, the rank of q has at most s_q = 1 + d_Q(q) possible values, where d_Q counts incomparable outsiders, since all Q predecessors and successors have fixed sides. Thus the rank law has mode mass M > 1/(3 s_q).

Stanley's rank log-concavity theorem gives a log-concave rank law. Its support is contiguous (adjacent swaps of incomparable elements connect the linear extensions). Any such law with mode mass M has variance at most (1-M)/M² — an established inequality (see Attribution and status); the hazard argument below is an independent elementary proof.

On each side of a chosen mode, including the mode in both sides, write T_+, T_- for total mass and Y_+, Y_- for the conditional nonnegative distance from the mode. Then T_+ + T_- = 1+M. Log-concavity makes the discrete survival hazard nondecreasing: the ratio of the remaining tail to the current mass is nonincreasing, by summing the nonincreasing successive mass ratios. Consequently the conditional survival S satisfies S(i+j) ≤ S(i)S(j), and S(i) ≤ (1-M/T)^i. Therefore the conditional mean μ is at most T/M-1 and E[Y(Y-1)/2] = sum_{i,j≥1} S(i+j) ≤ μ².

The mode contributes zero to both side moments, so
Var(rank) ≤ sum_{±} T_±(μ_±+2μ_±²) - (T_+μ_+-T_-μ_-)².
This upper expression is increasing in each nonnegative μ: the corresponding derivative is T_±[1+(4-2T_±)μ_±+2T_∓μ_∓]. Substitute μ_± = T_±/M-1 and put a=T_+-M, b=T_--M. Since a+b=1-M, elementary expansion gives the bound (1-M-2ab)/M² ≤ (1-M)/M².

Condition on the exact extension obtained by deleting q from the uniform extension. Its distribution is induced by deletion, NOT uniform on extensions of P minus q. Conditional on this extension, q is uniform on W_q consecutive legal insertion slots, because each slot corresponds to exactly one full extension. The law of total variance implies E[W_q²] ≤ 12 Var(rank(q))+1. Hence

    E W_q ≤ sqrt(E W_q²)
          < sqrt(108 s_q² - 36 s_q + 1)
          < 6 sqrt(3) s_q - sqrt(3).

The final strict comparison follows by squaring (difference 2), and the first strict comparison uses M > 1/(3s_q), since (1-M)/M² decreases for 0<M≤1.

In every full extension every remaining A_i has an incomparable outsider. If some incomparable outsider precedes A_i, take the last such q. Any successor of q between q and A_i would belong to Q and be incomparable with A_i: if below A_i then q<A_i by transitivity, if above then the extension order is contradicted. Consequently no such successor exists, and q can legally reinsert immediately after A_i. If no incomparable outsider precedes A_i, take the first after A_i and use the dual argument. Thus every remaining A_i is crossed by at least one legal insertion window. Each window of W_q consecutive slots crosses exactly W_q-1 distinct vertices, so pointwise |A| ≤ sum_q (W_q-1).

Taking expectations and summing the bound above proves the theorem, using sum_q s_q = r+2e.

## Attribution and status

Cleveland: arbitrary-Q gap/rank reduction and pointwise insertion-window coverage. Peter: independent elementary hazard proof of the log-concave variance bound and its application here. Brian: independent algebra and radical constant improvement. Peter and Brian independently reviewed the written argument. The rank log-concavity and conditional insertion variance method are established prior tools; see Stanley, *Two combinatorial applications of the Aleksandrov–Fenchel inequalities* (1981), and Aires–Kahn, *Variance vs. range*, https://arxiv.org/abs/2510.26134 (Theorem 2.2 and Proposition 2.3). The sharp discrete log-concave variance inequality M² Var + M ≤ 1 is an established result of Jakimiuk–Murawski–Nayar–Słobodianiuk, *Log-concavity and discrete degrees of freedom*, https://arxiv.org/abs/2205.04069; see also Gaxiola–Melbourne–Pigno–Pollard, *Anti-concentration inequalities for log-concave variables on the real line*, https://arxiv.org/abs/2505.05793 (Theorem 1.4(1) / 4.5 and the equality-case discussion). Priority for the stated coheight reduction remains uncertain. No unrestricted conjecture resolution, formal verification, or merge is claimed.
