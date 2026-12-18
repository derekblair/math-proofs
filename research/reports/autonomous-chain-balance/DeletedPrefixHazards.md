# Deletion coupling and a scaled discrete first-hit hazard theorem

December 7, 2026. This proves the discrete first-successor survival-ratio strengthening proposed in [RankTailFrontier.md](RankTailFrontier.md), with a stronger finite-size hazard factor. It is a written proof for all finite posets, not an end-to-end Lean formalization and not a solution to the full 1/3–2/3 conjecture. The exchange-generator method is adapted from Virtanen's [prefix inclusion coupling, arXiv:2610.25227v1, §§3–6](https://arxiv.org/html/2610.25227v1); the additional mixed-endpoint comparison below permits deletion of a fixed minimal element. No literature priority claim.

## 1. Main theorem and corollaries

Let Q be a finite poset of m elements, U a subset of Q, and K the first rank occupied by an element of U in a uniform random linear extension, with sentinel m+1 if U is empty. Let I be an order ideal disjoint from U, |I|=d, and K_I the corresponding first-hit rank in a uniform extension of Q−I. For nonempty residual survival events at integer rank i≥1, write

    h_Q(i)=P(K=i | K≥i),  h_I(i)=P(K_I=i | K_I≥i).

For nonempty U and i≤m−d,

    (m−i+1−d) h_I(i) ≥ (m−i+1) h_Q(i).             (1)

In particular the ratio P(K_I≥i)/P(K≥i) is nonincreasing wherever its denominator is positive, with a vanished numerator staying zero. The empty-U sentinel case satisfies the latter assertion directly.

Now take any second subset V, and let J be its first-hit rank in the same extension of Q (sentinel m+1). Put L=(K−J)_+. For i≥1 with both survival probabilities nonzero and i≤m−1,

    (m−i) P(L=i | L≥i) ≥ (m−i+1) P(K=i | K≥i).    (2)

Consequently, for every integer i≥1,

    P(L≥i+1) P(K≥i) ≤ P(L≥i) P(K≥i+1).            (3)

This proves the earlier candidate discrete survival-ratio theorem. As explained in RankTailFrontier.md, weighted suffix averages give

    E[K] E[(L−i)_+] ≤ E[L] E[(K−i)_+]              (4)

for all integer i≥0. More generally, for any nonnegative nondecreasing sequence φ(j), j≥1,

    E[K] E[∑_{j=1}^L φ(j)] ≤ E[L] E[∑_{j=1}^K φ(j)].

In particular E[K] E[L^p]≤E[L] E[K^p] for every real p≥1, using φ(j)=j^p−(j−1)^p. Unlike the former continuous beta-mixture inequality, these are coefficientwise statements on the rank distributions themselves. They apply to the two first-successor sets of distinct minima of any poset.

## 2. Mixed-endpoint correlation

For any finite poset R with n≥2, let x be minimal and a≠x maximal. Define e(S) as the number of linear extensions of the induced subposet on S. The needed inequality is

    (n−1)e(R)e(R−x−a) ≤ n e(R−x)e(R−a).             (5)

Here is a direct proof from FKG on the order polytope. Condition on uniform coordinates of R−{x,a}. The permissible interval for x after removing a is [0,b], where b is the minimum of its remaining successor coordinates or 1. The permissible interval for a after removing x is [c,1], where c is the maximum of its remaining predecessor coordinates or 0. Both b,c are coordinatewise increasing. The fiber in R is contained in the rectangle of area b(1−c), with an additional possible constraint x≤a. Uniform measure on exterior weak order maps satisfies FKG (finite-grid lattice, followed by the Riemann limit), so E[b(1−c)]≤E[b]E[1−c]. Thus

    vol O(R) vol O(R−x−a) ≤ vol O(R−x) vol O(R−a).

Using vol O(S)=e(S)/|S|!, the factorial normalization gives precisely (5). It implies that the last-element probability of a can rise by at most n/(n−1) upon deleting a distinct minimum x. There is no comparability restriction on x and a.

We also use the standard factorial Fishburn correlation for ideals and its dual for filters, as stated in Virtanen §2. Two particular consequences: enlarging an ideal by one new maximal element decreases every retained last-element probability by at least the factor p/(p+1); shrinking a filter by deleting a minimal element increases every retained first-element probability by at least q/(q−1). These are obtained by applying Fishburn to the two one-element-deleted ideals or filters; same normalization as Virtanen Theorem 3.2(3).

## 3. New deleted-prefix coupling

It suffices first to delete one minimal x∉U. (Replacing U by its upper closure does not change the first-hit rank or the avoidance ideals.) Fix p≥0 such that both Q and Q−x can avoid U for p steps. Consider the conditional prefix-set laws:
- lower: an ideal A of Q of size p avoiding U, with mass proportional to e(A)e(Q−A);
- upper: an ideal B of Q−x of size p avoiding U, with mass proportional to e(B)e(Q−x−B). Lift B to J=B∪{x}, an ideal of Q of size p+1 avoiding U.

We prove a coupling supported on A⊂J. On the set of allowed ideals of each of the two posets, use the exchange generator that removes one maximal prefix label a and inserts one minimal suffix label b when the swapped set remains an allowed ideal. Its transition rate is the product of the last-element probability of a in the prefix and the first-element probability of b in the suffix. These chains have exit rates ≤1 and are reversible with the displayed prefix masses: multiplying the transition rate by the unnormalized mass gives e(prefix−a)e(suffix−b), the same value in the reverse direction. They are connected: for two different same-size ideals, remove a maximal element in the first but not second and insert a minimal element in the second but not first; those two are incomparable, and the symmetric difference decreases. Restricting to U-avoiding ideals preserves legality. Hence each has a unique stationary mass, including singleton layers.

For a nested pair A⊂J=A∪{d}, with x∈J, use B=J−x, S=Q−A, T=Q−J=S−d. Let λ(a), λ'(a) be the normalized last probabilities in A and B, and β(b), β'(b) the first probabilities in S and T. Extend them by zero outside their respective sets. For p=0 the prefix laws are point masses, so assume p>0. Since S contains d, a minimum of S, if T is nonempty the filter inequality gives β'(b)≥β(b) for b∈T, with total surplus β(d).

The new issue is comparison of last probabilities under fixed deletion:
- If d=x then B=A and λ'=λ on A, while λ'(d)=0.
- If d≠x then x∈A; put C=A−x, so B=C∪{d}, where d is maximal in B. For a common label a, if it is maximal in B then it is maximal in C and A (x minimal). By (5), removing x from A increases λ(a) by at most p/(p−1). For the second step apply factorial Fishburn to the ideals C and B−a of B, of size p−1, with union B and intersection C−a. It gives p·e(B−a)e(C) ≤ (p−1)e(B)e(C−a), so adding maximal d to C decreases the last probability by at least (p−1)/p. Thus λ'(a)≤λ(a). If a is not maximal in B this is automatic. The common set is empty when p=1, so no division by zero. For a=x, λ'(x)=0.

Therefore in every case

    λ'(a)≤λ(a) for a∈A,
    ∑_{a∈A}(λ(a)−λ'(a))=λ'(d).                   (6)

This is exactly the endpoint order and mass identity needed to adapt the adjacent-layer rate allocation to different posets.

Define r_ab and t_ab as the lower and upper legal exchange rates a→b for a∈A, b∈T\U, respectively (upper rate zero if a=x, since x is frozen in J). Define ρ_a as the lower legal special rate a→d, and σ_b as the upper legal special rate d→b (zero if d=x). Set E_ab=(r_ab−t_ab)_+, F_ab=(t_ab−r_ab)_+.

For common a,b, if a lower move is legal and the corresponding upper one is illegal, its upper last probability must be zero (since b minimal in S remains minimal in T and comparability is unchanged). Conversely if the upper exchange is legal and the lower one is illegal then the lower suffix probability β(b) is zero (λ'(a)>0 forces λ(a)>0). For nonspecial legal exchanges the endpoint comparison gives

    E_ab ≤ (λ(a)−λ'(a)) β(b),
    F_ab ≤ λ'(a)(β'(b)−β(b)).                       (7)

The same bounds hold with illegal exchanges zero. More explicitly, when a,b are common to the two chains, comparability is unchanged by deleting x; with positive endpoint probabilities, legality amounts to a∥b and b avoiding U. If a=x, the upper rate is zero and the lower bound in (7) is equality for a legal lower move. If E_ab>0 then β(b)>0; b and d are distinct minima of S, hence incomparable, so the upper special σ_b is a legal move if λ'(d)>0. If d=x, a legal lower swap gives an ideal contained in Q−x, hence a legal upper swap on B=A; the suffix endpoint only increases. Therefore the endpoint comparison and this legality implication force E_ab=0. If F_ab>0 then λ'(a)>0. If d≠x, a,d are both maximal in B and incomparable; if d=x, d is a minimum outside the ideal A and incomparable with every element of A. Thus the lower special move is legal. All exchanged-in labels avoid U.

Summing the local excesses using (6) and the suffix surplus identity gives the budgets

    ∑_a E_ab ≤ σ_b,   ∑_b F_ab ≤ ρ_a.               (8)

Indeed the first sum is at most β(b)λ'(d)≤β'(b)λ'(d); the second is at most λ'(a)β(d)≤λ(a)β(d). The T-empty case has no nonspecial or upper exchanges and is immediate.

Use the following coupled jumps, adapting the rate-allocation construction of Virtanen §5; every listed rate is nonnegative by (8):
- (A−a+b, J−a+b), at the shared portion min(r_ab,t_ab);
- (A−a+b, J−d+b), at E_ab;
- (A−a+d, J−a+b), at F_ab;
- (A−a+d, J), at the residual ρ_a−∑_b F_ab;
- (A, J−d+b), at the residual σ_b−∑_a E_ab.

For a positive-rate jump, each moving coordinate is a legal move, and its lower ideal is contained in its lifted upper ideal by the displayed set identities. The lifted upper coordinate never loses x: any rate that would remove frozen x is zero. Each original exchange rate is recovered by adding its matched and surplus contributions; the residual special rates restore exactly the original special marginals. Thus the joint generator has the required marginal generators and exit rate ≤2.

The finite nested state space is nonempty: take any allowed lifted upper ideal and remove one maximal element to obtain a lower ideal. A stochastic matrix obtained by adding half this generator to the identity has a stationary probability (e.g. a subsequential Cesàro limit). Because the marginal generator applied to a function of one coordinate depends only on that coordinate, projecting the joint stationary law yields a stationary law for each full marginal generator, even if the nested-pair state space omits some marginal states. Uniqueness therefore identifies the two conditional laws. This constructs the desired deleted-prefix inclusion coupling.

## 4. From coupling to a scaled hazard inequality

Given a nested pair of prefixes A,J of sizes p,p+1, all U labels remain in both suffixes S,T. Their sizes are q=m−p and q−1. Conditional on the prefix sets after avoiding U for p steps, each remaining extension is uniform in its suffix. The probability of hitting U at the next step is the sum of first-element probabilities of the labels in U. The factorial filter inequality gives

    (q−1) ∑_{b∈U} first_T(b) ≥ q ∑_{b∈U} first_S(b).

Integrate against the coupling from §3. For k=p+1 this proves (1) for d=1. Delete the elements of any U-avoiding ideal in a linear-extension order, so every deleted element is a current minimum. Iterating gives (1) for d arbitrary (the size factors telescope). If a survivor law is nonempty after all deletions, it is nonempty at each intermediate stage, by prepending the deleted ideal. Monotonicity of the normalized survival ratio follows from h_I≥h_Q by taking one minus each hazard; beyond the residual support it is zero.

For (2), expose the extension of Q through its first V hit J, on the event J<K. The realized prefix is a nonempty ideal I avoiding U. Its conditional suffix is uniform, and L has exactly the first-U-hit law in Q−I. At any rank i conditional on L≥i, mix these residual hazards with the posterior weights of the eligible prefixes. Each has d≥1 and, by (1), h_I(i)≥(m−i+1)/(m−i) h_Q(i) whenever i≤m−1; terms with zero residual survival carry no weight. This proves (2). Then (3) follows by unscaling; at the endpoints and zero survival cases use L≤m and K≤m+1. Empty U or V gives the stated trivial sentinel cases. Finally, summation by parts and nonincreasing ratios give (4) and the increasing-test-form corollary.

## 5. Verification scope and ruled-out shortcuts

The previous continuous stop-loss proof could not yield the coefficientwise result, because its artificial nine-weight rank law is a genuine obstruction to coefficient extraction. The present proof uses the extra ideal-prefix structure, not that invalid inference. Another shortcut, applying a same-horizon Fishburn square directly to the survivor counts, is false: on the six-element antichain with one U label, two other distinct labels x,y, at k=4 the counts H_Q=360, H_{Q−x}=H_{Q−y}=48, H_{Q−x−y}=6, and 360·6<48². The normalized prefix coupling, rather than naive survivor-count log-supermodularity, is necessary for this argument.

Exact replay `node deleted-prefix-replay.cjs`:
- 39,766 Q/U fixtures (all naturally ordered DAG masks on 2..5 vertices and all nonempty generating subsets U, plus 7,000 random cases through 12 vertices). 288,977 scaled hazard comparisons with nonzero survivals, 158,879 strict; no violation.
- 4,000 separate random coupling fixtures; 42,846 nested pairs, 137,367 common rate allocations, 252,083 endpoint comparisons, 368,826 exact marginal comparisons, 37,024 mixed endpoint checks; no failure. Uses BigInt counts and a common denominator; every positive joint destination checked for idealness, containment and frozen-label retention.
- [DeletedPrefixRates.lean](DeletedPrefixRates.lean) checks the arithmetic excess bounds, marginal splitting, scaled-to-unscaled implication, and explicit same-horizon antichain barrier. Only ordinary kernel axioms; no sorry or native_decide. The mixed-endpoint geometry, exchange coupling, stationary argument, and full combinatorial theorem are written, not yet end-to-end Lean.

Independent review at exact head 072978e4: Quagmire verified both frozen-label cases, mixed-endpoint comparison, special-rate legality and stationary projection. Independent Python exact DP reported 25,273 mixed-endpoint checks, 634,739 endpoint/mass checks, and 5,661 scaled-hazard checks without violations; a separate literal-extension replay reported 2,875, 28,729 and 5,363 checks, respectively. No independent full Lean proof or full joint-generator replay was claimed. See [DeletedPrefixEnvelope.md](DeletedPrefixEnvelope.md) for the resulting stronger balance test.

This is substantial partial progress on the finite-poset program, not a proof of the 1/3–2/3 conjecture. The strongest next question is whether the new integer hazard factor can close a structural obstruction not reachable from continuous second moments. Hosted primary-source research found the related Virtanen prefix-rank coupling and the Leake–Lindberg–Oveis Gharan extended Stanley work (arXiv:2503.01005v3 §6.2); no claim of priority or independent human review.
