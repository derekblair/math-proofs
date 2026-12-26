# Effective mixed-cofactor tail with class-four central derived defect two

Let g(m) be the number of group isomorphism types of order m. Fix c∈{15,21} and put n₀=a−2 if c=15, n₀=a−3 if c=21. In the nonsoluble groups G of order c·2^a, put N=O₂(G). Count the union of these three sets of groups:

1. N is metabelian;
2. 7 log₂|N′|≤log₂|N|;
3. N has nilpotency class exactly four and |N″|=2.

For every n₀≥1273 this union has cardinality strictly below g(2^(a+4))/4 for c=15 and g(2^(a+5))/4 for c=21. In other words the thresholds are a≥1275 and a≥1276, respectively. No new finite group enumeration, new coverage below these thresholds, or claim about all nonsoluble groups is made here. Prior exact all-height and finite-range subfamilies are unaffected, including the earlier metabelian scopes. This is a written proof and exact finite control, not an end-to-end Lean theorem.

Dependencies: the frozen all-metabelian-tail addendum, proof SHA-256 5b108bec340abed99d596e6ef6b163633cf44d3d375f6fced2fc09dbfc0717f6, manifest ae06e1fd02ee589e13e777e94516b89bd6be40e0fc715e6f98734f5f5ca80ed7. Its underlying mixed-class2 marked extension and receiver proof has manifest efecbef8ade0554ba5fbb3ebb9a585084b4a8a17f6d20dc5fb09ffcb4ba79e2e. We use the four fixed quotients, normalized cyclic basis of A=N/N′ with odd-action marker, extension factor, Gaussian domination of arbitrary abelian 2-group subgroup counts and the receiver. Only the class-four new tranche is encoded below. For primary context, [Herzog Theorem 1(A,B)](https://www.sciencedirect.com/science/article/pii/0021869368900884/pdf#page=1) supplies the narrow quotient reduction; [Li–Qiao v3 §15](https://arxiv.org/html/2610.14509v3#S15) gives broader eventual comparisons by other methods. No priority for eventual domination is asserted.

## 1. Fix the kernel parameters; lift the derived subgroup itself

For a fixed quotient H=G/N denote the local log order of N by n (thus n is n₀ or n₀−1). Set W=N′, L=γ₃(N), D=[W,W], d=d(N), w=log₂|W|, and let bar denote quotient modulo D. Write w′=w−1=log₂|bar W| and k′=log₂|bar L|. We have D≤γ₄(N)≤Z(N) by the standard lower-central commutator inclusion [γ_i,γ_j]≤γ_(i+j), but do not require D=γ₄(N). Also [W,L]=1 since the class is four. Thus bar W is abelian, and the alternating pairing on W takes values in D and factors through W/L. It is bilinear by centrality of the commutators. The group W/L is abelian of order 2^(w′−k′), so specifying the pairing costs at most binom(w′−k′,2) bits: choose a generating tuple of at most w′−k′ elements, then the alternating pairing is determined by off-diagonal entries. This statement needs no exponent-two hypothesis on W/L.

For each abelian type bar W fix a realization and canonical cyclic basis. Once the subgroup bar L is marked, count W as a marked central C2 extension of this bar W: choose a lift of each element of the cyclic basis, then the above pairing and one bit per cyclic-basis power determine W. This holds even for mixed exponents and even if bar L is not spanned by a subset of that basis: pairings of basis elements are found by their actual images in W/L. The resulting presentation sorts modulo the central D and has at most 2|bar W| elements; any actual realization has exactly that order. There are at most w′ cyclic generators, so this adds

    w′ + (w′−k′)^2/2

bits to the count, beyond the abelian partition choices and the bar L marker. A deterministic set-theoretic section bar W→W is fixed once the realization W and its projection are fixed; it need not be a homomorphism.

## 2. Projected actions and relative lift constraints

Lift the normalized cyclic basis of A to x_1,…,x_d in N, and let α_i be conjugation on W. On bar W the automorphisms commute because all x_i commutators lie in W and conjugation by W acts trivially on bar W. Set f_i=bar α_i−1, λ=max_i log₂|im f_i|, and μ=min(λ,w′/2). The f_i products vanish sufficiently far by the lower-central series, and their images generate bar L. In more detail, the sum of images is invariant under every recorded operator (operators commute); modulo that sum all x_i act trivially, as does W, hence it contains [N,W] modulo D. The reverse containment follows from f_i's definition. Consequently the sequential image/growth argument in the frozen all-metabelian-tail proof applies verbatim to the quotient actions and bar L. Its precise upper log count is

    d μ(w′−μ) + λ k′ + (k′w′−k′²/2) + 6d + n + 2.

For clarity, that argument marks each image subgroup C via its intersection with the prior sum B and its image modulo B, not via a hypothetical direct decomposition in mixed exponent. If complements to B/(C∩B) in the prescribed abelian preimage exist, choose one as a reference; every other complement is the graph of a homomorphism into B/(C∩B). The finite Gaussian bound on both subgroup choices therefore holds without a splitting assumption on arbitrary pairs. Adding the above cost of W itself reduces the two structural quadratics to w′²/2, by

    (k′w′−k′²/2) + (w′−k′)^2/2 = w′²/2.

We next count the N power and commutator words and the lifts α_i. Define the ordered words b_ij=x_i x_j (x_j x_i)^−1 in W, so b_ji=b_ij^−1. Sorting x_i x_j x_t in two orders gives the exact relation in W

    b_ij α_j(b_it) b_jt = α_i(b_jt) b_it α_t(b_ij).                (1)

Terms are in the displayed order; no commutativity of W is used here. Reducing modulo D and using additive notation gives f_t(bar b_ij)=f_j(bar b_it)−f_i(bar b_jt). For a fixed maximal-image pivot t (take first such index), choice of projected t-spokes then saves λ bits on every projected pair not involving t, except any pairs intentionally exempted below. The central choice of each actual b remains a full one bit.

On W, two lifts α and β of the same projected automorphism differ by the function u↦β(u)α(u)^−1∈D. Centrality makes this a homomorphism, and both automorphisms fix D since |D|=2. The difference therefore factors through bar W; fixing one lift bounds all lifts by the size of the relevant Hom(bar W,D). In (1), every b occurs once on each side and α_i fixes D. Replacing any chosen representative by its product with any element of D multiplies both sides by the same central element. Thus (1), as a condition on the α_i, depends only on the projected commutator words and the chosen W law. In particular its action-lift saving is not contingent on any extra information stored in the central relator bits.

For n≥1024 and d≥n/6, take s minimal with q=binom(s,2)≥d+w′, and let T be the first s indices in the normalized basis (no choice charge). We prove s≤d in §3. Define B₀ to be the subgroup of bar W generated by the projected b_ij for unordered pairs internal to T. Mark B₀ of log order ℓ at cost ≤ℓ(w′−ℓ)+2. Choose all q internal projected relators in B₀, which saves (w′−ℓ)q bits from the unrestricted projected relator count. Fix the projected t-spokes first wherever not already chosen; the projected rank-saving relation remains available at least for binom(d−1,2)−q other pairs. We do not claim a projected rank saving on any internal pair, avoiding double credit even when t belongs to T.

For i∈T, the lifts α_i cost at most s w′ bits. For an index t₁ outside T, (1) with i,j in T forces α_t₁(b_ij) once the projected arrays and the two core actions α_i,α_j are fixed. Formally choose canonical representatives of the three projected b values in each equation. Multiplying by their actual central lift factors would leave its truth value unchanged. Thus for any two solutions for α_t₁ their difference homomorphism vanishes on B₀, giving at most 2^(w′−ℓ) choices. These restrictions may force nonexistence and we only claim an upper bound. Over all noncore indices their cost plus the nonconstant part of the B₀ marker is at most (d−s+ℓ)(w′−ℓ), which is paid by the q internal pair choices. The count remains valid conditioned on all preceding choices (including W and the projected actions), without combining any two savings on the same coordinates.

All d power words and binom(d,2) commutator words over W cost w d(d+1)/2 bits before explicit savings. The final arrays, actual automorphisms of W, and the A model determine N up to isomorphism: impose the specified W law, actions by x_i, and the powers and pair relators on the cyclic basis lifts of A. Since those actions are automorphisms, W's image is normal; the quotient is an abelian group of order at most |A|. The presentation has at most |W||A| elements and surjects onto each realized N of that exact order. Counting infeasible or duplicate arrays only increases the bound. No assertion is made that the lifted automorphisms commute on W.

## 3. Quantitative envelope for the new tranche

For fixed H and n≥1024 the number of class-four |N″|=2 cases is at most

    (n+1)^7 · 2^[2n³/27 + 5n²/6 + sqrt(2) n^(3/2) + (45/2)n + 4].     (2)

We verify all terms. The frozen extension lemma gives per-kernel marked weight ≤2^(dn+3n), using |GL(d,2)|≤2^(d²), even though W is nonabelian. The abelian type partition for bar W and the normalized A profiles contribute ≤2^[3(n−d)](n+1)^2. Combining +6d+n from the sequential action count, and +3n from extensions, gives 9n+3t, where t=d−2n/3. The remaining discrete parameters w,d,k′,λ,ℓ add ≤(n+1)^5. The constant four is two bits from the bar L marker and two from the B₀ marker.

In the high-d case, d+w′≤n−1. Minimal s gives s≤ceil(sqrt(2n))+1≤sqrt(2n)+2, so s≤d for n≥1024 using sqrt(2n)≤n/20. Minimality also gives q<d+w′+s−1≤n+s−2≤n+sqrt(2n)≤21n/20. Hence with C=binom(d−1,2),

    M=k′+q ≤ (41/20)n−d ≤ C.

The final inequality follows from d²−d+2≥(41/10)n, since d≥n/6 and n≥1024. In the sum λ k′−λ(C−q)=λ(M−C), replace λ by μ only because the coefficient is nonpositive. Using w′≤n−d, the remaining rank objective is at most d μ(b+u−μ), where b=n−3d/2 and u=1/2+(41/20)n/d. Completing the square and writing b_+=max(b,0) bounds it by

    (d/4)b_+² + (d/4+(41/40)n)b_+ + (5503/800)n.

Indeed the residual d u²/4 is d/16+(41/80)n+(41/20)²n²/(4d) ≤ (5503/800)n using d≥n/6. This explicitly absorbs the dropped q projected swaps. The other squared terms satisfy w′²/2≤(n−d)²/2. The raw word and extension terms outside the linear charges contribute cubic .5 d²(n−d) and quadratic .5 d(n−d)+dn. The costs of W lifts not yet included are w′≤n for cyclic powers and s w′≤sqrt(2)n^(3/2)+2n for core automorphism lifts.

For t≤0 the cubic term after adding (d/4)b_+² is d(2n−d)^2/16≤2n³/27−nt²/8 (the exact remainder is t³/16). The quadratic including the rank cross term is ≤5n²/6−(103/80)nt−(3/8)t²: before adding the rank cross term the quadratic was 5n²/6+(n/2)t. Completing the shear against −nt²/8 costs ≤(10609/3200)n, dropping the nonpositive +3t. The total linear allowance is 12+5503/800+10609/3200<45/2. For t≥0 the b_+ terms vanish; the cubic loss is t²(n+t)/2≥nt²/2, and the quadratic and +3t contribute shear (n/2+3)t above 5n²/6. Its completed cost is ≤n/2 for n≥1024. This fits the same linear allowance.

If d<n/6, do not choose a core or claim either type of swap saving. The elementary cost of all lifts α_i is at most d w′, instead of s w′. Combine the W pairing charge with the bar L and action-growth term just as above. The remaining rank and raw leading cubic are bounded by .5d²w+.25dw²≤d(n²−d²)/4≤(35/864)n³. The raw quadratic is ≤n²/4, λk′+w′²/2≤(3/2)n², and action lifts cost ≤n²/6, so the quadratic is <2n². The linear and power terms are at most 10n. Since (2/27−35/864)·1024>2−5/6, this fits (2). We may use the same seven polynomial factors even though ℓ is not needed on this branch.

## 4. Single joint quarter; no finite-window inference below cutoff

The all-metabelian-tail dependency bounds each old tranche per H separately by an envelope dominated by (2) for n≥1024. We apply a three-term union bound per quotient, not three separate quarter comparisons. There are at most six terms, using monotonicity of (2) to bound the n₀−1 quotient by n₀. Overlap with the old small-derived category is harmless in that union estimate; no older bound contributes an additional category. We upper-bound log₂6 by 3.

The frozen dyadic receiver, in both cofactors, has log lower at least 2n₀³/27+8n₀²/9+(7/3)n₀−4. Write x=n₀. The log gap between the receiver and our six-term upper is at least

    x²/18 − x sqrt(2x) − (121/6)x − 11 − 7 log₂(x+1).

For x≥1273 use sqrt(2x)≤101/4+2x/101, from a square, and log₂(x+1)≤11+(x−1273)/800. The logarithm inequality follows from 1274<2048 and 1275^800<2·1274^800, since consecutive ratios decrease. The resulting rational quadratic is strictly above two at 1273, increases on integer x≥1273 (positive leading term, positive first difference at 1273), and is checked using BigInt. This proves the joint strict quarter inequality. No cofactor case below x=1273 is implied by this cutoff calculation; earlier verified all-height subtranches and finite windows remain separate.

Replay with node control.js | diff -u REPLAY.log - and sha256sum -c SOURCE.sha256, after naming the proof PROOF.md. Besides rational scalar bounds the control uses actual UT5(F₂) matrices with nonabelian W and |[W,W]|=2: it checks the full ordered swap on independently toggled central relator representatives, and checks the exact quotient-hom lift count for all four choices of the external index. It neither audits the predecessor catalogue nor presumes that the toy matrices exhaust class-four kernels.
