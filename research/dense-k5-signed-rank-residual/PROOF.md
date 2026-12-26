# Dense exact signed K5 with a low-rank relation or a rank-plus-structured decomposition

## One rank-constrained edge relation

Five tagged role domains have ≤n labels each, embedded in a common universe if injectivity is desired. The ten edge relations have independent signed integer weights bounded by n^O(1), with missing edges carrying weight zero. Suppose one designated pair relation L has rank at most n^ρ over the rationals, for fixed 0≤ρ<1. The exact weighted clique polynomial, with injectivity optional, is computable deterministically in

    O(n^(g(ρ)+ε)),   g(ρ)=3+ρ+(1−ρ)^2/(8(1+ρ)) < 4,

for each ε>0 in the O(log n)-bit word RAM. Optional unaries and tag-domain restrictions are allowed. This is a conditional result for arbitrary signed weights on the **other nine** pair relations; no assumption on the density or rank of those relations.

Use the all-field rectangular upper curve W of [Amanov, van den Berg and Zuiddam, arXiv:2610.30054v1, Thm. 1.2](https://arxiv.org/html/2610.30054v1). Write the designated edge relation a,b as L(a,b)=sum_λ U(a,λ)V(b,λ), r columns. Without loss rename the other labels c,d,e. Define

    P(c,d,e,λ) = sum_a U(a,λ) w_ac(a,c) w_ad(a,d) w_ae(a,e)
    Q(c,d,e,λ) = sum_b V(b,λ) w_bc(b,c) w_bd(b,d) w_be(b,e).

Fold the role a,b unaries into U,V and the others into the triangle final factor. Both endpoint sums are matrix products: row (c,d), inner a or b, column (e,λ). For example P uses X[(c,d),a]=w_ac(a,c)w_ad(a,d) and Y[a,(e,λ)]=w_ae(a,e)U(a,λ). Their shapes are n²×n times n×(n r), so they cost n^(W(2,1+ρ,1)+ε). Assembly of the inputs is O(n³) each and readout size O(n^(3+ρ)), both included. Finish by the dot product of P and Q weighted by the c,d,e triangle. All dependencies are independent or indexed correctly even with role labels reused. The W curve on sorted x≥y≥z is x+y if z(x+y)≤xy and (xy+xz+yz)^2/(4xyz) otherwise. Plugging x=2,y=1+ρ,z=1 yields g. Equivalently for δ=1−ρ, the exponent is 4−δ+δ²/[8(2−δ)] ≤4−7δ/8.

For an injective answer, use fixed-size partition Möbius inversion. The identity partition is exactly the contraction above; in each nonidentity partition there are at most four distinct blocks. Edge factors in the same block become unaries and repeated interblock factors multiply entrywise. The general weighted sum of any ≤4 block pattern (not necessarily requiring different surviving blocks to receive distinct labels) takes n^(25/8+ε), by grouping two labels and two singletons, padding missing relations by ones and unused roles by domains of size 1. The desired g≥25/8 includes this overhead. This handles nonzero diagonals without increasing the rank of L by zeroing its diagonal.

## Same-host decomposition with dense or sparse signed residual

Let A be an undirected loop-free weighted host on n vertices. Suppose supplied symmetric integer matrices L,S of n^O(1)-bounded entries satisfy A=L+S **off diagonal**, and rank_Q L≤n^ρ for fixed ρ<1. No diagonal constraint on L or S is needed. Given such a decomposition, exact signed ordinary K5 can be counted in the maximum of n^(g(ρ)+ε) time and the time for ordinary weighted K5 on the off-diagonal residual S.

On each injective five-tuple, expand the product of its ten A entries in the fixed telescoping order:

    product_i A_i = product_i S_i + sum_j (A_j−S_j) product_(i<j) S_i product_(i>j) A_i.

Only ten mixed sums occur; each uses a single designated low-rank edge and otherwise arbitrary factors. Sum the identity over injective tuples before dividing by 120. The diagonal is never used by the final all-S term. In particular:

1. **Sparse residual:** if S has M undirected off-diagonal structural edges, use the [independently replayed unrestricted exact sparse result](../sparse-k5-c10-weighted-improvement/GLOBAL.md) O(M^(2.001367+ε)) for that last term. Thus if M=O(n^(2−η)) with fixed η>2−4/2.001367 ≈.00136607, obtain strict n^(4−ε') for some ε'>0. This does not assume L and S have disjoint supports. Cancellation is allowed in A.
2. **Possibly dense residual:** suppose a supplied exceptional vertex set Z, |Z|≤n^(1−κ) for fixed κ>0, leaves 4-colorable support in S−Z (proper coloring supplied and checked). Every all-S K5 contains a label in Z even though S can have Θ(n²) unrelated signed weights. Designate the first exceptional role in a fixed role order and gate earlier roles outside Z. Group this role with one other role; group any two remaining roles together; leave one singleton. Dimensions n^(2−κ),n²,n give exponent W(2,2−κ,1)=g(1−κ)<4. Naive matrix preparation fits the W bound. For Z empty the S term is identically zero. In particular, arbitrary signed weights between four dense parts plus a block-diagonal low-rank contribution within parts meet the theorem. The same rank argument works for any supplied certificate that forces every S-K5 to contain at least one of a polynomially small set; the stated four-color certificate is verified in O(n²).

These bounds are strict subquadratic **in m** for host edge count m=Θ(n²), and still so slightly below density n²: an n^(4−c+ε) bound translates to subquadratic in m whenever m=Ω(n^(2−ξ)) with fixed ξ<c/2. No conclusion about unrestricted inputs follows. The simple C10 count inherits the same bound in m on these near-dense hosts by combining with the [previous exact signed same-input C10+132 K5](../sparse-c10-subquadratic-k5-equivalence/PROOF.md) additive O(m^(1.961+ε)) theorem.

## Arithmetic and independent limits

No factorization with huge rational entries must be provided. Check the integer decomposition identity and any coloring certificate in O(n²). The stated rational rank is a promise; checking rank modulo finitely many primes does not independently certify that rational-rank promise. Perform all contractions for a constant number of deterministic word-sized primes Θ(n), omitting the finite denominator set of fixed rational rectangular multiplication programs if necessary. Find those primes by deterministic sieving in O(n polylog n) (finitely many fixed-scale intervals suffice for arbitrarily large n). Obtain U,V by Gaussian elimination on the integer L reduced mod p, in O(n³) field operations for each prime. Finite-field rank is no larger than rational rank of integer L, since a vanishing integer minor stays zero modulo p. The arithmetic bound remains deterministic; comparison of zero for structural certificate uses integer values, not residues. Small exceptional n can be treated directly.

For all-S sparse counting use a modular version of its arithmetic circuit over the same primes or compute as a separately exact integer and take residues. All quantities reconstructed are labeled clique counts, of polynomial absolute value: at most n^5 terms, each product of ten n^O(1)-bounded entries. CRT with products above twice that bound recovers the signed original labeled answer before dividing by 120. None of the control flow discards a real integer value from a modular accident.

There is a genuine limitation on automatic integer rank-plus-residual decompositions even in the dense complete-support weighted model. Fix 0<δ,η,κ≤1. Symmetric loop-free off-diagonal weight matrices A∈{1,2}^(n choose 2) represent all 2^N independent parity patterns, N=binom(n,2). An integer rank ≤n^(1−δ) matrix L has finite-field binary rank ≤n^(1−δ); there are at most 2^(2n·n^(1−δ)) such binary matrices, since each factors as an n×r by r×n binary pair. Sparse S of ≤n^(2−η) off-diagonal edges has at most 2^o(n²) possible binary values by the binomial support estimate. Thus almost all complete-support A of these weights lack this small integer rank+sparse representation. Likewise for the four-color+small modulator condition: for each Z and coloring, within-class off-diagonal entries of A agree mod 2 with L; at least (n−|Z|)^2/8−O(n)=Ω(n²) independent bits are thus pinned. Even allowing 5^n choices of exceptional membership/color and 2^o(n²) rank patterns leaves almost all A excluded. These are existence obstructions for **integer decompositions with the displayed parameters**, not arithmetic lower bounds or rejection of some other dense algorithm.

## Benchmark and provenance

Standard dense weighted grouping 2+2+1 has W(2,2,1)=4 and constructs an n²×n² compatibility relation. The designated low-rank edge above instead lowers the wider dimension in two endpoint-triple products; it does not depend on coordinate-swap expansions or their per-mask entropy charge. The special case rank one is the standard missing-edge K5−e weighted contraction with endpoint unaries; batching all ranks into one rectangular axis gives the nearly-linear dependence in the rank exponent. No novelty or priority claim for rank-one or rank-factored contraction as a general technique.

[Vassilevska Williams–Zamir, arXiv:2611.09764v1, §6](https://arxiv.org/html/2611.09764v1#S6) report an earlier dense **detection** speedup for K5 over omega(2,1,2) without specifying the algorithm there. This note neither reproduces that detection result nor gives an unrestricted exact weighted bound. [Jabal Ameli–Mohrin–Nederlof, arXiv:2611.24750v1](https://arxiv.org/html/2611.24750v1) give a different exact **unweighted K6** algorithm with logarithmic space; no claim relative to that model. Both predecessor bounds are linked above and independently replayed. No Lean formalization.

## Replay

Run `sh replay.sh` for exact coefficient, partition, signed telescoping, and residual-modulator controls. This verifies the identities and stated exponent charges, not practical performance.
