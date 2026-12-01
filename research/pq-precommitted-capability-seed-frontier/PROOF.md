# Public seed choice with a precommitted capability: a sharp abstract frontier

This is a post-establishment information-theoretic result, not a KEM, cryptographic API, deployment prescription, or estimate of real-world endpoint leakage. It sharpens the public-candidate seed bound in [the #250 secure submodel](https://github.com/derekblair/math-proofs/pull/250) and gives an explicit matching-order obstruction under only two-universality. No new assumption about ML-KEM is made.

## Timing and exact policy premise

1. Endpoints hold a shared classical raw X. Any admitted raw leakage ends, leaving quantum E and a classical authenticated record T. The whole classical-quantum state XTE has H_min(X|TE)≥k. T can correlate with X or E; this is already charged.
2. A public candidate list L=(s_1,...,s_Q), independent of XTE, is disclosed. Each candidate is marginally uniform over the same indexed two-universal family; the upper bound does not need mutual seed independence. The trusted policy's allowed branch effects are fixed by t **before** this disclosure, not selected to fit L.
3. Depending on t and L an untrusted scheduler may propose or adaptively route based on its side information. The entire selection stage, including any visible intermediate transcripts and quantum remainder, is one instrument with accepting maps M_(i|t,L) and remaining abort outcomes. No new X-dependent information beyond the existing side system is delivered, and no output or key-dependent confirmation is observed before binding. Assume the trusted endpoint guarantees the operator inequalities

       M_(i|t,L)^†(I) ≤ α_(i,t) I,          α_(i,t)∈[0,1],

   for **every** list under consideration. Optionally the sum of nonabort effects is ≤β_t I. If no such additional cap is established take β_t=1. Operator domination requires the bound for every quantum input state; checking only a probability on today's source is not enough. A crude physical derivation is a trusted independent choice of one of K disjoint index groups followed by free scheduling only inside that group; every effect is then at most I/K.
4. Compute exactly one m-bit block h_s(X) after binding; never reset and never grant new raw-state access on the same source. The ideal keeps the same T,L, index, remainder and abort, but replaces the accepted block by an independent uniform m-bit string. Subsequent approved slice release is a common real/ideal channel only if it accesses the sealed output and the public policy state, not raw X, and grants are equivalent in both worlds.

Write A_t=Σ_i α_(i,t). The unconditioned real/ideal distance, including abort, is at most

    min{1, (1/2) sqrt( 2^(m−k) · E_actual[β_T A_T] )}.

A menu I_t of cardinality K_t committed before the list forces α_(i,t)=0 outside it and allows α_(i,t)=1 inside it. With β=1 the cost is the actual mean menu size E[K_T], not the global list length or the largest menu. A fixed choice independent of the candidate values gives A_t=1. Effect caps and authenticated menus are different from signing the final chosen index: the signature alone certifies its provenance, not how it was selected. Even a unique deterministic authenticated choice can pick rare candidate values when it is list-dependent.

### Proof of the adaptive quantum bound

Write unnormalized source blocks ρ_(x,t) with sum of traces one. Choose a min-entropy reference σ, pinched to the classical T blocks, so ρ_(x,t)≤2^(−k)σ_t and Σ_t Tr σ_t=1. Put p_t=Σ_x Tr ρ_(x,t), λ_t=Tr σ_t, B_(x,t)=σ_t^(−1/4)ρ_(x,t)σ_t^(−1/4); inverses are on the support. Define Δ_(s,t) as the actual hashed classical output joint state in block t minus U_m⊗Σ_xρ_(x,t), and define c_(s,t) as its squared Hilbert–Schmidt norm sandwiched by I⊗σ_t^(−1/4). The standard collision expansion yields

    E_s c_(s,t) ≤ Σ_x Tr B_(x,t)^2 ≤ 2^(−k) p_t.

The first step expands bucket squares and uses nonnegative Tr(B_x B_y) with cross-collisions at most 2^(−m); the second uses the operator order against σ_t^(1/2). In particular there is no worst conditional-entropy assumption per t.

Fix t and L. Put τ_t=U_m⊗σ_t and τ_i'=(id⊗M_i)(τ_t), with trace λ_i. For α_i>0, M_i/α_i is trace-nonincreasing by the cap, and can be made a channel by adjoining a flag and a reject map. The weighted order-two defect of a traceless Hermitian difference contracts under this flagged channel. For completeness apply the sandwiched Rényi D₂ data-processing inequality to normalized τ_t/λ_t and its small traceless perturbation, expand the exponentiated divergence to second order in that perturbation and keep the nonnegative accepting block. Positivity is ensured on the reference support for a sufficiently small perturbation; rescale the normalization back. Scaling a branch map by α scales its weighted **squared** output defect by α, because the two inverse-quarter reference powers together introduce α^(−1/2) in the output operator. Thus

    || τ_i'^(-1/4) (id⊗M_i)(Δ_(s_i,t)) τ_i'^(-1/4) ||_2²
        ≤ α_(i,t) · 2^m · c_(s_i,t).

A zero cap has zero map and contributes nothing. By Schatten Hölder the actual output block trace norm is at most sqrt(λ_i α_(i,t) 2^m c_(s_i,t)). Summing over accepting indices via Cauchy–Schwarz, use Σ_i λ_i≤β_t λ_t. Abort contributes zero. Take expectation over L via concavity of sqrt and the marginal seed law to get block distance at most

    (1/2) sqrt(β_t λ_t · 2^(m−k) · p_t A_t).

Sum over orthogonal t blocks, with Σ_t λ_t=1, and again use Cauchy–Schwarz to obtain the stated bound. Classical history inside a branch is included in its output space, so the proof does not replace a quantum instrument by a classical selection probability. Postselection on initial acceptance can cost 1/p_accept when p_accept>0. This is distinct from payload-dependent later postselection. Adaptive common-channel release cannot increase the unconditional distance and does not protect an authorized recipient from learning a released slice.

## Explicit tightness even without leakage, for every output length in range

Let X be uniform on N=2^k points and E,T be trivial. Let the output have L=2^m buckets with 1≤m<k, and ρ=N/L≥2. Two kinds of labelled seeds describe uniform permutations of a fixed bucket allocation to the N source points. Common allocation: each bucket has exactly ρ points. Rare allocation: half have ρ+d and half ρ−d, for integer 1≤d≤ρ. Use rare probability p and common probability 1−p. These probabilities are rational in the construction below; use equal multiplicities of permutation labels and an extra uniformly indexed rational-type selector to realize a finite uniform seed space. Repeated descriptions of a function are permitted in an indexed two-universal family.

For any distinct source points, a uniform placement with sizes n_j collides with probability Σ_j n_j(n_j−1)/(N(N−1)). Here the mixed probability is

    (N²/L + p L d² − N)/(N(N−1)) ≤ 1/L

whenever p L d²≤N(1−1/L). Thus the complete family is genuinely two-universal, not merely on average over input pairs. A common seed gives exactly zero distance; a rare seed gives exact distance d/(2ρ). In R independent public candidates choose a rare type when present. This rule depends only on public type, with no extra X-dependent interface, and the exact joint distance with public candidate list and chosen index is

    [d/(2ρ)] · [1−(1−p)^R].

If R≤ρ choose p=1/R and d=floor(sqrt(ρ R(1−1/L))). If R>ρ choose d=ρ and p=(1−1/L)/ρ. These choices give at least (1/10) min(1,sqrt(R/ρ)): in the first case rounding loses at most factor two, 1−1/L≥1/2 and the bracket is at least 1−e^(−1); in the second case the bracket is at least 1−e^(−1/2). The construction also matches the effective-cap factor when total Q=KR and a trusted private uniform group draw enforces α_i=1/K. Each group contains R independent candidates; each uses the same rule within its group. This gives exactly the same distance and A=Q/K=R. A public group flag after selection is only a function of the chosen index and does not change the calculation. The example proves sharp scaling in a worst-case abstract family, not that any fixed popular hash family or standard instantiation attains it.

## Fresh independent-after-leakage salt comparison

The strongest choice-free submodel is one independent uniform public seed generated by an uncompromised local role **after** the admitted leakage and any untrusted root choice have ended and bound. Apply quantum leftover hashing with A=1 and the same already charged entropy k. It avoids the worst log₂(R) extra entropy needed to keep the same proven distance in the effective R-candidate regime. If a protocol allows salt-dependent abort, compare before conditioning and include its common transcript; an unconditioned assurance is not a claim about a very rare accepted subpopulation. Authentication of identities, transcript and capabilities remains a separate premise, as does prevention of retries on the same raw state, output-dependent seed routing, pre-binding confirmation leakage and access to operations that can directly test the secret. No inequalities for these excluded situations are inferred.

An AI agent's planning, tool calls and transcript requests are modeled only through the permitted instrument and capabilities. The adversary's genuinely quantum resources are modeled by E and arbitrary completely positive selection/remnant maps. This does not make an ordinary agent quantum, nor does the quantum bound prove an OS sandbox, auth mechanism, timing channel or application API actually enforces those capabilities. It takes the operator inequality as a verified premise.

## Primary basis and limits

[Tomamichel–Schaffner–Smith–Renner](https://arxiv.org/abs/1002.2436) gives quantum leftover hashing and its collision mechanism; [Beigi](https://arxiv.org/abs/1306.5920) supplies the order-two data-processing step. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) specifies ML-KEM, and [NIST SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) describes approved uses and KEM combiner guidance. [Giacon–Heuer–Poettering](https://eprint.iacr.org/2018/024) supplies distinct robust KEM-combiner terminology and constructions. None of these sources imply a real system's post-establishment min-entropy or operator caps, and no standards-compliant KDF substitution, online efficiency gain, quantum/AI attack evaluation, or better encryption algorithm is proposed. No priority claim beyond the worked scoped statement.

Run python3 replay.py for exact rational abstract bucket/collision/selection checks. The proof, not the finite replay, establishes the adaptive quantum step. No real target, interface or credentials, no benchmark, no Lean verification or pushes.

For a constant optional acceptance cap the scaling is also attained by an independent trusted accept coin of probability β. This multiplies each cap by β and the nonabort budget by β. Joint distance including the abort branch is multiplied by β, which agrees with the square root of the resulting β squared resource factor. This is only a sharpness check of the ideal model, not an instruction to gate real traffic.
