# One-shot public-header converse for noisy correlated private setup

The subject is an idealized information-theoretic wrapper with a classical public header, not KEM cryptanalysis. It gives a finite communication barrier when the aggregate amount of correlated setup is large enough that a Shannon total-correlation bound is vacuous. The relevant premise bounds *which rectangles* of recipient-local observations can have high probability, rather than just how much mutual information the observations have. No production design, computational reduction, or priority over general secret-key-agreement converses is claimed.

## Model and theorem

A fixed authenticated recipient set has r classical private setup observations K_i. Include local private coins in K_i if they are needed by its decoder. A source (even an omniscient and randomized sender seeing all K_i) emits a public classical header W. The common target S has alphabet size L=2^ℓ. Receiver i outputs f_i(K_i,W). Define δ as the probability that **any** receiver's output differs from S. The adversary may hold arbitrary quantum side information E. Require trace distance at most ε from U_L⊗ρ_WE on the output target and exposed transcript. For an encapsulated target there is no independence premise between S and the setup and set χ=0. For a fresh external target, S is independently uniform before the wrapper, in particular independent of the joint K and E, and set χ=1.

Assume the marginal setup satisfies the rectangle inequality

    Pr[K_i∈A_i for all i] ≤ ∏_i Pr[K_i∈A_i]^(η_i)

for all subsets A_i, with positive η_i≤1 and τ=Σ_iη_i≥1. This premise is on the actual resource state, not a cryptographic consequence of independent key generation. Then for a header of at most M possible values,

    1−ε−δ ≤ M^(1/τ) L^(−(τ−1+χ)/τ).

In particular a fixed B-bit header requires B≥(τ−1+χ)ℓ+τ log₂(1−ε−δ) when ε+δ<1. A prefix-free alphabet of maximum length B also has cardinality ≤2^B. If only a raw non-prefix-free maximum length is specified, cardinality may be nearly 2^(B+1), and the extra bit must be accounted for. With α=1−1/τ the same lower bound holds for H_α(W), interpreting α=0 as log support cardinality. For **perfect** secrecy and correctness the stronger per-value assertion is

    Pr[W=w] ≤ L^(−(τ−1+χ)),

hence H_min(W)≥(τ−1+χ)ℓ even if header lengths vary. The latter is header min entropy, not an unproven lower on average length of arbitrary unframed strings.

### Proof

For each w and s, let q_(w,s) be the probability of (W=w,S=s) **and simultaneous correct decoding**. Its event is inside a product of disjoint local decoder cells A_(i,w,s)={k:f_i(k,w)=s}, one per recipient. Write a_(i,w,s)=Pr[K_i∈A_(i,w,s)]. The same setup cell never decodes to two different values for fixed w, so Σ_s a_(i,w,s)≤1. By dropping the header and keeping correct-decoding cells, the rectangle property gives

    q_(w,s) ≤ L^(−χ) ∏_i a_(i,w,s)^(η_i).

For χ=1 dropping the header is what allows using freshness: S is independent of all the cells jointly. No condition on correlations induced by the actual choice of W is needed. Weighted Hölder with exponents τ/η_i yields

    Σ_s q_(w,s)^(1/τ) ≤ L^(−χ/τ).

Let p_w=Pr[W=w] and z_(w,s)=min(q_(w,s),p_w/L). Trace-distance contraction on discarding E gives statistical distance of (S,W) from uniform independent S with the **same** W at most ε. Removing simultaneously failed decoding mass costs at most δ, so Σ_(w,s) z_(w,s)≥1−ε−δ. For each w with p_w>0, use z≤p_w/L and z≤q:

    Σ_s z_(w,s) ≤ (p_w/L)^(1−1/τ) Σ_s q_(w,s)^(1/τ)
                  ≤ p_w^(1−1/τ) L^(−(τ−1+χ)/τ).

Summing w gives the Rényi result; concavity bounds Σ_w p_w^(1−1/τ)≤M^(1/τ). In the perfect case q_(w,s)=p_w/L for every s, so the per-value result follows directly from the earlier Hölder inequality. No simulator or postselection on success is used.

## Conditional view after specified quantum side information

A fixed measurement on the already existing E (not chosen as a function of the realized header) yields classical outcome Z. One can include a pre-transcript authenticated record in Z. Suppose the rectangle premise has verified parameter τ_z on the conditional classical setup law K|Z=z; the recorder need not reveal Z to the decoders. The postmeasurement target secrecy still satisfies average conditional ε_z≤ε because trace distance contracts and the ideal uses the same (W,Z); decoder failure averages to δ. If χ=1, S independent of K,E before the wrapper ensures the needed conditional freshness. Applying the overlap proof given each z yields

    1−ε−δ ≤ Σ_z Pr[Z=z] min(1, M^(1/τ_z) L^(−(τ_z−1+χ)/τ_z)).

This treats arbitrary allowed quantum side information in the original security requirement, and exploits any **verified** conditional classical rectangle law; it does not assert that every post-compromise source still satisfies such a law. For example conditioning on actual local recipient secrets may utterly change the resource, and compromising an authorized recipient allows direct disclosure of S. It does not assert decryption-oracle security, a protocol for key tampering, or robustness of concrete agent APIs. No reference to device endpoints or actual secrets is involved.

## An explicit correlated setup where total correlation fails to bound bandwidth

For two recipients let K_1 be d uniform bits and K_2 be obtained by independent bit flips with correlation parameter ρ∈(0,1). The noise operator T_ρ satisfies ||T_ρg||_q≤||g||_p for ρ≤sqrt((p−1)/(q−1)). Apply [Bonami–Beckner hypercontractivity](https://annals.math.princeton.edu/1975/102-1/p11) with p=1+ρ, q=(1+ρ)/ρ and Hölder for the rectangle indicators. This gives η_1=η_2=1/(1+ρ) and τ=2/(1+ρ), independent of d. By contrast TC=d(1−h₂((1−ρ)/2)). At ρ=1/2 and d=4096, TC>512 because 1−h₂(1/4)=(3/4)log₂3−1>1/8. Therefore for ℓ=256 the previous TC-based header bounds for both chosen and fresh common targets are vacuous, while perfect decoding and secrecy imply fixed headers of at least 86 and 342 bits, respectively. These are lower bounds only, not attainable communication or performance claims for that noisy source.

For r recipients another example is d independent uniform latent bits C, with each K_i produced by its own independent noise of correlation ρ. Given C the recipient observations are conditionally independent; apply Hölder r over the latent law to the functions T_ρ 1_{A_i}, then Bonami–Beckner with p=1+(r−1)ρ²,q=r. It gives η_i=1/(1+(r−1)ρ²) and τ=r/(1+(r−1)ρ²), again independent of d. Total correlation grows linearly in d for r≥2 and ρ>0 (already the pair correlation yields positive mutual information per coordinate). The claimed examples are purely mathematical noisy setups. For independent K_i the rectangle exponents η_i=1 recover the exact independent-resource (r−1)ℓ and rℓ bounds; for identical K_i the permissive η_i=1/r yields zero and ℓ, illustrating the common-setup limit.

## Prior scope and verification

[Guruswami–Radhakrishnan’s communication-assisted agreement-distillation converse](https://doi.org/10.4230/LIPIcs.CCC.2016.6) already uses hypercontractivity in a related two-user model under a key-determined-by-one-input restriction. [Ghazi–Jayram's correlated-randomness work](https://arxiv.org/abs/1707.08086) and [Liu–Cuff–Verdú](https://arxiv.org/abs/1601.00899) treat prior key/agreement communication tradeoffs; [Tyagi–Watanabe](https://arxiv.org/abs/1404.5715) gives general single-shot hypothesis-testing converses. No novelty claim is made for the rectangle technique or for a generic key-agreement converse. The isolated result here is a simple finite, r-party omniscient-sender header comparison treating external target freshness separately, plus a conditional wrapper assessment after a specified quantum measurement. It does not give an ML-KEM or computational hybrid ciphertext lower bound; the actual setup rectangle law is not provided by [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) or [SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final).

Run python3 replay.py. It checks every rectangle in two finite noisy-setup examples by exact integer powers, and checks the overlap and converse in 400 synthetic wrapper distributions using rational arithmetic. The proof, not toy simulation, treats quantum conditioning and scaling. No protocol implementation, benchmark, real target, Lean proof, or remote change.
