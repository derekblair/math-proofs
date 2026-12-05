# Rolling threshold state with public projections at every cut

A defensive exact resource theorem, extending the [single terminal projection model](https://github.com/derekblair/math-proofs/pull/250). Not a new KEM, deployment protocol, wire-bandwidth improvement or production resistance claim.

## Model

Work over a finite field F of size q. Entropies below are in field words, i.e. logarithms to base q. Fix k≥2 cuts and a word-vector width b≥1. A trusted causal computation receives independent uniform X,Z_1,…,Z_(k−1) in F^b, one vector at each stage, and its exact operational output at the final stage is U_(k−1), where U_i=X+Σ_(j≤i) Z_j and U_0=X. The challenge vector is Z=(Z_1,…,Z_(k−1)). The operational terminal output and finalized protected values go to isolated sinks with no readback. There is no use of downstream key-dependent traffic in this model.

At every cut i release the official public O_i=R_i(U_i), for a fixed, announced linear map R_i of rank r_i and rowspace L_i in the dual of F^b. The matrices and schedule are fixed independently of the inputs. Write O=(O_i)_i and R=dim(Σ_i L_i), where the sum is a linear span, not the sum of ranks. At each cut the observer can see all open persistent state V_i. Other than independent future coins and new inputs, the computation must be continuable using only current open and private state and its earlier public official outputs. No replay of old secrets, hidden rereadable transcript, uncounted state or secret-bearing credential is allowed. All counted private cut state has alphabet of size at most q^(h_i) in the single-store abstraction. A public or authorized read of the private sink is not part of the model. A trusted atomic transient computation may recover, update and repack state, then erase prior copies and transient workspace before a cut. There are no concurrent reads during repack, active state corruption, timing/side-channel leakage or rollback. Perfect correctness is required for every input continuation. Extra public observable activity beyond the prescribed projections is included in the visible transcript.

## Exact aggregate theorem

Let δ_0=Σ_i r_i−R and d_i=max(0,b−r_i−h_i) for nonnegative integer caps h_i. The minimum over all perfectly correct realizations of I(Z; entire visible transcript) is

    δ_min = δ_0 + max(0, Σ_i d_i − (b−R)).

The converse covers randomized or nonlinear realizations, irrespective of their computation cost. The construction is deterministic linear except when adding optional threshold protection.

**Official leakage.** The triangular change of variables from (X,Z) to (U_0,…,U_(k−1)) is bijective, so all U_i are independent uniform. Therefore H(O)=Σ_i r_i. Conditional on any Z, all O_i are affine shifts of their images of the SAME X, and H(O|Z)=R. This gives exact unavoidable leakage δ_0 even if all persistent memory is private. In particular O and Z are independent iff the fixed rowspaces form a direct sum (zero rowspaces allowed).

**Converse for extra leakage.** Let V contain all open snapshots and any other additional visible transcript. Every U_i can be decoded from the local cut state and earlier public official outputs: simulate the remaining inputs as zero and read the terminal exact output. This counterfactual decoder does not actually rerun or modify anything. Any two possible histories with the same accessible cut state and earlier public data must require the same terminal output for this zero continuation; future independent randomness cannot encode their difference. For any nonempty set I of cuts let D_I=(U_i)_(i∈I). Thus H(D_I|O,V)≤Σ_(i∈I) h_i by decoding each U_i using the relevant private state.

Conditioning only on O preserves independence between the U_i, and constrains U_i to its own affine fibre of dimension b−r_i. Hence H(D_I|O)=Σ_(i∈I)(b−r_i). Conditional on Z,O, X is uniform on an affine fibre of dimension b−R; D_I is an injective affine image of this X since I is nonempty. Hence H(D_I|Z,O)=b−R. The chain rule now gives

    H(D_I|O,V)
      ≥ I(D_I;Z|O,V)
      ≥ I(D_I;Z|O) − I(V;Z|O)
      = Σ_(i∈I)(b−r_i) − (b−R) − I(V;Z|O).

Take I to consist of indices with b−r_i−h_i>0. If I is empty the bound on additional leakage is just nonnegativity. Adding the unavoidable official leakage yields δ_min as a lower bound.

**Construction.** Put L=Σ_i L_i and fix a public basis of a complement to L. At cut i, pick d_i additional rows linearly independent modulo L_i. First distribute as many distinct complement basis rows as possible among the cuts, up to d_i per cut, until satisfying those counts or exhausting the b−R basis rows. If more rows are needed, complete each cut's chosen rows locally by arbitrary independent basis extension modulo L_i, which is possible since r_i+d_i≤b. This attains joint rowspace rank R+min(b−R,Σ_i d_i); fill after complement exhaustion cannot change rank b, and if the complement was not exhausted no fill is needed.

Store the evaluations of the extra rows openly together with O_i. Store evaluations of a local complementary basis inside the full dual privately; this consumes b−r_i−d_i≤h_i words. Updating requires only reconstruction of the current U_i and the next input. It never stores any future word or unseen projection. The public direction choices are fixed before inputs; no secret-derived allocation metadata is used. The combined open transcript is composed of cutwise linear evaluations of independent uniform U_i, so its unconditional rank is Σ_i(r_i+d_i), and its rank conditional on Z is R+min(b−R,Σ_i d_i). The difference achieves the claimed minimum.

**Perfect secrecy and weaker leakage metrics.** The special case δ_min=0 is equivalent to both the official rowspaces forming a direct sum and Σ_i max(r_i,b−h_i)≤b. Even if official projections overlap, zero *additional* snapshot leakage is achievable exactly when Σ_i d_i≤b−R. Positive Shannon leakage is an exact information accounting result for this model, not a claim of indistinguishability or min-entropy security. Perfect secrecy, by contrast, is exact joint independence for all protected inputs.

## Exact threshold memory

Now let m isolated custodians, with m≤q and 0≤f<τ≤m. At every cut any τ custodians plus open state can support exact continuation; equivalently it suffices for the construction to reconstruct U_i. At each cut a passive observer may choose up to f distinct custodians adaptively; repeating a read gives the same result. The protected budget p_i is a nonnegative integer number of field-word slots per custodian per cut and means an alphabet of at most q^(p_i). No extra unshared secret state survives a cut. Trusted transient reconstruction, private authenticated local transport and atomic masking/erasure are assumptions; the model does not provide availability against f abstentions (which would also require m−f≥τ).

The exact minimum worst-case total Shannon leakage over permitted adaptive snapshot policies is the preceding formula with h_i=(τ−f)p_i. For the converse fix τ custodian identities and an f-subset of those: reading the f at each cut is a legal policy. Include their states in V. The remaining τ−f states suffice for exact cut decoding and together have alphabet at most q^((τ−f)p_i). The same entropy argument then applies.

For attainment, apply the construction with those h_i. Each cut packs its private coordinates into blocks of τ−f, zero-padding only the last as needed. Store one evaluation per custodian of a polynomial of degree strictly below τ, whose lowest f coefficients are fresh independent uniform masks and whose remaining coefficients are the private block. Use distinct public evaluation points, possible since q≥m. Interpolation from τ evaluations recovers the block; any s≤f distinct evaluations are jointly uniform for every fixed block by rank s of a Vandermonde submatrix on the first s coefficients. Independent repacking coins are redrawn at every cut, with prior coins neither reused nor carried into the computational state.

In particular, condition on all inputs and on the full open transcript (it is determined by those inputs in this construction). The next fresh permitted read has an independent uniform response given the prior within-cut responses, since every selected set of size at most f has this property. Repeated indices yield previously recorded responses. Prior-cut coins are independent. The complete read transcript, including adaptive choices, is thus simulatable using only the open transcript and independent coins, even granting the observer the future open transcript in advance. It adds no leakage conditioned on the open transcript. The same simulator governs a quantum observer with input-independent auxiliary state and access only to this classical measured interface. No claim about coherent access, probe access during computation, corrupt channel substitution, or computational KEM security follows. This exact model does not charge public memory, transient memory, refresh/share transport or enrollment.

### Uniform peak

For a uniform nonnegative integer budget p_i=p and additional Shannon leakage allowance ℓ≥0 over the unavoidable δ_0, sort official ranks as r_(1)≤⋯≤r_(k). With d=τ−f, the exact minimum p is

    max(0, max_(1≤s≤k)
      ceil(((s−1)b + R − Σ_(j=1)^s r_(j) − ℓ)/(sd))).

Indeed the condition is Σ_i max(0,b−r_i−dp)≤b−R+ℓ. A sum of positive parts is the maximum over subsets of the corresponding sum; for a subset of size s the maximum is attained by the s smallest ranks. This also proves the identical formula for ℓ not an integer (attained leakage still takes integer field-word values). For perfect secrecy one needs direct official rowspaces and ℓ=0. When all projections vanish except the terminal one, the sharp only candidates are s=k and s=k−1: at every smaller s the numerator per s equals b−(b−R)/s, nondecreasing in s. This recovers the one-terminal result.

For b=32 byte symbols, k=4, τ=5, f=2, and fixed disjoint official coordinate spaces, four rank-8 projections require 8 protected bytes per custodian at the cut, whereas two rank-16 projections and two rank-0 projections require 11 despite the same aggregate official rank. A sole rank-16 terminal projection needs 9; four rank-4 projections need 8. When R=b, perfect secrecy forces every extra visible direction to be absent, so the peak depends on the least official rank. Independently encapsulating four 32-byte source vectors with ML-KEM-768 would leave its bare 4,352 ciphertext bytes (or 9,088 including four transported encapsulation keys) unchanged under the ideal independent-source premise. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) specifies baseline sizes, not the assumed local thresholds, isolation, authentication, erasure or joint source emulation.

The use of linear projections, ramp sharing, and rank entropy is standard, with related primary antecedents [Ozarow–Wyner](https://doi.org/10.1002/j.1538-7305.1984.tb00072.x), [Cai–Yeung](https://iest2.ie.cuhk.edu.hk/~whyeung/publications/secure.pdf) and [Forney](https://arxiv.org/abs/0910.4336). We make no priority claim. The exact theorem here is the multi-cut memory/leakage frontier under this fixed causal running-sum requirement.

## Replay

Run python3 control.py and compare stdout to REPLAY.log. The independent replay enumerates all small GF(2) subspaces, all output-trace projections in the named ranges and all candidate local extension subspaces, then independently computes literal image statistics in the smaller ranges. The integer threshold check also compares the sorted formula to a direct scan. No Lean proof of the entropy facts or an implementation security claim.
