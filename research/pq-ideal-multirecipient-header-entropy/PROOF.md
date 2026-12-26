# Exact public-header resource accounting for idealized multi-recipient wrappers

This is a resource barrier for a narrowly specified post-establishment wrapper, not a new multi-recipient KEM, a public-key ciphertext lower bound, a rationalization of randomness reuse, or a claim of priority. It uses von Neumann entropy in bits and remains true with quantum side information. It separates a common encapsulated value, a common independently fixed value, and independent per-recipient values. This distinction matters before claiming bandwidth savings over a baseline.

## Model

Fix an authenticated recipient set containing r recipients. K_i is the **entire** classical private setup view available to recipient i before the public wrapper transcript (including any local private coins it will use). Let K denote all K_i. E is arbitrary finite-dimensional quantum side information, including known setup transcript, preexisting adversarial information, and any nonrecipient setup views an analysis permits it to possess. W is the public, classical header or transcript added by the wrapper. S is the common classical target, where no additional hidden side channel delivers S. Everything is a joint density operator; no independence, perfect decoding, or secrecy is needed for the identity. A sender's private coins may be included implicitly in the preparation; public interaction can be included in W. An external application fixing S independently of K,E is a stronger premise than the wrapper being allowed to choose S from its setup.

Decoding assumptions are explicit below. Secrecy is against the stated outsider view, not against an authorized recipient who discloses S. If a recipient set and corruption pattern are adaptively selected before a run, the identity may be applied conditional on the recorded pre-transcript choices and their resulting setup state. Do not assume conditioning preserves independence or secrecy. No chosen-ciphertext oracle, quantum superposition queries to a KEM, application-level authentication, or operational resource estimate follows from this model.

## Exact identity

Use conditional total correlation

    TC(K|B) = Σ_i H(K_i|B) − H(K|B).

For any such state, the following is an equality:

    H(W|E)
      = (r−1)H(S|W,E) + H(S|K,E) − TC(K|E)
        − Σ_i H(S|K_i,W,E)
        + TC(K|S,W,E) + Σ_i I(K_i;W|E) + H(W|S,K,E).

The final three terms are nonnegative. Total correlation is a sum of conditional mutual informations via the chain rule, hence nonnegative by strong subadditivity; each displayed conditional mutual information is nonnegative for the same reason. The last conditional entropy is nonnegative because W is classical, even when the conditioning includes a quantum system. Therefore dropping those terms gives the lower bound without assumptions on the data generation. The exact equality also identifies three ways an apparently low-rate template may waste public header entropy: conditional correlation left after specifying target and transcript, information about individual setup blocks revealed by that transcript, and transcript entropy left after specifying all private setup and target. These descriptions refer to entropy quantities, not measured leakage channels.

### Derivation

Expand each H(K_i|WE) by inserting S, and do the same for H(K|WE). With e_i=H(S|K_i,W,E) and e_*=H(S|K,W,E), this gives

    TC(K|WE) = TC(K|SWE) + (r−1)H(S|WE) − Σ_i e_i + e_*.

Alternatively compare TC(K|WE) to TC(K|E); their difference is I(K;W|E)−Σ_i I(K_i;W|E). Finally

    I(K;W|E) = H(W|E) − H(W|K,E),
    H(W|K,E) = H(S|K,E) − e_* + H(W|S,K,E).

Substitute and cancel e_*. All the identities are for one joint state and no cryptographic computational substitution is used.

## Strong secrecy/reliability implication and tight controls

Suppose S is an ℓ-bit target and its joint state with W,E is within trace distance ε of U_ℓ⊗ρ_WE. Then [Winter's conditional entropy continuity bound](https://arxiv.org/abs/1507.07775) gives H(S|WE) at least ℓ−2εℓ−(1+ε)h₂(ε/(1+ε)); a coarser lower can be clipped at zero because S is classical. If receiver i has a decoder of error p_i using K_i,W, ordinary Fano gives H(S|K_i,W,E)≤h₂(p_i)+p_i log₂(2^ℓ−1): adding E only reduces the conditional entropy by strong subadditivity. Thus the lower bound degrades by at most the explicit sum of decoding terms and the stated (r−1)-scaled privacy term. In the perfectly decoded and private case with independent K_i conditioned on E in the TC=0 sense, the required entropy is at least (r−1)ℓ. If S is required to be a fresh uniform block independent also of K,E, the lower bound is rℓ.

For a fixed recipient set, K_i=(C,P_i) is an exact abstract case: C is an a-bit independent common uniform label and the P_i are independent (ℓ−a)-bit uniform local labels, with E trivial. Its setup total correlation is (r−1)a. In the encapsulated-target case choose S=(C,P_1) and the abstract output transcript records the pairwise XOR differences from P_1 for i>1; in this perfect finite example the transcript is independent of S and each receiver determines S. Its entropy equals (r−1)(ℓ−a). In the fresh-target case when S=(S_C,S_P) is externally uniform and independent, the ideal transcript has one difference S_C xor C and r differences S_P xor P_i, giving entropy a+r(ℓ−a)=rℓ−(r−1)a. Both meet every bound with equality, including all three residual quantities vanishing. These are abstract one-use Shannon resource examples, not real encryption instructions; common setup C must not be known to unauthorized outsiders in the chosen model. If an attacker already knows C, including it in E removes the claimed conditional-correlation savings.

Since W is classical, H(W|E)≤H(W). If W is a fixed-length B-bit transcript or a prefix-free transcript of maximum length B, H(W)≤B; a merely bounded-length binary string with length observable independently needs a separate allowance (at most log₂(2^(B+1)−1)). The bound measures all observable communication in W, rather than computing an independently optimized byte layout.

For a different primitive distributing r distinct targets S_i to their own recipients, correctness alone gives H(W|E)≥H(S_1,…,S_r|K,E)−Σ_i H(S_i|K_i,W,E), by the chain rule and conditioning monotonicity. Thus independent, fresh externally chosen ℓ-bit values require a total of rℓ bits under perfect decoding, regardless of secrecy. This is not the common-key bound, and says nothing about models allowed to derive all targets from setup without communication.

## Fair comparison with existing post-quantum work

* [FIPS 203, Table 3](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf) lists standardized single-recipient ML-KEM ciphertext lengths of 768, 1,088 and 1,568 bytes for the three parameter sets. Repeating the primitive r times spends r times the respective native ciphertext length and yields r native shared secrets, not automatically a common externally fixed payload key. Any distinct per-recipient wrapping, ciphertext binding, or membership metadata belongs in a fair end-to-end comparison. [SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) is primary guidance on use and combining; no change to that standard is proposed.
* [Scalable Ciphertext Compression Techniques for Post-Quantum KEMs](https://eprint.iacr.org/2020/1107) and [Post-Quantum Multi-Recipient Public Key Encryption, CCS 2023](https://doi.org/10.1145/3576915.3623185) already give specialized compression and batching. The latter evaluates a CCA-secure Kyber-based multi-recipient KEM and reports up to 79% ciphertext savings against its naive comparator, with a different security proof/format than repeated standardized ML-KEM. Its [NIST-hosted follow-up](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/how-multi-recipient-kems.pdf) separates adaptive corruption and CCA notions. Those are not guaranteed by the wrapper entropy argument.
* [mmCipher, USENIX Security 2026](https://www.usenix.org/conference/usenixsecurity26/presentation/wang-hongxiao) presents bandwidth-optimal batching in its own multi-message/multi-key MLWE-based setting, with CPA-secure headline constructs, not directly a matched strong CCA comparison. [Broadcast Secret-Sharing, ITC 2021](https://doi.org/10.4230/LIPIcs.ITC.2021.10) is related prior for information-theoretic broadcast communication with correlated setups, but a different access model.

If native ciphertexts have already been sent before W, then they may be in the conditioning environment: the bound then constrains the **additional ideal-wrapper transcript**, not the native ciphertext dimensions. A mathematical lower bound on information-theoretic communication in this abstraction does not transfer through computational indistinguishability to a public-key ciphertext lower bound. Likewise the theorem does not force a lattice multi-recipient format to use independently pre-shared pads: joint ciphertext structure, setup correlations, or a different interface are precisely ways outside the advertised independence model. No concrete bandwidth or work improvement over the specialized strong-security prior is established here, so no new KEM proposal is made.

Run python3 replay.py for exact finite abstract equality checks. It avoids floating entropy comparisons by representing every entropy times its sample count as an integer linear combination of logarithms of primes and comparing these coefficient vectors exactly. The tests cover 24 tight ideal classical cases and 150 arbitrary finite classical distributions. The quantum case follows from the written identities and strong subadditivity, not from a toy quantum simulation. No remote changes, endpoints, benchmark, priority or production claim.
