# Conditional partial-common-A construction under whole-tenant key compromise

## Scope and exact claim

This is a scoped algebraic construction and reduction, **not** a standardized or deployed KEM, CCA claim, malicious-key construction, or claimed cryptographic priority. It parametrizes the public setup of common-A mKyber instead of renaming a generic new primitive. Work with uniform ideal public ring columns over the FIPS 203 R=F_3329[X]/(X^256+1), k=3, and independent ideal native CBD2 samples. All public keys are from honest generation; the authenticated recipient roster and tenant partition are fixed before the challenged encryption, and every target-tenant key remains secret. Other tenants may reveal their full independently generated receiver decryption keys at any classical time; all may see the same global public setup columns. The quantum adversary has computational access to the classical CPA challenge and classical disclose interface, no coherent decryptions. One chosen message-vector challenge in a fixed unopened tenant, polynomially many other honest encryptions with known or public-chosen plaintexts, no target-tenant decryption oracle. Algebraic reduction is standard-model from stated QPT decisional MLWE games with uniform matrices (no QROM programming).

## Format and key algebra

Partition N receivers into G disjoint nonempty tenants. Pick s∈{0,1,2,3} shared uniform columns A_c over R^k, used publicly by all tenants. Each receiver i independently obtains k−s additional uniform columns A_priv_i. Its complete square A_i concatenates common and private columns. Sample independent native small secret sk_i and error d_i; publish t_i=A_i sk_i + d_i along with its private matrix description and public setup reference. Full matrices are jointly correlated only as stated, individual A_i remains iid-uniform. Ideal theorem gives matrices as actual explicit public values; compact seeded descriptions require an additional ideal seed-expansion assumption/programming or a separate computational proof. No claim that transparently replacing a FIPS matrix-seed field gives this exact standard-model security.

For each tenant batch use independent shared y of k small ring elements and s common e1 noise terms, unrelated across tenants/batches. Sample independent private e1_i and e2_i for every receiver. Construct

    u_c = A_c^T y + e_c;
    u_i = A_priv_i^T y + e_i;
    v_i = t_i^T y + e2_i + Encode(m_i).

Compress/pack u polynomials with 10-bit native coefficient rounding and v_i with 4-bit. Receiver receives u_c once plus its own u_i,v_i, decompresses, and uses the native coefficient decoding operation. Its ordinary decryption identity before rounding is
     
    v_i − sk_i^T(u_c || u_i)
        = Encode(m_i)+ e2_i+d_i^T y−sk_i^T(e_c || e_i).

For each fixed receiver in honestly distributed setup/noise, the unconditioned small-error and rounding marginal is exactly the same algebraic distribution as the ideal K-PKE row for the same message sampling condition. This does not assert empirical equality with FIPS SHAKE/KEM DFR or independence of different receivers' failures. For native honest uniform independent encoded keys, aggregate failure is at most the sum of the per-row probabilities even though errors can be correlated. The meaning of “tenant” is operational: a set within which the sender deliberately shares y and denies the model same-tenant key compromises. Public setup compromise is not an adversarial right to substitute chosen A_c; trusted setup sampling and transcript binding are explicit.

## QPT CPA reduction, with legal other-tenant compromises

Write MLWE(j) for decisional rank-3 small-secret MLWE with j independent uniform columns of R^3, independent CBD2 mask ring elements on all j outputs, and distinguish (B,B^T y+error) from (B,uniform independent R^j). MLWE(3) also covers the square key operation by transposing a uniform input matrix. Let m be the number of receivers in the single fixed target tenant and j=s+(3−s)m+m.

1. Hybrid target public key values t_i to uniform, one receiver at a time. For a particular replacement, assign the supplied uniform square challenge matrix (transposed if using column-oriented statement) to the honest target receiver. Use its s designated public columns as the global A_c and draw all remaining private columns for other receivers independently. Simulate actual secret keys for all other tenants, drawing their own s_i,d_i from their prescribed distributions with the same A_c. Thus every allowed reveal can be answered exactly, regardless of which unrelated tenant is exposed or whether the exposure request depends on prior transcripts. None reveals the square hybrid's embedded secret. In challenge or other batch encryption the simulator independently draws y and can compute v with known t, so it need not know the embedded key. Cost at most m square-decision advantages per world.
2. After all target tenant t_i are independent uniforms, concatenate the global common s columns, every challenge receiver's private 3−s columns, and the m independent public t_i columns. This is exactly the j-column uniform matrix. The rectangular MLWE instance yields one joint sample vector comprising common u, private u's and pre-message v pads. All share the right secret y; there are exactly j independently sampled errors because each common u coordinate is generated once. Other tenants' keys (and honest auxiliary encryptions, including other batches for the same tenant) use fresh independent secrets and are simulatable with the supplied public columns. The simulator adds the chosen challenge messages and applies the deterministic native compression and packaging. For the uniform case the pads stay jointly uniform and independent of either message vector under translation before compression. Nothing uses knowledge of the rectangular MLWE secret. One rectangular advantage per world.

Therefore, for difference of challenge acceptance probabilities,
    
    Adv_CPA ≤ 2 (m·ε_MLWE(3) + ε_MLWE(j)).

This uniform setup game also yields a vector IND-CPA KEM if fresh independent uniform 256-bit messages are used as the keys: let K0,K1 be independent candidate key vectors, use the PKE challenge to encrypt K_b, and always supply K0 to the KEM distinguisher. That is exactly real-key vs independently uniform comparison (up to separately accounted honest correctness). There is no FO re-encryption test, and no CCA claim. Hypothetical adaptive choice of target tenant needs an extra quantified selector hybrid or guessing reduction, not part of this theorem. Adaptive disclosures of different honest tenants already fit. If **one** target-tenant receiver private key is disclosed, step 1 cannot supply its embedded secret and step 2 cannot simulate all same-y side equations by simply treating their pads as uniform. We do not infer that a same-tenant attack exists; only that this proof and specified game do not cover that stronger risk. Known malicious mmKEM/XR-PKE cannot be obtained by assuming one additional condition informally.

## Exact communication tradeoff at matched setup and risk scope

For each tenant transmit one 320s-byte common block plus per-recipient 320(3−s)+128 bytes. The full multi-tenant envelope size excluding manifest/signatures is

    320 s G + N (1088−320 s) = 1088N − 320s(N−G).

An actual recipient that cannot obtain the tenant's common header by a shared broadcast needs its local full 1088 bytes (common prefix plus private row), so the saving is aggregate broadcast/storage only. For separate downstream unicast, common bits are not counted free. Public reference/cache distribution must be accounted for independently; ideal sample proof treats whole columns public and does not provide compact seed security or reduce receiver pk traffic automatically. Native ML-KEM has 1088-byte ciphertext by FIPS 203 but stronger CCA requirements; the same-game comparison is ordinary independent unbatched K-PKE algebra for honest IND-CPA, not endorsement of standalone native K-PKE.

Illustration: 64 total, eight tenants of eight. s=0,1,2,3 give 69,632, 51,712, 33,792, 15,872 aggregate bytes. s=2 shares about 51.5% vs unbatched, while retaining one independent random matrix column per receiver. The fully common s=3 variant has a *better* wire number and uses j=11 rather than 18 samples at s=2. Partial common A is therefore useful only if independent matrix columns are a genuine setup constraint, not strictly superior provision/security. This reduction does not derive a security category from ML-KEM parameter names; higher sample assumption and honest setup need independent work before any real proposal.

## Closest primary references and checks

- [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203), native K-PKE and ML-KEM layouts; standard does not approve standalone K-PKE.
- [Alwen et al. common-A mKyber](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/how-multi-recipient-kems.pdf) explicitly uses globally common A for shared u; [CCS 2023](https://doi.org/10.1145/3576915.3623185) gives richer CPA/CCA multi-recipient schemes. [Bellare–Boldyreva–Staddon](https://cseweb.ucsd.edu/~mihir/papers/bbs.pdf) treats sharing randomness and necessity of tailored models. This proof is a transparent same-family parameterization for a narrower tenant compromise policy, not an assertion that partial sharing or the hybrid method were previously unknown.
- [mmCipher](https://www.usenix.org/conference/usenixsecurity26/presentation/wang-hongxiao) uses analyzed XR-PKE hints and separate CPA assumptions; [Liu et al. malicious-security lattice mmKEM](https://opencryptology.org/2025/1655) addresses a stronger malicious-key setting. No comparative dominance or reuse of their proof without checking assumption equivalence.
- Exact check.py toy algebra verifies emitted partial header components and native decoding equation. NativeNoiseBounds.lean verifies sizes/rectangular sample counts only. All reductions and security games above are written math, not fully mechanized, and not deployment instructions.
