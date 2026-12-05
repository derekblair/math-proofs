# Exact dealer randomness for disjoint threshold contexts under pooled exposure

This is an offline information-theoretic share-layer theorem. It is not a new KEM, an attack, a deployment recommendation, or a proof of cryptographic transport security. It changes the protected exposure family; it does not improve independent threshold instances when arbitrary cross-context pooling must remain private.

## Model and exact bound

There are J disjoint **context cells** partitioned into groups j. Group j has n_j cells, threshold t_j=k_j+1 with 1≤k_j<n_j, and secret S_j of one word in a common finite field F. A cell may correspond to an abstract context-specific identity, not a separate physical device. Any t_j cells of group j must suffice to recover S_j from their shares alone. A trusted dealer uses private finite randomness R independent of the secrets; given S and R, shares are deterministic. Public parameters are fixed independently of both, and are not a hidden randomness source.

Write K=Σ_j k_j and k_max=max_j k_j. We require full-vector, perfect privacy for every share set A in either of these classes:

1. A is wholly within one group j and has at most k_j cells.
2. |A|≤B in total and every group j contributes at most k_j cells.

Privacy is equality of share-view distributions for any two complete secret vectors. There is no promise about a pooled set outside this family. In particular, the lower bound is for this requirement, not for a different joint-access rule.

**Theorem.** The minimum possible private dealer entropy is

    min(K, max(B,k_max)) · log_2 |F|

whenever F has the sufficiently large, explicit field configuration below. The lower bound holds over every finite F, even for nonlinear methods and nonuniform R. The upper bound uses one F word per share, independent uniform seed words, and standard local polynomial interpolation. When B≥K there is no saving.

## Lower bound: a concrete independent sequence

Take the S_j mutually independent and uniform over F. Put b=min(K,max(B,k_max)).

If B<k_max, fix a group with k_j=k_max and take any ordered k_j distinct cells there. Before each next share X, add arbitrary cells of that same group, excluding X, to extend the preceding ordered prefix to k_j cells. Such an extension exists since n_j≥k_j+1, is protected by item 1, and adding X makes it reconstruct S_j. Thus for preceding share vector Y and auxiliary vector Z,

    H(X | Y) ≥ H(X | Y,Z) ≥ I(X; S_j | Y,Z) = log_2 |F|.

The chain rule gives H(Y_all)≥b log_2 |F|, and its independence from all S means H(Y_all|S)=H(Y_all)≤H(R).

If B≥k_max, choose b cells by filling groups to their capacities k_j, with at most one partially filled group. Order the partially filled group first, if present, followed by the full selected groups. Before each next share X from a given group j, extend the preceding prefix to a set containing k_j cells in group j, excluding X, by adding only same-group cells. The construction uses at most b cells: in the partial group there are no earlier groups and k_j≤B (and b≥k_max); in any full group the previous full/partial counts plus all k_j selected cells cannot exceed b. Every protected per-group cap is respected. Item 2 guarantees S_j remains uniform given the extended prefix; adding X makes it reconstructible. Hence the same conditional-entropy inequality applies at every step. The full ordered b-set is itself protected, giving the same lower bound on R. This is a specialization of the classical independent-sequence entropy method; see Blundo–Masucci, *Randomness in Multi-Secret Sharing Schemes* (1999), §§4–6, https://www.jucs.org/jucs_5_7/randomness_in_multi_secret/Blundo_C.pdf. The exposure-budget model differs from allowing all cross-group unions of unauthorized locals.

## Upper bound: scaled Hasse jets

Choose a finite subfield E of F with |E|≥J and |E|−1≥max_j n_j. Use distinct beta_j ∈ E and in each group distinct nonzero alpha_{j,i} ∈ E. Let

    D = max { Σ_j e_j(k_j−e_j) : 0≤e_j≤k_j and Σ_j e_j=b }.

Choose epsilon ∈ F nonzero of degree greater than D over E. An extension F/E of degree at least D+1 always supplies such an element (take an element generating the entire extension); in the D=0 case any nonzero epsilon suffices. There is also a finite field-size tradeoff: for M=Σ_{Σe=b}∏_j binom(n_j,e_j) valid size-b rosters, a uniformly sampled nonzero epsilon fails any of the required determinants with probability at most M D/(|F|−1). This is a parameter-existence bound, not a verified algorithm for searching all large rosters nor a statistical relaxation of the deterministic theorem.

Draw b independent uniform coefficients and let f(X) be their polynomial of degree <b. For Z in F define the group polynomial and share

    P_j(Z) = S_j + Σ_{a=0}^{k_j−1} Z^(a+1) epsilon^a f^[a](beta_j),
    X_{j,i} = P_j(alpha_{j,i}).

Here the Hasse derivative f^[a](beta) is the coefficient of Y^a in f(beta+Y). This is valid in all characteristics; no factorial is divided out. Each group recovers S_j=P_j(0) by polynomial interpolation.

For any size-b protected-caps roster with counts e_j, the linear map from f's coefficients to its b mask outputs factors as block-diagonal local matrices A_j (rows consisting of powers Z^1 through Z^k_j), diagonal epsilon scaling blocks, and the grouped Hasse-jet map. Take its determinant as a polynomial in epsilon. By Cauchy–Binet, each nonzero term selects exactly e_j distinct jet indices of group j. The unique smallest exponent choice uses indices 0,…,e_j−1 in each group. Its coefficient is the product of:
- the nonzero determinants of each selected local block (an ordinary Vandermonde times the product of its nonzero evaluation points); and
- the determinant of the first e_j jets at each beta_j, which is nonzero by Hermite interpolation. Indeed the kernel is divisible by ∏_j(X−beta_j)^e_j of degree b, whereas f has degree <b, forcing f=0.

The largest exponent relative to the smallest is at most Σ_j e_j(k_j−e_j)≤D. Removing the lowest power of epsilon therefore leaves a nonzero polynomial over E of degree ≤D, nonzero at the prescribed epsilon. All b mask outputs are independent uniform field words. Every roster with the caps and fewer than b cells extends combinatorially to a size-b roster with the caps, since the total available cap is K and every group has at least k_j cells. Therefore all protected share views, including the individual local groups from item 1, are uniformly distributed independently of S.

The block-rank target resembles maximally recoverable local codes; for primary context see Gopalan–Huang–Jenkins–Yekhanin, https://arxiv.org/abs/1307.4150, and Gopi–Guruswami–Yekhanin, https://arxiv.org/abs/1710.10322. This document does not establish that scaled-Hasse constructions or the threshold/exposure frontier have no prior formulation.

## Classical adaptive opening, quantum computation, and fail-closed API

The above is not merely fixed-coalition secrecy as a transcript claim. An adaptive requester selects a next *classical* cell as a function of its previous observations, authorized public metadata and possibly private quantum computation. Either a selected roster remains in one of the protected families at every step, or an ideal filter denies any transition leaving the protected family. Fresh cell values are uniformly random conditional on any earlier accepted values because each enlarged roster has independent uniform mask outputs. Duplicates are denied or return the same previously authorized value; permission flags depend only on public scope and the previously exposed cell set, not on hidden shares. Induction on the classical transcript gives the same complete transcript distribution for every S. For a quantum requester making only classical queries, the conditional internal quantum state depends on its own operations and that equally distributed transcript, hence is likewise indistinguishable. No coherent access to the share array, raw intermediate computations, or physical device compromise is modeled.

The filter requires context/identity binding and one authoritative, linearizable budget across relevant aliases and gateways; in a real deployment a local counter or bearer token does not prove global enforcement. Count releases conservatively against a persistent logical cell identity, reserve before returning any value, and fail closed when scope or the authoritative state is unavailable. It is a separate condition that a legitimate context reconstruction need not reveal every contributing raw share to the requester; any response revealing a whole qualifying share roster is outside the protected pooled game. Dealer seed disclosure, physical endpoint compromise that reaches other contexts, repeated independent batches under the same seed, mutable registry or stale binding, general active attacks and unauthenticated transport are outside this theorem. Do not count data as unexposed after merely revoking access or renewing a token.

## Same-interface ML-KEM comparison and replay

Compare one independent per-context polynomial against this pooled polynomial over the **same** field, for the same protected exposure family. When J=8, n_j=15, threshold 5 and B=8, independent coefficients use 32 words versus the optimal 8 words here. The explicit field F=GF(2^128) with E=GF(16) has extension degree 32; D=24. A degree-128 binary generator is a degree-32 generator over E. The exact replay verifies a binary field polynomial by Rabin's test, finds the embedded GF(16), checks the relevant degree tests and verifies D. Thus the configuration truly uses the same 128-bit word size: 512→128 bytes of *information-theoretic dealer mask entropy*, with 120 unchanged 16-byte shares. This is not a measured speedup or necessarily a 384-byte saving in physical entropy collection when both implementations use a DRBG.

Optional transport is kept identical: one accepted secure authenticated envelope per cell using an unchanged compliant ML-KEM establishment and approved authenticated symmetric encryption. A transport-level argument would separately require a secure multi-context authenticated channel or an explicit correct composition theorem; none is implied by the rank proof. For the matched count, ML-KEM-768 incurs 120 × 1,088 = 130,560 raw KEM ciphertext bytes in either case, excluding all DEM overhead, framing, keys, or enrollment (FIPS 203 Table 2, https://nvlpubs.nist.gov/nistpubs/fips/nist.fips.203.pdf; NIST SP 800-227, https://csrc.nist.gov/pubs/sp/800/227/final). This changes no encryption primitive, ciphertext length, number of encapsulations, security level, or standards status. It optimizes a precisely scoped share-generation resource.

Replay with python3 replay.py and compare REPLAY.log. The small exact modular tests enumerate every protected roster of an explicitly chosen heterogeneous configuration and verify every minimal local reconstruction roster, plus exact field/parameter arithmetic. They are not a Lean proof or a cryptographic implementation audit.

## Stronger mixed authorized/subthreshold opening, at the same optimum

The construction actually suffices for a strictly richer policy. For a roster A whose distinct group counts are a_j, define its **mask charge** as

    w(A)=Σ_j min(a_j,k_j).

Let a context be intentionally revealed once a_j≥k_j+1. For every finite roster with w(A)≤b, the share distribution depends on S **only through the intentionally revealed context values**. This permits some qualified contexts, rather than insisting no context can ever qualify, and keeps the same exact minimum b: the previous model over unauthorized rosters is a subrequirement and already gives the lower bound.

To prove the assertion, retain all shares in each unqualified context and exactly the first k_j distinct shares in each qualified context. The retained mask rows obey per-context caps and number w(A)≤b; their joint values are independent uniform words by the same rank argument. Conditional on the value S_j in a qualified context, these k_j values uniquely determine the local polynomial: with its constant coefficient fixed, the k_j-by-k_j local matrix is an ordinary invertible Vandermonde times nonzero factors. Thus reconstruct all later shares of that context deterministically, precisely matching the joint distribution. An ideal online simulator emits independent uniform values for the first k_j distinct requests per context; on the (k_j+1)st (if allowed by its policy) it obtains exactly the newly qualified S_j and uses interpolation to answer that and further requests. Requests denied by the public state reveal nothing else. This simulator handles classical adaptive queries explicitly, including post-qualification requests, with identical transcript laws. In the 8×15 example, one qualified group costs 4 units, leaving up to 4 first-reveal shares in other groups; two qualified groups saturate the budget, not all eight. If a service has no permission to reveal the newly qualifying context, it must deny that transition, independently of the fact that another mask unit is not consumed. A cryptographic endpoint without such authorization and scoped exposure enforcement does not satisfy the model.

The exact replay includes a separate GF(11) adaptive test where one group qualifies, an adversary chooses its next cell in another context from the observed values, and the extra cross-context request is denied after the global mask charge saturates. Equality is checked while varying the unopened secret and holding the intentionally revealed one fixed.
