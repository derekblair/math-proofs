# Optimal ideal public refresh entropy with mobile pad disclosure

## Model and exact theorem

An epoch has a trusted dealer and n component slots with mutually independent finite pads K_1,...,K_n known to the dealer. The dealer also has independent uniform secrets S_1,...,S_J, independent of the pads, and sends one finite public message X (possibly randomized). The budget concerns X, **not** setup or transport of the private pads. Slot reads, and provision of the reconstruction inputs, are separate ideal interfaces. A permitted exposure may read the entirety of any b distinct slot pads per epoch, possibly adaptively. For every fixed C of b slots require joint perfect privacy H(S_all | X,K_C)=H(S_all). A trusted reconstructor for layer j knows X and any r_j labeled pad inputs, with up to e_j of the supplied input values arbitrarily wrong. Robustness is pointwise (zero error) for every possible input transcript and allowed replacements. Neither compromise of the dealer, disclosure of the reconstructed secret, active manipulation of X, nor arbitrary leakage functions of multiple pads is in scope.

Assume $0\le b<n$ and $0\le e_j\le r_j\le n$, and discard any deterministic empty layer. Put $t_j=\max(0,r_j-2e_j)$, $d_j=t_j-b$, and $\ell_j=H(S_j)$. Order the layers by nondecreasing t_j. If some positive-entropy layer has t_j≤b, the requirements are incompatible. Otherwise the exact lower bound is
$$
       H(X)\ge (n-b)\sum_j\frac{\ell_j}{t_j-b}.
$$
Simultaneously the total provisioned fresh pad entropy satisfies $\sum_i H(K_i)\ge n\sum_j\ell_j/(t_j-b)$. Both can be saturated by the same construction. For a suitable finite field and compatibly sized uniform secret blocks, equality is attained with exactly this many fixed-width field symbols; binary extension fields yield exact bit lengths for aligned layer lengths, and arbitrary bit lengths approach the rate by padding/blocking. No fixed single-field-symbol claim is made for arbitrary nonaligned bit lengths.

## Exact conversion between errors and effective thresholds

Fix one layer. Suppose two possible complete epoch outcomes have the same X and the same true pad values at t=max(0,r−2e) chosen positions but different target secrets. Enlarge those positions to r. On the at most r−t≤2e disagreements, choose one common labeled received tuple by splitting positions between their two values so each candidate is altered on ≤e positions. The required decoder must return different outputs for this identical input, a contradiction. Therefore X and any t true pad values determine the target secret. Conversely, if effective-threshold recovery holds, any given r-tuple with ≤e errors has at least t common true pad positions between any two compatible outcomes; they thus have the same target secret. This proves uniqueness, even without efficient decoding. Lean checks the exact finite Hamming-ball midpoint and the consequent pointwise unique-decoder obstruction for words at distance at most $2e$. The privacy contradiction when t≤b follows by enlarging the known set to b.

## Converse via conditional subset entropy

Fix any exposure set C of size b and write U=[n]∖C, m=|U|. For A⊆U set
$$
g_j(A)=I(K_A;X\mid S_1,\ldots,S_j,K_C),\qquad
g_j(s)=\binom{m}{s}^{-1}\sum_{|A|=s}g_j(A).
$$
Normalize by s>0. Under a uniformly random ordering of U, the average conditional entropy per symbol of the first s pads given (X,S_≤j,K_C) is nonincreasing in s (conditional Han inequality). One elementary proof is that expected incremental entropies decrease: conditioning on one extra distinct prior index cannot increase entropy, and exchanging positions in a uniform ordering preserves its distribution. Since H(K_A|S_≤j,K_C)=Σ_{i∈A}H(K_i), its normalized average is independent of s; consequently g_j(s)/s is nondecreasing.

Independence from the pads gives the identity
$$
g_j(A)-g_{j-1}(A)
 = I(K_A;S_j\mid X,S_{<j},K_C).
$$
When |A|=d_j, privacy makes the unconditioned-on-K_A first entropy of S_j on the right equal to ℓ_j; effective-threshold recovery makes the conditioned entropy zero. The normalized chain
$$
\frac{H(X\mid K_C)}m \ge \frac{g_J(m)}m
 \ge \frac{g_J(d_J)}{d_J}
 = \frac{\ell_J}{d_J}+\frac{g_{J-1}(d_J)}{d_J}
 \ge \frac{\ell_J}{d_J}+\frac{g_{J-1}(d_{J-1})}{d_{J-1}}
 \ge \cdots \ge \sum_j \frac{\ell_j}{d_j}
$$
proves the bound. The initial inequality follows from H(X|K_C)≥H(X|S_≤J,K_C)≥g_J(m); g_0≥0. Finite output bit length ≥H(X), and uniquely decodable coding has expected length ≥H(X). Equally, g_J(m) is at most H(K_U|S_all,K_C)=Σ_{i∈U}H(K_i), so the same normalized chain lower-bounds the average pad entropy over U by Σ_j ℓ_j/d_j. Averaging over all C gives the asserted total provisioned-pad lower bound. This counts entropy of independently provisioned private pads and not their setup bit cost; bounded provisioned lengths of course bound the respective entropies.

**Statistical/decoding slack.** With I(S_all;X,K_C)≤ε and per-layer effective-threshold residual entropy bounded by Δ_j uniformly over the t_j input positions, the same proof gives
$$
H(X\mid K_C)\ge (n-b)\left[\sum_j\frac{\ell_j-\Delta_j}{d_j}
                     -\frac{\epsilon}{\min_j d_j}\right].
$$
Indeed privacy deficits λ_j=I(S_j;X,K_C|S_<j) sum to ≤ε. For error probability ≤δ_j in an effective-set decoder, the usual Fano bound is Δ_j≤h_2(δ_j)+δ_j log_2(|S_j|-1), for δ_j no larger than the random-guess error (otherwise the entropy range suffices). This does not infer an approximate effective-threshold decoder from a general probabilistic Byzantine guarantee; the exact conversion above uses pointwise zero-error.

## Matching finite-field construction

For each layer independently take a matrix A=[L|M] with m=n−b rows and n+d columns, d=t−b, in which any m columns are independent, e.g. the Vandermonde evaluation columns (1,a,a²,...,a^{m−1})^T at n+d distinct points. Give each slot an independent field pad; write its collection as K. Let S have d independent uniform field coordinates. Broadcast X=LK+MS, using m field symbols. For fixed b exposed pads, the other m pad columns are invertible and hence mask X perfectly even given S. For t good pads, the n−t unknown pad columns and d secret columns total m and are invertible. Larger layers repeat independent blocks. This simultaneously realizes both bounds, using d secret symbols, m public symbols and n fresh private pad symbols per layer block.

For efficient abstract error/erasure decoding, identify the affine coset A(K,S)^T=X by subtracting any one particular solution. Its homogeneous kernel is a generalized Reed–Solomon code of length n+d, dimension n+d−m=t and distance m+1; the parity-check matrix is the indicated Vandermonde. Erase n−r missing pad coordinates and all d target secret coordinates. Since (n−r)+d+2e=m (in the feasible positive-entropy case), the standard unique decoder recovers the vector. Equivalently the distance and two-outcome argument prove correctness without invoking a decoder implementation.

## What mobility and the idealization do and do not imply

For a fixed adaptive rule, after fixing independent auxiliary coins, a realized query path knows X, its ordered indices, and answers to ≤b distinct reads. Every such path event is a function of X and the read pads for that path; the adaptive view is thus independent of S because fixed-set privacy holds for every set. For independent epochs, the same path argument applies to products of whole epoch views, even with interleaved choices provided every retained pad value is charged to the corresponding epoch and the independent per-epoch budget is respected. Later reads do not expose old pads by model assumption (fresh independence and erasure), and authorized plaintext outputs are not part of the adversary view. If a later credential can recover a prior pad from retained public bytes, that assumption fails; this theorem neither creates forward secrecy nor proves post-compromise security of a real protocol.

Conditioned on public old history, the lower bound adds across epochs via the entropy chain rule when the private pads and secrets really are fresh independent and the requirements hold conditionally. No claim for interactive protocols or retained private correlations across epochs.

## Prior and standards comparison

- Damgård–Larsen–Yakoubov, [Broadcast Secret-Sharing, Bounds and Applications](https://doi.org/10.4230/LIPIcs.ITC.2021.10), ITC 2021 §3–4, prove precisely the n−b lower and upper coefficient when one layer has r=b+1 and each independent pad is shared with only one recipient; their larger q parameter is number of holders of each shared key, not reconstruction threshold. Do not present this traditional limit or their correlated-key model as novel.
- Balasubramanian–Ly–Li–Liu–Miller, [Secure Symmetrical Multilevel Diversity Coding](https://arxiv.org/abs/1201.1935), prove superposition sum-rate in a different model of multiple encoder outputs with a shared encoder key. The normalized conditional-subset-entropy proof technique and separate coding antecedent should be credited; this result measures a single public adjustment over independent slot pads, not total encoding rate over encoder outputs. Literature lookup did not locate the exact joint ideal public-adjustment / effective Byzantine-threshold formulation. No general priority claim. Indexed primary-literature searches were repeated; direct Google results were unavailable to inspect.
- [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) standardizes ML-KEM. The theorem neither reduces nor charges KEM encapsulation overhead, gives no game-based KEM composition theorem, does not cover quantum access to or quantum side information about pads, and makes no claim about any deployed encryption or authentication protocol.

## Two optional refinements

**Forced intermediate leakage at optimum.** For one layer, suppose b<t<n, d=t−b, with positive ℓ. Every exact public optimum H(X)=(n−b)ℓ/d necessarily reveals exactly (j−b)ℓ/d information about S to every coalition of size j between b and t inclusive. Fix C of size b. Equality throughout the normalized lower bound forces g_0(d)=0, hence g_0(A)=0 for every d-subset A (all terms are nonnegative). It also forces equality in conditional Han at d<m. Let a_i be the consecutive average conditional entropy increments used in the Han argument. They are nonincreasing; equality of the means of the first d and first m increments forces every a_i equal. In particular a_1=a_avg(m), i.e. H(K_U|X,S,K_C)=Σ_{u∈U}H(K_u|X,S,K_C). This equality is conditional mutual independence. Therefore g_1(A) is additive over slots, and every d-subset has g_1(A)=ℓ. Comparing d-subsets sharing d−1 elements (possible since d<m) gives singleton weight ℓ/d. For |A|≤d, g_0(A)=0 by monotonicity of mutual information and enlargement to a d-set. The conditional leakage identity then gives I(S;K_A|X,K_C)=|A|ℓ/d, and privacy gives I(S;X,K_C)=0. Any target coalition of size j permits such a C inside it. The restriction t<n is essential for this argument: at t=n, Han equality is tautological and a construction can allocate different amounts of a secret to different pads.

**Approximate omniscient integrity model.** The effective-set Fano extension also applies when a deterministic decoder's failure probability is ≤δ against every omniscient input replacement rule (fixed supplied r-label set, full classical outcome known to the replacement rule, every rule constrained to change ≤e positions). Select a wrong-decoding replacement for each outcome when one exists. Its failure probability is the measure of the bad outcomes, so there is a good support of probability at least 1−δ on which the decoder works for every replacement simultaneously. The exact effective-threshold collision proof applies within that good support. A deterministic effective-input decoder using whichever unique good-support target exists thus has error at most δ. This reduction does not automatically apply to bounded-view Byzantine strategies or randomized decoders with private coins unavailable to the replacement rule.


## An exact tradeoff with correlated setup

The [correlated-pad extension](CORRELATION-TRADEOFF.md) proves simultaneous sharp bounds on the public message, total marginal pad entropy, and joint pad entropy when conditional total correlation is budgeted. It allows even an average coalition budget, and its independent and correlated endpoints can be mixed at aligned rates. The setup is still supplied and trusted.

## Verification and limits

Lean checks that every square selected-column Vandermonde system on distinct field points has a unique affine solution. The independent integer replay checks 200 threshold/error profiles, 65,174 Vandermonde minors and every one of 10,633 small received tuples in a complete error-ball fixture. A separate replay compares exact probabilities across 625 concrete adaptive exposure outcomes and 78,125 ideal two-tier outcomes. Neither these tests nor the Lean module formalize the entire entropy converse, an interactive attack model, a PQ KEM, or deployment security. The separate Lean converse module checks the normalized telescoping inequality given the conditional-Han monotonicity and the layer-gain premises. It does not formalize those entropy premises. The Python files use tiny finite fields only as exact mathematical test fixtures.

## Bounded public word errors and erasures

The [public-error extension](IDEAL-PAD-PUBLIC-ERRORS.md) proves that allowing h public symbol replacements and f erased symbols adds exactly 2h+f symbols to the ideal raw optimum for aligned blocks over a sufficiently large field, even under joint nonlinear decoding. An outer MDS code meets the bound; it is not authentication. The exact replay checks 170,625 combined received words and 6,450 effective-projection ranks.
