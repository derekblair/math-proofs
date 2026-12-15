# Sharp rank-capped refresh with bounded public selector output

This is an ideal additive-refresh probability result. It is not a KEM, security or performance result for ML-KEM, physical side-channel claim, deployment recipe, or new encryption primitive.

## Model and exact Fourier design

Let V=F_q^d and 1≤r<d. A fresh selector J has probabilities p_j on at most m states. Draw a hidden pad R uniformly in an F_q-linear subspace W_j of rank at most r given J=j. It is fresh and independent of the secret and refresh history. A public output Z, if any, is only from a channel on J. It does not read the drawn pad within W_j, any share, a KEM implementation, or a correlated device.

For a nonzero linear form a on V, the Fourier coefficient of the uniform law on W_j is 1 if a annihilates W_j, and 0 otherwise. Here additive characters use the field trace; a nonzero linear image on W_j fills F_q and so cannot have identically trivial trace character. Thus the nontrivial Fourier bias is the maximum p-mass of the selector indices whose subspaces share one nonzero annihilator.

Let t=floor((d−1)/r). Any t chosen subspaces have joint span dimension at most rt<d. Therefore every such design has bias at least the sum h_t(p) of the largest min(t,m) probabilities. For m≤q^r+1 this is attained simultaneously for every law p, and hence for every later posterior on J. Embed V* linearly over F_q in the degree-at-most-t polynomials over F_(q^r), whose dimension is r(t+1)≥d. Use m projective evaluation positions, with infinity evaluating the coefficient of degree t, and let W_j be the annihilator of the kernel of that evaluation map. Its rank is at most r. A nonzero polynomial vanishes at at most t projective positions: if the leading coefficient is zero, at most t−1 finite roots may accompany infinity. This gives the matching upper bound. For sampling, the dual map pushes uniform F_(q^r) to uniform W_j.

For unequal upper ranks r_j, any set I with Σ_{j in I} r_j≤d−1 has a common nonzero annihilator. Thus the exact candidate lower bound is the maximum p-mass of these sets. It is attained for all laws when one can choose pairwise coprime monic polynomials f_j of degrees r_j: write V*=F_q[X] of degree below d and use the annihilators of kernels of the maps taking remainders modulo f_j. The vanishing indices of a nonzero polynomial have total modulus degree at most d−1 by coprimality, and the product polynomial witnesses each feasible set. This does not assert availability of a modulus list at arbitrary lengths.

The constructions use classical [Reed–Solomon evaluation](https://doi.org/10.1137/0108018), [small-bias spaces](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf) and [polynomial remainder codes](https://arxiv.org/abs/1201.1812). The result here is the exact minimax expression for this scoped selector/rank interface, not novelty for those codes.

## Bounded public output: exact minimax squared bias

Let the channel from J to Z have at most ℓ output symbols; it may be stochastic. For a sampled output z let λ_z be the largest nontrivial Fourier bias of the conditional pad. Write β=E_Z[λ_z²]. For m≤q^r+1 the minimax over pad designs on at most m states and the worst such channel is
```
β* = 1                                      if m ≤ ℓt;
β* = ((ℓ−1)t + t²/(m−(ℓ−1)t))/m             if m > ℓt.
```
The lower bound remains valid beyond the evaluation length; attainment is not asserted there.

For x_z=(Pr[J=j,Z=z])_j, the bias result gives β≥Σ_z φ(x_z) with equality for the evaluation construction, where φ(x)=h_t(x)²/(Σ x_j), and φ(0)=0. This is a maximum of convex quadratic-over-linear perspectives, hence convex. The supremum over channels for a fixed p is attained at a deterministic partition because every stochastic channel is a convex combination of deterministic ones. The worst-partition value is a convex symmetric function of p (including zero probabilities), so its minimum is obtained at uniform p by permutation averaging.

For uniform p a class of size u contributes min(u,t²/u)/m, taking empty classes to contribute zero. If m≤ℓt, all nonempty classes can have size at most t, giving 1. Otherwise, move elements from classes of size above t to classes below t until every class has size at least t; each move weakly improves the score. On sizes at least t, the convex reciprocal favors transferring surplus from all but one class to a single largest class. Indeed 1/a+1/b≤1/(a−1)+1/(b+1) for 1<a≤b. This leaves ℓ−1 classes of size t and one residual class, giving the expression.

With two or more possible public symbols, two general lower bounds are useful even beyond the evaluation length. First, a category consisting of a highest-probability state forces β≥max_j p_j. Second, a category consisting of a maximizing annihilator's states forces β≥λ without conditioning, since conditional bias there is 1. In particular the latter is at least (q^(d−r)−1)/(q^d−1) by averaging annihilator mass over nonzero covectors. The model uses the expectation of the squared conditional **maximum**; this is distinct from placing a fixed character before the expectation.

## Composing within a scoped ideal model

In the one-step [ideal Shannon setting](refresh-ideal-shannon.md), exogenous Z is independent of the secret and initial uniform share. Conditioning on Z=z substitutes λ_z in its one-step logarithmic bound. Jensen substitutes β for λ² in log₂(1+τ(k−1)λ²), for the same prior peak factor τ and local partition cap k. The allowed quantum side information there remains correlated only through the secret, not choosing tests.

For **classical continual refresh**, let a policy observe only one current holder per epoch and output one of at most L local partition cells, choosing this policy from its observed history. At each transition it may also choose the bounded selector channel from the entire previous local transcript, before the fresh selector/pad draw, and see its public output before selecting the next local test. The ideal process resets the share to independent uniform but uses the same conditional public label law. Fix the secret and any policy coins. Suppose β_e uniformly upper bounds E[λ_{v,z}²|v] at transition e, where v is the preceding observed prefix. No other physical or quantum interface is in this model.

Here is the stopped-likelihood argument. With live prefix v weighted by its ideal probability, write F_v=M_v+R_v for the normalized true hidden-state density relative to uniform; R_v is centered. Let A_e be expected squared prefix likelihood over stopped and live prefixes and B_e the expected centered density square on live prefixes. Reporting the public z does not change F_v since its law is identical given v and independent of the hidden state. The conditional convolution contracts R_v by λ_{v,z}. A local cell C of ideal mass u changes the prefix likelihood by the cell mean of this convolved residual. Averaging its square and using the centeredness gives A_{e+1}≤A_e+β_e B_e. This includes locally stopped branches.

For k>1, stop after reading and reporting a cell if u<kλ_{v,z}². Its total ideal probability at that transition is at most kLβ_e. On live cells, the new centered density consists of the centered constant term M_v(1_C/u−1) and the centered convolved term 1_C P_{v,z}R_v/u. Their norms in the weighted direct sum are bounded by sqrt((L−1)A_e) and sqrt(B_e/k), respectively. For the second, sum over live cells using u≥kλ² and the contraction; if λ=0 the term vanishes. Minkowski gives a recurrence for sqrt(B_e), and initial stationarity has A_0=1,B_0≤L−1 after the initial local observation. Thus B_e≤(L−1)A_e/(1−k^(−1/2))². Iterating A_e and transferring from stopped to full transcript loses at most ideal abort mass, since all nonaborted terminal fibers are singleton. Consequently
```
TV ≤ min(1, 0.5 sqrt(exp(c_k (L−1) Σ_e β_e)−1) + k L Σ_e β_e),
c_k = (1−k^(−1/2))^(−2).
```
If L≥2, the leading small-error bound is 0.5 sqrt((L−1)Σβ_e) plus a higher-order term. If L=1, no secret-dependent local output exists. This does not cover reused selectors, readout within the subspace, combined share reads or adaptive quantum instruments.

For conditional quantum composition, the previously scoped resource-simulable model is only invoked with **exogenous** label channels: conditional on a full public path, fresh selector posteriors factor over transitions. Applying its fixed-emission bound then averaging by Jensen permits the same RMS substitution. There is no reduction for a channel chosen from quantum or share-sensor responses. In the matched example below we use the conservative sufficient allowance 10 sqrt((D−1)Σβ_e) for that existing model. With its parameter 9/4, for x²=(D−1)Σλ_z² and x≤1/5 the earlier bound is ≤5x since exp(9x²)≤1/(1−9x²); for x≥1/5 use the trivial TV bound. The factor two is the existing resource-comparison allowance, not a new implementation-level theorem.

## Matched numerical illustration, not a post-quantum protocol

Take the ideal dimension d=512 over F₂, D=16, 8,759 fresh transitions, and the same sufficient allowance below 2^(−128). A sampler spends j fixed fair bits on selecting J and r on drawing from a proper rank-capped subspace. The tested inequality is Kβ<1 for K=100·15·8759·2^256.

- With a hidden selector, choose j=r=142, t=3 and β=(3/2^142)². This uses 284 fair bits, versus 298 for the earlier matched construction and 512 for the full uniform draw. It is optimal among the stated evaluation implementations with j≤r. In the unrestricted hidden-selector proper-subspace model, the analyses here leave 283 or 284, not an exact global optimum.
- If one arbitrary public binary output on J is allowed, the universal singleton and ambient average bounds require j≥280 and r≥280 under this exact sufficient criterion. The choice j=r=280 realizes β=1/(2^280−1), hence exactly 560 fair bits within the **proper-subspace** family. The 512-bit full uniform pad is better under this specification. These are certificate criteria, not lower bounds on actual indistinguishability or consequences of any particular physical leakage.

For the hidden-budget lower check, the ambient bound rules out r≤139 at this threshold, and the largest-t bound plus integer enumeration leaves only (r,j)=(140,142) among budgets ≤282. Let N be the number of selector labels annihilated by a uniformly sampled nonzero covector, with repeated orientations counted with their label multiplicities. Conditional on annihilating one W_i, the probability of annihilating another is at least (2^(512−2r)−1)/(2^(512−r)−1), because its additional independent rank is at most r. Therefore max N≥1+E[N(N−1)]/E[N]>4 in that remaining case. The integer bound max N≥5 violates the chosen bias certificate, leaving the stated 283-bit lower bound without resolving 283 versus 284. The exact rational inequalities are in the replay.

The 512-bit size is only an ambient-size comparison with the seed representation discussed by [NIST](https://csrc.nist.gov/Projects/Post-Quantum-Cryptography/faqs). [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) standardizes ML-KEM; [SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) is KEM guidance. No ML-KEM change, security claim, speed comparison or recommendation follows from this storage illustration.

## Checks

The exact synthetic replay checks 336,430 integer partition shapes, 28,152 Fourier coefficients, 126 weighted evaluation cases, 10,860 label maps, 1,944 mixed-rank cases and the exact numerical arithmetic. The Lean companion checks the convex perspective, reciprocal transfers and arithmetic margins, not the whole refresh/composition proof. No priority claim.
 The independent online replay checks all likelihood and stopping inequalities for 150 synthetic history-dependent policies using exact rationals.
