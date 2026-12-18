# Exact public-helper frontier for tiered active custody

This is a finite, ideal authenticated-domain wrapper theorem. It neither alters ML-KEM nor proves computational security for a deployed system. It bounds and attains the added public helper, not native ciphertext bytes; independently authenticated enrolment, fresh ideal pads, physical custody, and admission to a protected sink are separate assumptions.

## Model and theorem

There are \(n\) domains with independent finite classical setup blocks \(X_1,\ldots,X_n\) already shared with a trusted issuer. For the lower bound each whole block includes all persistent private decoding information available to that domain; there is no extra shared hidden state, old secret-bearing transcript, or replayable backup. The issuer sends one authenticated public frozen header \(W\), which may use arbitrary computation or issuer coins.

The system protects a tuple \(S=(S_1,\dots,S_m)\), where \(S_j\) takes \(2^{\ell_j}\) equally likely values (or more generally a finite alphabet with \(\ell_j=\log_2|\mathcal S_j|\)); the full tuple is **jointly uniform** even given \(W\) and any \(f\) gathered setup blocks. An arbitrary subset \(P\) of the tiers are externally prescribed: their tuple \(S_P\) is jointly uniform and independent of **all** setup blocks before the header. Generated tiers need not be independent of the setup; their joint secrecy with prescribed tiers still applies. Other permitted public information should be fixed as policy context, or accounted for in \(W\); condition on a public pre-enrolment context only if the stated setup independence is valid there.

Tier \(j\) must be deterministically recoverable from the header plus any \(t_j\) authentic opaque setup-block replies, with \(f<t_j\le n\). Equivalently for the converse, one can require active recovery from \(n-a_j\) replies despite up to \(b_j\) arbitrary **wrong payloads** under authentic labels, with \(t_j=n-2b_j-a_j\). Physical faults and admitted numeric budgets are premises; correct payloads go privately to a trusted decoder that releases only the authorised result. Sender honesty and real input authenticity are independent of the abstract payload-fault model. If a wrong-reply domain also discloses its true setup block, that disclosure consumes one of the f capture positions; the (a_j,b_j) correctness bounds alone do not expand the secrecy budget.

For every \(f\)-set \(F\), every \(x_F\) of positive probability and every header value \(w\),
\[
 \Pr[W=w\mid X_F=x_F]\le
 2^{-\sum_j ((n-t_j)/(t_j-f)+{\bf1}_{j\in P})\ell_j}.
\]
Thus the displayed exponent lower-bounds pointwise conditional header min-entropy and hence conditional Shannon entropy, as well as the number of bits required by a fixed-length header. It applies to arbitrary nonlinear or randomized wrappers. If each entire setup block has at most \(2^\kappa\) values, necessarily
\[
 \kappa\ge\sum_j\frac{\ell_j}{t_j-f}.
\]
For block sizes \(\kappa_i\) the same proof gives \(\sum_{i\notin F}\kappa_i\ge(n-f)\sum_j\ell_j/(t_j-f)\) for every \(F\). No sufficiency is claimed for arbitrary unequal sizes. With equal-size independent uniform field pads, **both** bounds are simultaneously attained for \(\ell_j=(t_j-f)r_j\log_2 q\), any integers \(r_j\ge1\), and a finite field of size \(q\ge n\). Bit packing at nonmultiples incurs rounding and is not an exact finite-bit achievability claim.

### Why active faults require exactly these effective thresholds

Take a fixed public header value and two genuinely supported arrangements with distinct tier-\(j\) target values but identical setup blocks at any prescribed \(t_j\) sites. Partition the other \(2b_j+a_j\) sites into \(a_j\) erasures and two \(b_j\)-site sets. A vector of syntactically valid opaque replies can agree with the first arrangement on one set and the second on the other, so is explainable to the decoder by either arrangement within its permitted fault budget. Exact decoding would be impossible. It follows that any \(t_j\) originals plus \(W\) determine \(S_j\). This is a finite model indistinguishability argument, not an operational procedure for generating bad reports. For the construction below the usual Reed–Solomon unique-decoding rule attains that converse: Hamming distance \(n-t_j+1>2b_j+a_j\).

## Pointwise converse

Fix \(F,x_F,w\) of positive probability and work under the posterior distribution conditioned on them. Write \(N=n-f\), \(T_j=t_j-f\), let \(X\) denote the remaining \(N\) blocks, and order tiers so \(T_1\le\cdots\le T_m\) with ties allowed. Now every \(T_j\)-subset of these blocks determines tier \(j\), and the posterior \(S\) is independent uniform across tiers by the secrecy premise.

For any conditioning variable \(Z\) under this posterior define
\[
 h_s(Z)=\frac1{s\binom Ns}\sum_{|A|=s}H(X_A\mid Z).
\]
The average entropy per coordinate is nonincreasing in subset size: for each fixed \((s+1)\)-set, the sum of the \(s+1\) entropies after omitting one coordinate is at least \(s\) times its entire entropy by the chain rule and conditioning reducing entropy, and averaging yields \(h_s(Z)\ge h_{s+1}(Z)\). This is the standard conditional Han subset inequality. For tier \(j\), deterministic decoding and uniformity give exactly
\[
 h_{T_j}(S_{<j})=\ell_j/T_j+h_{T_j}(S_{\le j}).
\]
Telescoping in increasing threshold from \(h_1(\emptyset)\) to \(h_N(S)\) yields
\[
 \sum_{i\notin F}H(X_i)\ge \sum_j N\ell_j/T_j+H(X\mid S).
\]
All tiers together are functions of all \(X\) in this posterior, so \(H(X)-H(X\mid S)=\sum_j\ell_j\). The resulting posterior total correlation is at least
\[
 \mathrm{TC}(X)=\sum_i H(X_i)-H(X)\ge \sum_j (N/T_j-1)\ell_j.
\]
Nonnegativity of \(H(X\mid S)\) and the alphabet bounds give the setup-slot inequality.

Before conditioning on \(w\), the reference distribution conditional on \(x_F\) is the product of the original marginals of \(X\) and the uniform prescribed tuple \(S_P\), by the independence assumptions. The posterior of \((X,S_P)\) has density at most \(1/\Pr[W=w\mid x_F]\) against this product, by Bayes' rule (including randomized W). Therefore its information divergence from that product is at most \(-\log_2\Pr[W=w\mid x_F]\). On the other hand the same divergence decomposes into posterior total correlation, nonnegative individual-marginal divergences, and \(\sum_{j\in P}\ell_j\) since \(S_P\) is a deterministic function of \(X\) given the already fixed header and captured blocks. Together these prove the pointwise exponent. No independence is assumed after the public header; the product reference is specifically the pre-header distribution.

## Matching construction in field words

Each block \(X_i\) contains independent \(r_j\) uniform symbols for every tier \(j\). Work independently per tier/stripe on \(n\) distinct evaluation points \(a_i\) in \(\mathbb F_q\). Public offset coordinates have predetermined identities and are only corrections; zero offsets at the anchor positions are not transmitted. Write \(L_j=t_j-f\).

* **Generated:** Interpolate a polynomial of degree \(<t_j\) through the raw pads of any fixed \(t_j\) domains. Declare its highest \(L_j\) coefficients to be the target. For the \(n-t_j\) other domains publish polynomial evaluation minus their original pad. The polynomial coefficients are independent uniform by interpolation, and the offsets independent uniform conditional on the full polynomial by independence of the other pads.
* **Prescribed:** Set the highest \(L_j\) coefficients to the externally prescribed uniform vector; choose the lowest \(f\) coefficients by interpolation to match the raw pads of any fixed \(f\) domains (no coefficients to choose when \(f=0\)). Publish polynomial evaluation minus original pad on the \(n-f\) other domains. The low coefficients are uniform independent of the target, and the offsets again are independent uniform conditional on the entire polynomial.

Given W, observing any f original pads is equivalent to observing evaluations at those f points. The map from the lowest f coefficients to those evaluations is an invertible square Vandermonde matrix, so these evaluations do not reveal any target coordinate. All stripes independently satisfy the property, hence the full target tuple is uniform even given W and f entire setup blocks; furthermore correctly authorised disclosure of some tiers through the model does not compromise the unopened tiers. Adaptive classical capture of at most f distinct domains has the same guarantee: the likelihood of a fixed capture/release path depends only on its already exposed values and external randomness, and every allowed fixed captured set has the same target marginal conditional on W. No coherent probing, transient-state reads, downstream key-dependent output, or corruption of the protected sink is modelled.

A known-good response plus its public offset gives a polynomial evaluation; a wrong payload still counts as at most one domain error. Decode each stripe using the declared error and absence budgets; honest coordinates and distances are unchanged. Local purpose grants must separately bind the entire immutable registration, epoch, tier, output sink and authorised operation before opening. Rank/recovery success alone is not an authorisation signal, nor is an authenticated reply proof of correct content. Capturing a service that can privately reconstruct arbitrary other tiers outside those exact grants is outside the model. If the adversary can see a released key, it is not an unopened test target.

Each tier's public payload is \((n-t_j)r_j\) field words generated or \((n-f)r_j\) prescribed, and per-domain total pad payload is \(\sum_j r_j\). These equal the lower bounds exactly; W is uniform even after conditioning on any allowed f captures in this construction. For example with n=24,f=3, error budget 3 and erasure budget 5 give t=13. Ten field words of target then require exactly 11 field words of generated helper or 21 for a separately prescribed target. With \(q=256\) and four stripes, that is 40 target bytes, 44 or 84 helper bytes, and 4 bytes of ideal pad at each domain. No native capsule, signature, authentication, framing, decode-workspace or sender/worker setup bandwidth is counted in those numbers.

## Relation to standard components and earlier work

[FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) defines unmodified ML-KEM, and [SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) gives use guidance. Native independently established ML-KEM records can be considered a possible supplier of fresh per-domain pads **only under a separate matched ideal-pad abstraction**, with authoritative per-domain setup, no extra disclosed pad/persistent state outside the model, and encapsulation/decapsulation correctness accounted for. This theorem proves no reduction for adaptive revelation of native long-term decapsulation keys, coherent access, unauthenticated public-key records, or general IND-CCA security. It does not change ML-KEM or assert it is quantum-proof. The mathematical result is about compartment and grant isolation under the stated ideal model.

[Damgård–Larsen–Yakoubov, Broadcast Secret-Sharing (ITC 2021)](https://doi.org/10.4230/LIPIcs.ITC.2021.10) already give the prescribed \(t=f+1\) entropy-rate special case (one-recipient private keys) and broader subset-correlated setup. [Chou's public-channel distributed secret sharing](https://arxiv.org/abs/2110.10307) and [Sultana–Chou's rate-limited schemes](https://arxiv.org/abs/2505.04076) treat asymptotic correlated-source rates, while [Yeung–Zhang's symmetrical multilevel diversity coding](https://doi.org/10.1109/18.749006) is the established entropy/superposition background. The scope of this packet is the finite per-header min-entropy bound, mixed generated/prescribed exact active threshold tiers, and the matching helper/storage accounting, not priority for subset entropy, MDS sharing, or generic public-channel secret sharing. No Lean or operational test.


## Fractional-cover corollary for a single irregular recovery tier

If effective recovery sets are nonuniform, fix the allowed captured set \(F\), its value, and a header value as in the converse. Every residual set \(A=C\setminus F\) of unknown coordinates from an effective recovery set C still determines the target once \(F,W\) are fixed. Ignore any impossible policy that permits \(C\subseteq F\). Put fractional weights \(\lambda_A\ge0\) on these nonempty residual sets with \(\sum_{A\ni i}\lambda_A\le1\) for each remaining coordinate i, and set \(c=\sum_A\lambda_A\). The pointwise header bound becomes
\[
 -\log_2 \Pr(W=w\mid X_F=x_F)\ \ge\ (c-1+\mathbf 1_{\rm prescribed})\ell.
\]
To see this, let \(b_i=1-\sum_{A\ni i}\lambda_A\). Subadditivity bounds \(\sum_i H(X_i)\) below by \(\sum_A\lambda_A H(X_A)+\sum_i b_i H(X_i)\). Each \(H(X_A)=\ell+H(X_A\mid S)\); replace the leftover singleton terms by \(H(X_i\mid S)\). The weighted subsets and singletons now cover each coordinate with total weight exactly 1, and chain rule in any fixed coordinate order gives a lower bound \(H(X\mid S)\) (each subsetwise chain conditions on no more than the full chain). Thus \(\mathrm{TC}(X)\ge(c-1)\ell\), and the same posterior KL proof finishes. Maximizing c is an ordinary fractional packing LP for explicit effective sets. This is a lower bound only for irregular instances; the threshold MDS attainment need not extend to other families.

## Exact controls

The companion uses GF(4), only synthetic independent pads and a literal finite decoder; no ML-KEM implementation or test. It checks 15,744 single-tier input setups, 57,600 independent reconstruction cases and 4,716 exact privacy branches. Three joint two-tier profiles (both generated, first prescribed, second prescribed) check 86,016 total input tuples and 4,032 exact joint privacy branches, including uniformity of the helper conditioned on allowed captures. Four toy active distance profiles check 996 source/response cases and 1,536 possible literal transcripts. The proofs, rather than those small checks, establish the general entropy statement.
