# Finite-field CAPP audit: periodic Hermite data can miss a large acceptance gap

Research note, December 2, 2026. No general SAT/CAPP algorithm obtained, and no signed equality-mass claim. This is a decisive obstruction to the particular route “recover high-precision MAJ∘MAJ acceptance from low-modulus score moments” if the probes are fixed and scores are otherwise opaque.

## Exact indistinguishability theorem

Fix any nonempty finite list of integer moduli q≥2, with highest probed moment order r_q≥0. Let K=Σ_q(r_q+1), P=max q and a=2^{max_q v₂(q)}≤P; assume K≥2 (add a redundant copy if needed). There exist two polynomial-size unweighted-majority score systems on K−1 Boolean inputs when P, K are polynomially bounded in the input scale, and one common majority threshold, with these properties:

1. For every listed modulus q, every residue t, and every 0≤j≤r_q, the exact integer count Σ_x S(x)^j [S(x)≡t (mod q)] is identical in the two score systems.
2. Their acceptance probabilities at the common threshold differ by binom(K−1,floor((K−1)/2))/2^{K−1}=Θ(1/√K).
3. The unit-wire representation sizes are O(a K² P), up to a constant; the score functions consist only of input projections, Hamming-count thresholds, their complements, and padding constants. Unweighted MAJ∘MAJ means repeated wires and negated literals are allowed as in Chen–Williams. The theorem concerns a score-only oracle transcript, not an algorithm allowed to inspect the source description arbitrarily. Probes chosen adaptively beyond the fixed list need not be fooled.

### Construction and proof

Choose an integer L>2KP. For each q make r_q+1 copies of a weight w divisible by q such that w/a is an odd integer in [L,L+2P]; just take an odd multiple of oddpart(q) in the interval. Let weights be indexed i=1,...,K. Sample the first K−1 bits independently uniformly, and let the final bit be their parity in S_even and its complement in S_odd. This makes the full K-bit word uniform over the corresponding parity class. For now take the score to be Σ_i w_i z_i. The signed ordinary generating polynomial of the two histograms is
   D(X)=Π_i(1−X^{w_i}).
For every q this is divisible by (X^q−1)^{r_q+1}. Decompose D(X)=Σ_{t=0}^{q−1}X^t D_t(X^q). The factor is entirely in X^q, so each D_t(Y) is divisible by (Y−1)^{r_q+1}. Its derivatives up through order r_q vanish at 1, implying each signed power moment in the integers t+qj of degree at most r_q vanishes. The statement remains true if both scores are shifted by the same nonnegative constant, since multiplication by a monomial preserves the divisibility.

All scores at Hamming count l lie in [a l L,a l(L+2P)]. Since L>2KP, consecutive slabs are strictly separated. For j=floor((K−1)/2) put the comparison threshold just between slab j and j+1. Difference between either upper or lower cumulative probability is
   |Σ_{l=0}^j (−1)^l binom(K,l)| / 2^{K−1}
   = binom(K−1,j)/2^{K−1}.
This proves the claimed gap without a local limit theorem. In particular, when total derivative budget K≤n and polynomial q, one cannot get o(n^−1/2) worst-case additive precision from this transcript, notwithstanding even exact arithmetic. This does not rule out constant-error CAPP, nor other inverse-polynomial settings with fewer or more observations.

For the circuit representation, with H_j=[Σ_{i<K} z_i≥j] the parity of the K−1 free bits is Σ_{j=1}^{K−1}(−1)^{j+1}H_j. The complement is 1 minus it. Multiply by w_K, replace every negative occurrence by its complementary threshold and an intercept, and realize positive integer coefficients by duplicates. Take a common shift C≥0 making both intercepts nonnegative and add constant-one gates as needed, so both raw scores are S_even+C and S_odd+C, retaining equal moments. Pad the two systems to equal width with zero gates, and use the common threshold shifted by C (convert to standard majority by identical constant padding). The total width O(K a L) is O(a K² P) for L=2KP+1. Taking K−1≤n and padding ignored variables scales all counts by a common power of 2.

## Positive capability and actual failure of attempted cubic-width method

The histogram polynomial H(X)=Σ_s count(S=s) X^s is determined by all congruence-conditioned moments iff their polynomial annihilator is of degree exceeding the known score maximum m, when considering arbitrary real histogram vectors. Indeed the homogeneous kernel consists exactly of multiples of lcm_q (X^q−1)^{r_q+1}: necessary/sufficient by the same residue-class derivative argument. Distinct primitive d-th roots contribute multiplicity 1+max_{q:d|q} r_q. Thus this gives an exact constructive recovery by rational linear algebra when the degree criterion is met, and an instance-specific certified CAPP interval by linear programming on nonnegative histograms even when it is not, but the theorem above shows the latter interval need not be small.

The speculative speedup chose about P² Fourier roots from small moduli and j derivative layers, aiming to reconstruct m=Θ(j P²) at cost governed by p+j. For ordinary polynomial-moment counting by per-prefix p-adic lifting, however, weights as large as m^j require j log m extra output precision *inside* the modular-indicator lifting degree O(p·precision), not additively outside it. With a single-characteristic lift this spends p j (up to logs). Omitting this cost yields a fictitious cubic-width speedup. Modular weighted moments computed only mod p also do not help, since S^j mod p is constant within a residue class. Needs an actually new mixed-characteristic batch-count or bounded-coefficient alternate interpolation. No claim of a lower bound on such an alternate algorithm.

Primary checkpoints: Chen–Williams CCC 2019 https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf (Theorem 3 and Cor. 10, inverse-poly CAPP implication, not solved here); recent near-cubic **wire** CAPP/analysis resource https://eccc.weizmann.ac.il/report/2026/167/ Thms 2.1–2.2 (not unrestricted poly-width); recent OpenAI fixed-arity tensor contraction https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026 (does not directly handle arbitrary gate input incidence). The signed-product construction above is elementary, no claimed novelty.

The accompanying [exact replay](modular-hermite-capp-replay.js) checks 32 pairs, 2,290 moments, the majority wire representation, and the exact binomial acceptance gap. The proof handles arbitrary fixed probe lists by construction.
