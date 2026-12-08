# A scoped uniformity audit of Mazor–Pass Remark 9

December 8, 2026. Primary source: [Mazor and Pass, ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/download/), §§4.6, 5, Remark 9. The goal is to account for the constants once the parameters grow with input size. This dossier assumes the structural polynomial counting and decoding identities from the preprint. It is not a validation of all these identities, a new SAT algorithm, or a priority claim.

Put x=ln N, δ=C ln(x)/√x, g=ceil(1/δ), k=ceil(256 δ^-2 ln(1/δ)), u=2k, K=g^u, L=binom(2k,k). Use sufficiently large fixed C and asymptotically large N. The RIR advice bound at parameter δ/4 is (2k+1)^2 exp(-δ²k/32)=o(δ), since the exponential is at most δ⁸ and the prefactor is O(δ⁻⁴ ln²(1/δ)). Furthermore ln K=(128/C²+o(1)) ln N and ln L=O(ln N / ln ln N). In particular one may take K≤N^(1/10) and L=N^o(1).

## Address balance and advice overhead

Order the K variable addresses by diagonal orbits of addition of (1,...,1) modulo g. Repeat this ordered list until all N variables have an address. Every address has load at most ceil(N/K), while each color of each coordinate has load at most ceil(N/g): every full orbit supplies each color once, and a partial orbit supplies each color at most once.

Group predicates by the multiset of addresses of their at most three neighbors, then assign the predicates of each type evenly among the K predicate addresses. For a fixed variable address τ, the number of incidences at that address is at most 3 ceil(N/K). For a fixed predicate address ω, the contribution from each type is at most its proportional 1/K share plus its multiplicity of τ, at most three. There are only O(K²) multisets of size one through three containing τ. Thus the number of incidences of each ordered address pair (ω,τ) is at most 3N/K²+O(K²). Constant predicates can be handled separately.

A family of K² RIR copies, one for each ordered pair of background addresses, supplies exactly L slots to each ordered incidence-address pair: for each binary address of an RIR entry, the required background addresses are uniquely determined by the intended pair and that entry's bits. Repeat the whole family ceil(maxPairCount/L) times. The resulting total number of slots is bounded by 3N+O(K⁴+K²L)=3N+o(N). Therefore the total advice at rate δ/4 is at most δN for large N. This explicitly bounds padding instead of using a fixed-parameter O(1).

## Exact arithmetic overhead

The subset-sum hint and inclusion–exclusion decoders use integer coefficients; the explicit per-block tables have size polynomial in 2^u and L. For fixed advice, each marked affine decoder has coefficient ℓ₁ norm 2^{O(u)} even after combining repeated variable occurrences. Multiplying O(N) constant-arity Boolean multilinear forms gives O(Nu+N)-bit integer coefficients, including summing at most 2^N assignments. Partial products and the factored cluster sums can use the same bound. Each marking degree is at most 3N, so a dense table has at most (3N+1)^u entries. Naive exact arithmetic and explicit table construction incur at most O(u ln N) additive overhead in the logarithm of the running time, below Nδ ln(1/δ). The cluster budget has exponent ceil(N/g), and the advice and cross-incidence terms have exponents O(δN) and O(Nδ ln(1/δ)). Thus the scoped audit recovers the claimed O(N (ln ln N)^2/√ln N) bounded-occurrence exponent in the logarithm of the running time, assuming the preprint's counting identities.

Separately, if the preprint's clause-exponent Corollary 11 is valid, the established [counting sparsification lemma of Dell et al., Appendix A](https://eccc.weizmann.ac.il/report/2010/078/revision/1/download/) transfers it to an arbitrarily small fixed variable exponent for exact unrestricted #3SAT. The leaf sets must be disjoint; the decision disjunction in Mazor–Pass Corollary 12 cannot simply be summed. This conditional transfer does not establish P=NP, or a circuit-size-independent exponent for unrestricted circuits.

## Exact small checks

Run `node research/dossiers/gir-remark9-parameters/check.cjs`. The author diagnostic checks 240 bounded-degree synthetic bipartite graphs, 198,552 pair bounds, 1,774 coordinate loads and 78,269 compatibility slots. These controls do not execute the counting algorithm or establish its correctness. Independent review and Lean are not claimed.
