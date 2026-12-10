# Scalar polynomial-time Byzantine decoding for the dual privacy code

The [dual policy theorem](DUAL-PRIVACY-OUTAGE-PROFILES.md) handled several exposure profiles with low share width, but left efficient worst-case error correction open. Its dual subspace has a more specific structure than an arbitrary linear access code: a projection after a whole-domain outage yields **ordinary scalar generalized Reed–Solomon syndromes** across the physical sites and the missing secret coordinate.

**Theorem.** The dual privacy construction retains its share width Σ_j binom(m−t_min−1,d_j) and admits polynomial-time reconstruction for each original recovery mode d_j whole domains down, e_j identified site erasures and b_j arbitrary erroneous sites, whenever the model's exact pairwise coverage inequalities hold at f_j=e_j+2b_j. This gives the earlier minimum-of-two share-width bound with polynomial-time mixed fault decoding in either implementation. It assumes an honest dealer, labelled site/slot replies and a trusted decoder. It does not establish active confidentiality of an encrypted envelope or malicious-dealer security.

At 151 logical slots across 130 sites, three symbols per slot now suffice simultaneously for both privacy alternatives (one whole domain plus 63 sites, or two whole domains plus 28 sites) and for efficient correction of **4 erroneous sites with one domain down or 19 with all up**. The matched erasure-only limits are still 8 and 38, respectively; the modes allow mixtures with the same e+2b budgets. Raw illustrative framing remains 181,200 bytes, not a benchmark.

## A parity identity per transposed block

For each original recovery mode j, the temporary transposed primal has a component with privacy budget d_j whole domains and f_j sites. Let W_j be the ambient observable space of that component's fixed largest-outage wedge code, α_j its secret direction, and W_{i,j} the local observable subspace for domain i. Associate public bases of W_{i,j} to the share positions in a slot.

Write the j-th temporary primal's state as an arbitrary dual-valued polynomial Y_j of degree ≤f_j. Across components, these vector polynomials are unconstrained in the linear code: their temporary secret coordinate is defined by
```
s = Σ_j Y_j(0)(α_j).
```
Conditioning on s produces exactly the uniform additive-pad sharing used in the transposed construction. A word of its orthogonal code consists of the actual secret coordinate S and, in each position of block j at physical point x, field coefficients whose linear combination of the public basis is an observable vector z_(i,x,j)∈W_{i,j}. Orthogonality against an arbitrary coefficient in Y_j gives, separately for every j and 0≤k≤f_j,
```
Σ_(i,x) x^k z_(i,x,j) + [k=0] S α_j = 0 in W_j.
```
Here the sum runs across all logical slots, and all slots at the same physical point use the same x. This is just the defining dual code equation, not an extra sender commitment.

## Project to one symbol per physical site

To decode original recovery mode j, let D be the absent domain set, filled to size d_j if fewer are absent. In the j-th temporary primal code, the sum of the W_{i,j} for i in D is a codimension-one hyperplane complementary to α_j, by the Vandermonde exposure argument. Let φ_D be the public linear map vanishing on that hyperplane and sending α_j to 1. Discard any supplied replies in D. For each physical site x, compute
```
ξ_x = Σ_(i outside D at x) φ_D(z_(i,x,j)).
```
A site containing only absent domains has known zero aggregate. At any uncorrupted site all its available slots supply the correct aggregate. An erased site removes one aggregate, and arbitrary replies at a corrupted site can alter only that site's single aggregate. Applying φ_D to the vector parity equations now gives
```
Σ_x x^k ξ_x + [k=0] S = 0, for 0≤k≤f_j.
```
Hence the extended vector (S, ξ_1,…,ξ_N) is in the nullspace of a Vandermonde parity matrix on the N+1 distinct points (0,x_1,…,x_N). The secret position is a known additional erasure. No honest slot's personal secret key or correctness proof is needed for this algebraic step.

## Decode the scalar word

For an evaluation point a among the N+1 points, write λ_a for the inverse of the product of (a−a′) over all other points. Every vector z_a=λ_a P(a) with deg P<N−f_j lies in the parity nullspace: for each row k≤f_j the degree of X^k P is at most N−1, so its degree-N coefficient in Lagrange interpolation is zero, which is exactly Σ_a a^k λ_a P(a). The Vandermonde parity matrix has rank f_j+1, so the exhibited dimension N−f_j is the entire nullspace. Thus this is a scalar generalized Reed–Solomon code of length N+1 and distance f_j+2.

Divide each available aggregate by its public multiplier and apply ordinary [Berlekamp–Welch decoding](https://people.csail.mit.edu/madhu/papers/1992/gemmell.pdf), retaining the secret point as an erasure. The only condition beyond correctly labelled coordinates is
```
(e_j+1) + 2b_j ≤ f_j+1,
```
which holds by choice of f_j. Multiply the decoded value at zero by λ_0 to recover S. The projection and aggregate operations and scalar decoding are polynomial in the represented dimensions; one may use dense linear algebra without any exponential enumeration of fault patterns. This proof covers adversarial errors inside the declared radius, not guaranteed detection or confidentiality outside it.

## Replay and scope

An exact GF(17) check verified 966 weighted monomial/parity identities and 1,890 mixed-error/erasure scalar decoding cases for lengths through 12, including erasure of the secret coordinate. The full general claim is a written proof; no fixed system benchmark, new encryption primitive, Lean verification, independent review, or production-security validation is claimed.
