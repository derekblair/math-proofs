# Duality compresses simultaneous privacy and outage profiles

In the identity-aware topology model, specify a finite list of exposure profiles (t_i,c_i): up to t_i whole domains and c_i additional sites. Independently specify recovery profiles (d_j,f_j): up to d_j whole domains absent and f_j additional physical erasures. A whole-domain event affects only that domain's slots; a site event affects all slots there. Assume m−t_i−d_j≥1 for every pair of profiles and a nonconstant field-valued secret.

**Theorem.** On any fixed topology, simultaneous perfect sharing is possible exactly when, for every i,j, every set of m−t_i−d_j domains meets at least c_i+f_j+1 physical sites. It can be realized by an explicit linear code with at most
```
min( sum_i binom(m−d_min−1,t_i), sum_j binom(m−t_min−1,d_j) )
```
field symbols per slot, where d_min and t_min are minima over their respective lists. Optional dominated profiles can be dropped. The second bound comes from taking a code dual, **not** splitting the original secret once per privacy profile. Erasure decoding and uniform encoding are polynomial in the dimensions of the represented code. No assertion of optimal share rate or efficient Byzantine decoding for the dual variant.

**Example.** The existing 151-slot, 130-site four-domain topology with pair coverages 72 and rosters (38,38,38,37) can support both privacy profiles
```
one whole domain plus 63 sites;
two whole domains plus 28 sites,
```
and simultaneously both previous recovery profiles: 8 site erasures with one whole domain down, or 38 with all up. The dual construction uses **three symbols per slot**, the same field-payload size as the earlier code that guaranteed only the first exposure profile. The nondual separate-pad method uses six. The 29-site version of the second profile is impossible at 151 slots under the same recovery requirements: some roster has ≤37 slots, but would have to span at least 29+8+1=38 sites. These are modeled disclosure alternatives, not a promise to survive two whole-domain outages or arbitrary endpoint compromise.

## Exact criterion and the direct code

Fix i,j and an r=m−t_i−d_j subset U. Split its complement into t_i exposed and d_j unavailable domains. If it meets at most c_i+f_j sites, arrange physical losses on up to f_j of them, so an allowed exposure can cover every remaining U slot from its additional c_i sites. Together with the fully exposed t_i domains that reveals the recovery transcript for two secrets, a contradiction. This necessity does not depend on linearity, balanced counts, or a share-size bound.

For sufficiency with the first symbol bound, let the dealer additively split the secret into independent uniform field pads subject to their sum being S, one pad per exposure profile. For the i-th pad use the [single-code construction for every outage mode](SHARED-CODE-FOR-ALL-OUTAGE-MODES.md), with t_i,c_i fixed. Its largest r is m−t_i−d_min. Thus it stores binom(m−d_min−1,t_i) field elements per slot. Every authorized recovery profile recovers every pad. An exposure fitting profile i gets a view independent of that pad. The other pads can be revealed entirely: they are jointly uniform independently of S, and after they are fixed the remaining pad is S minus a constant. Independent construction randomness makes their sharing transcripts harmless. This is the first bound.

## Linear duality gives the transposed code

Let C be a linear subspace of F⊕(direct sum of all slot symbol spaces), with coordinate zero the secret. Its orthogonal code C^perp uses the same grouped coordinates and the same slot widths. For any subset A of logical slots, take V_A to be the vectors supported in the share coordinates of A, with zero secret coordinate. Write e_0 for the secret basis vector.

An observation on A determines the primal secret exactly when e_0 is in C^perp+V_A. This is the linear-functional criterion for the secret to factor through the projection of C on the observed coordinates. Otherwise the conditional secret map of the fiber is surjective (a nonzero scalar linear map), so the observed view is perfectly private for uniformly chosen codewords conditioned on their secret. Applying the criterion to C^perp shows
```
A reconstructs in C^perp
 iff e_0 lies in C+V_A
 iff some c in C has c_0=1 and all nonsecret support in A
 iff the complement of A does not reconstruct in C.
```
Consequently, privacy and authorized recovery are interchanged under complements. Encoding the dual conditioned on its first coordinate is always possible here: the full set of shares in the primal can recover, which forbids e_0 being a nonzero primal-only secret vector. Hence the dual secret coordinate has nonzero projection. This is standard [linear access-structure duality](https://www.degruyterbrill.com/de/document/doi/10.1515/jmc-2019-0045/html), with the grouped-coordinate version spelled out.

The complement of a whole-domain-plus-site exposure is exactly the survivor set of the corresponding outage. Conversely, the complement of a prescribed survivor set is an exposure of those unavailable domains and physical sites. Thus transpose the profile families: original (d_j,f_j) become exposure profiles of a temporary primal code, original (t_i,c_i) become its outage profiles. The pairwise physical coverage tests are unchanged. Apply the direct construction to that primal code, giving widths whose sum is Σ_j binom(m−t_min−1,d_j), and take its orthogonal code. The resulting code realizes the original requirements and preserves those widths. Linear algebra constructs its generator matrix, samples uniformly at a given secret, and decodes erasures by finding the secret linear map, all polynomial in explicit matrix dimensions.

For arbitrary malformed replies, replacing f_j by e_j+2b_j yields information-theoretic unique recovery by the earlier mixed-fault theorem. The direct version retains its scalar polynomial-time decoders. That speed need not transfer to the dual, since an erasure-solving matrix alone provides no polynomial-time worst-case error-location guarantee. No active confidentiality, malicious-dealer soundness, or use of a particular real service is claimed.

## Check of the four-domain example

All three-domain physical unions meet at least 102 sites. The four pairs of profile types need respective coverage: one exposed/all up, triple≥102; one exposed/one down, pair≥72; two exposed/all up, pair≥67; two exposed/one down, singleton roster≥37. The 151-slot layout meets all four. The bound on the dual family is binom(2,0)+binom(2,1)=3. In matched ML-KEM-768 and one 16-byte tag sizing, this remains 181,200 raw bytes before headers and signatures, not a measured implementation cost.

An exact GF(5) differential check generated 1,722 linear subspaces with both secret maps surjective and compared all 211,712 subset/complement recoverability pairs. Written proof, not Lean verified or independently reviewed. No claim of novelty for linear code duality itself.
