# Two-symbol dual code preserves both privacy policies and both Byzantine radii

The previous [dual construction](DUAL-SCALAR-BYZANTINE-DECODER.md) used three field symbols per slot for mixed-fault budgets 8 with one whole domain down and 38 with no whole domain down. Here a different, degree-layered code preserves those budgets **and both disclosure policies** with two symbols per slot, explicit deterministic site points, and a polynomial-time scalar decoder.

At 130 sites and the same optimal 151 logical slots:
- Perfect privacy for either one fully exposed domain plus 63 sites or two fully exposed domains plus 28 sites.
- Correct up to 4 arbitrary bad sites with one domain down or 19 with all domains up, or mixed erasures/errors with e+2b≤8 or 38 respectively.
- Two 32-byte field symbols per slot instead of three. Same illustrative ML-KEM-768 capsule and 16-byte tag framing gives 176,368 raw bytes, 4,832 fewer than the three-symbol design and 19,328 fewer than the earlier six-symbol 151-slot raw sizing. This is a size estimate, not an encryption implementation or active confidentiality claim.

## The temporary primal code

Work over a field big enough for 130 different nonzero site points x and four distinct nonzero domain tags a_i. Denote by h=39 and l=9 the two degree dimensions. Take one polynomial P of degree <h and two low polynomials A,B of degree <l. The temporary primal's secret coordinate is P(0). Its two coordinates in a slot of domain i at x are
```
u_(i,x) = A(x) − a_i P(x)
v_(i,x) = B(x) − a_i² P(x).
```
All coefficients are free parameters of a linear code. The actual sharing algebra is its orthogonal code with the same secret and share coordinate positions, not this temporary primal.

The useful local identity is
```
v_(i,x) − a_i u_(i,x) = B(x) − a_i A(x),
```
which has degree <l even though each transmitted value contains higher-degree P. The temporary primal can recover after a domain/site erasure pattern whenever two conditions hold:
1. At least h distinct sites meet the surviving domains, and some one surviving domain has at least l observed positions.
2. Excluding that domain, at least l distinct sites still meet the other surviving domains.

Interpolate B−a_i A from the selected domain. At a site of any other remaining domain j subtract its own low observable from the known polynomial; divide by the nonzero tag difference to evaluate A. The l distinct site evaluations determine A and then B. Now any surviving slot determines P(x), since the tag is nonzero; recover P from h distinct sites. The argument makes no generic-position assumption beyond distinct labels. In general a sufficient test for any chosen expected survivor set T and c site losses is that its physical union is at least c+max(h, |T|(l−1)+1), and each |T|−1 subunion is at least c+l.

For the 151-slot geometry, every triple hits ≥102 sites and each pair hits 72. With one domain missing and 63 physical losses, there are at least 39 distinct sites, some one of three rosters has at least 13 observed slots, and the other two together hit at least 9. With two domains missing and 28 physical losses, the pair hits at least 44, and each individual surviving roster has at least 37−28=9 observed slots. Thus the temporary primal can decode on complements of **both** required actual exposure profiles. By [linear access duality](DUAL-PRIVACY-OUTAGE-PROFILES.md#linear-duality-gives-the-transposed-code), the actual orthogonal code is perfectly private for those exposures. It can be sampled uniformly conditioned on any actual S because full recovery of the temporary primal ensures its dual secret coordinate is surjective.

## Recover actual S with either mixed-fault mode

Write actual dual coordinates at each slot as p_(i,x),q_(i,x), and view the observable vector as
```
z_(i,x)= (−a_i p_(i,x)−a_i² q_(i,x), p_(i,x), q_(i,x)).
```
Orthogonality against every coefficient of A and B of degree indices 0,…,8 gives zero power sums in the last two coordinates. Orthogonality against every coefficient of P of indices 0,…,38 gives zero first-coordinate sums with S added at degree zero. Equivalently, for 0≤k≤8 the vector equation is
```
Σ_(i,x) x^k z_(i,x) + [k=0] S(1,0,0) = 0,
```
and its first coordinate continues to hold through k=38.

With no whole domain absent, take first-coordinate aggregates across slots at a site. This is the scalar generalized Reed–Solomon parity matrix of the [dual parity projection](DUAL-SCALAR-BYZANTINE-DECODER.md) with 39 parity rows and the secret coordinate at zero. Add one erasure for that secret coordinate to get exactly e+2b≤38.

With whole domain g absent, dot the nine vector parity rows with (1,a_g,a_g²). The contribution of its slots is identically zero at every site; no estimation is required even when its slots are colocated. The secret coefficient stays one. Aggregate the remaining slots by physical identity and decode the scalar generalized Reed–Solomon parity matrix with nine rows. Again the secret coordinate is a known erasure, yielding e+2b≤8. At any corrupted site all its forged data affect a single scalar row of the received word. Neither mode adds per-slot consistency bytes or uses exponential search.

The four-domain layout remains optimal in **logical slot count** by the arbitrary-scheme coverage bound. Nothing proves two symbols per slot are optimal. Likewise two exposed whole domains plus 29 sites is still impossible at 151 slots with the same one-down recovery budget, regardless of share width. General lower bounds and implementation security remain separate.

## Checks and limitations

An exact GF(257) replay on the 130-site topology tested 260 temporary-primal erasure patterns split between the two disclosure complements, with literal low-polynomial reconstruction followed by high polynomial interpolation. The scalar error correction is the previously checked generalized Reed–Solomon code, now reached by the new overlapping degree constraints. The proofs are written, not Lean-verified or independently reviewed. The result applies to honest-dealer field shares, declared fault budgets and labelled positions. It does not claim a new KEM, safety in a live system, protection from a compromised decoder, or computational chosen-ciphertext confidentiality.
