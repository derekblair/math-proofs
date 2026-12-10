# Exact outage frontier when recovery uses site identities

**Setting.** Four domains occupy exactly 130 physical sites. Each domain has at most 63 slots, one slot per site it occupies. Arbitrary colocation is allowed, including three or four domains at a site. A total of M slots counts domain positions, not distinct geographic sites or field shares. Learn an entire domain's slots and every slot at any additional 63 physical sites; the secret must remain perfectly hidden. Lose an entire domain's slots and every slot at any additional f sites; the secret must be recoverable. A domain event does not automatically grant or remove other domains' credentials at the same site, though the protocol can deliberately use correlated share values.

**Theorem.** The least M over all schemes, with no linearity, cardinality-based access, or pair-only placement restriction, equals 130 for f=0, 131 for f=1, and **127+3f for 2≤f≤41**. For f≥42 no scheme is possible. At f=8 the optimum is **151 slots**. At the 41-fault ceiling it is 250 slots. The previous ceiling of 20 assumed that recovery considered only counts, not which positions survived.

The attaining construction below uses three field elements in each slot but one outer site capsule per slot in a matching serialization. This is a secret-sharing theorem with a model-dependent framing calculation, not an encryption or implementation security claim.

## Physical pair coverage: an exact feasibility test

For domains i,j let P_ij be the number of unique physical sites that contain either of their slots. The necessary and sufficient conditions on a fixed topology are:
```
P_ij ≥ 64+f    for each of the six pairs i,j.
```

**Necessity, allowing any sharing scheme.** Fix a pair i,j. Remove one other domain and call the last one g. Place up to f physical losses in the pair's union. If P_ij≤63+f, at most 63 sites are needed to cover the remaining pair slots. An allowed adversary can acquire these sites and the entire domain g. It then holds a superset of the information from which the secret must be recovered, contradicting perfect privacy for a nonconstant secret. This argument uses the actual physical identities, not a reconstruction of equal counts.

**Sufficiency with three evaluations per slot.** Work over a sufficiently large field of characteristic two. Choose four uniform independent vertex masks U_0 through U_3 and define six pads
```
p_ij = S + U_i + U_j.
```
For every pair, use an independent Shamir polynomial of threshold 64 with constant term p_ij. Give each distinct site in the pair union one distinct nonzero evaluation position. If both domains occur at the same site, give the same pair-labelled evaluation to both domain slots. Each slot carries its three incident pair evaluations and no other ones. Labels, interpolation points, and the topology are public. Random nonconstant coefficients are independent across all pairs and of the masks.

With one domain lost, each pair of the other three still has an evaluation from every remaining site of its union. At most f of those positions have disappeared, so it recovers its pad. The three vertex masks cancel in the sum of the triangle's pads, leaving S. For privacy with entire domain g exposed, grant the adversary even the full polynomials on the three pair edges incident to g. The three pads on that star have a uniform joint distribution independent of S, because the other three masks are independently uniform conditional on U_g. Edges not incident to g reveal at most 63 distinct positions each, only through the exposed sites; duplication at a common site does not add an evaluation. The random Shamir coefficients make those partial transcripts jointly independent of the hidden pads, even conditional on the star pads and polynomials. This proves perfect privacy. Access to the g slot at a shared site may reveal a copy of an incident pair's value, and this is already covered by granting the entire star.

## Slot lower bound even for triple and quadruple colocations

A site with s domains belongs to exactly 6−binom(4−s,2) pair unions: 3 for s=1, 5 for s=2, and 6 for s=3,4. In each case this is at most 2s+1. Thus the sum of all six P_ij is at most 2M+130. The feasibility test gives M≥127+3f. Also M≥130 and M≤252, making f≥42 impossible. At f=1 the formula gives M≥130, but at M=130 all sites would be singletons. Then the four roster sizes would need every pair sum at least 65. Opposite pairs sum to 130, forcing every pair to equal 65, impossible over integers. Hence M≥131 in that case.

## Explicit attaining placements

For f=0 use four disjoint rosters (33,33,32,32); for f=1 use (33,33,33,32) and a single overlap between two 33-slot domains. For 2≤f≤41 set M=127+3f and take the four roster sizes n_i differing by at most one and summing to M. Make pair overlaps on disjoint physical sites with counts
```
c_ij = n_i+n_j−64−f.
```
These are nonnegative: check f=2,3 directly, and for f≥4 the least pair sum is at least 2 floor(M/4) ≥ (M−3)/2 ≥ 64+f. Each roster uses 65−n_i singleton sites, because the incident overlaps sum to 2n_i+M−3(64+f)=2n_i−65. The roster cap holds up to f=41, all singletons are nonnegative, and total overlaps are 3f−3, leaving precisely 130 physical sites. For every pair P_ij=64+f. Thus even with arbitrary colocation allowed, an optimal design never needs a triple site if slot count is the objective. The arithmetic is separately checked for all 42 attaining rows.

## Cost and scope

For f=8, the placement has (38,38,38,37) slots with pair overlap counts (4,4,3,4,3,3), ordered 01,02,03,12,13,23. Pack three 32-byte field symbols under the same 16-byte tag with one 1088-byte ML-KEM-768 ciphertext per slot (no metadata, signatures, or other protocol framing counted). This is 151×1200=181,200 raw slot bytes, versus 163×1136=185,168 for the previous 32-byte existential single-evaluation layout, or 185,331 for the explicit 33-byte construction. The comparison matches **one-domain-plus-eight** recovery and the privacy budget, not the stronger previous twelve-site guarantee with all domains available. At f=41 the placement uses (63,63,62,62) and overlaps (21,20,20,20,20,19).

This lower bound concerns logical slots only; it does not make three evaluations per slot or the byte totals optimal. It assumes one domain's exposure/removal affects its own slots, and up to 63 additional entire sites can be exposed. No extension to live endpoints, malicious receiver/sender behavior, a computational hybrid loss for this topology, practical throughput, independent review, or Lean verification is claimed.
