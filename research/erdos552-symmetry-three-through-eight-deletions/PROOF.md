# Exact symmetry counts for three through eight deletions in the Kantor hosts

Take the generic even-order Kantor hosts from the [one- and two-deletion theorem](../erdos552-asymmetric-extremizers/PROOF.md). Write Q for the plane order. Their full polarity graph has automorphism group the additive group of F_Q, acting by vertical translations. For sufficiently large Q in this sequence, [fixed-order extremality](../erdos552-fixed-order-polarity-stability/PROOF.md), the [equality classification through eight deletions](../erdos552-exact-through-eight-deletions/PROOF.md), and [unique completion](../erdos552-unique-polarity-completion/COMPLETION.md) identify the extremizers arising from each such host with the marked deletion sets below, modulo that translation action. In particular their automorphism groups are the stabilizers of the deletion sets; different selected hosts do not give duplicate graph types. This counts the extremizers from the selected hosts, not from all projective planes.

## Deleting the nucleus and k absolute points

Put k=r−1, with 3≤r≤8. The nucleus is fixed by every translation. Of the Q+1 absolute points there are Q affine points, forming a regular orbit, and one fixed point at infinity. For a translation subgroup of order d the number of invariant k-sets of absolutes is
`B_d = binom(Q/d,k/d) + binom(Q/d,(k−1)/d)`,
where a noninteger lower argument contributes zero. The two terms record the absence or presence of the infinite absolute point. A stabilizer acts freely on the selected affine points. Their number is between one and seven, so the possible stabilizer orders are 1, 2, or 4.

There are Q−1 order-two translation subgroups and (Q−1)(Q−2)/6 order-four subgroups. As no larger order is possible, exactly `E₄ = (Q−1)(Q−2)B₄/6` marked sets have stabilizer order four. Summing the fixed counts for every order-two subgroup counts each order-four stabilizer three times, so exactly `E₂ = (Q−1)B₂ − 3E₄` marked sets have stabilizer order two. Orbit–stabilizer gives the exact counts

| Automorphism group | Number of graph types per host |
|---|---:|
| trivial | (B₁−E₂−E₄)/Q |
| C₂ | 2E₂/Q |
| C₂ × C₂ | 4E₄/Q |

These are the only types at r=3,4,5,6. At r=7,8 add the following disjoint terms.

## Deleting a triangle

At r=7 or 8 the other pattern deletes the nucleus, a triangle, the three distinct absolute neighbors of its vertices, and one further absolute point if r=8. The triangle determines the first three absolutes, and its vertices are exactly the three deleted nonabsolute points other than the nucleus. Therefore the stabilizer is that of the triangle, further intersected with the stabilizer of the extra absolute when it is present.

Each nonabsolute point other than the nucleus lies in Q/2 triangles, by pairing the nonfixed neighbors on its polar line. The Q²−1 such vertices therefore give Q(Q²−1)/6 triangles. In the coordinates of the Kantor construction, the only infinite points in triangles are the nonabsolute, nonnucleus points m∞ with m≠0. A triangle incident with m∞ contains two affine points with first coordinate m and second coordinates differing by m². Indeed the line through the pair of graph neighbors is determined by the graph law with self-product m⋆m=m². For each m there are Q/2 such unordered pairs, and the stabilizer of each triangle consists of translations by 0 and m². There are no triangles with two infinite vertices. An all-affine triangle has trivial stabilizer, since the nontrivial translations are free involutions on the affine points and cannot preserve an odd-sized affine set. Thus at r=7 the extra counts are (Q−1)(Q−2)/6 asymmetric types and Q−1 types with automorphism group C₂.

For r=8 the extra absolute has Q−2 legitimate choices for each affine triangle representative; the triangle stabilizer is trivial. For a one-infinite-point triangle the three prescribed absolutes are the infinite absolute and two affine ones interchanged by the stabilizing involution. The Q−2 remaining absolute choices are all affine, so they form (Q−2)/2 free orbits under that involution. This yields (Q−1)(Q−2)(Q+1)/6 additional types, all asymmetric.

Run `node verify.js` to reproduce the finite controls. This enumerates the absolute-set orbits at Q=8,16 and checks the triangle orbit counts in the classical Q=8,16 models and the binary Kantor Q=64 model. The finite controls do not assert the general completion threshold at these small values. No Lean verification is claimed.
