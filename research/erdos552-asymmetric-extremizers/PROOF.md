# Asymmetric exact C4-free extremizers at both punctured orders

Let Q = 4^(5·3^(L−1)) for sufficiently large L, m = log₂ Q, and N = Q²+Q+1. There are superpolynomially many pairwise nonisomorphic asymmetric C4-free extremal graphs on both N−1 and N−2 vertices. The construction preserves the leading lower bound exp((1/(2 ln 3)+o(1)) ln n ln ln n) among graphs with trivial automorphism group. Each selected full polarity host produces exactly two one-deletion extremizers up to isomorphism (one asymmetric), and exactly 3Q two-deletion extremizers: Q+1 with trivial automorphism group, Q−1 with group C₂, and Q with group (F_Q,+). These are counts per selected host, not a classification of every extremizer or every host at those orders.

## Select the hosts and centralize the polarity

Use the [previous multiplicity construction](../erdos552-superpolynomial-extremizer-multiplicity/PROOF.md) with a top degree-five field step, followed by L−1 degree-three steps, and final subfield F₄. Set ζ₁=1, choose ζ₂ of full degree m over F₂, and allow every later coefficient to be any nonzero element of F_Q. The top degree exceeds three. [Kantor, Theorem 4.5](https://pages.uoregon.edu/kantor/PAPERS/commutativeREV.pdf#page=8), and the choice of ζ₂, give exactly Q³(4−1) affine collineations. No nonidentity Frobenius fixes the normalized tuple, and the common final field is F₄. The projective collineation group is the same by uniqueness of the translation line in the non-Desarguesian planes considered here.

The affine collineations are precisely the distinct maps g(x,y)=(kx+b, y+c⋆x+d), where k is nonzero in F₄, b,c,d are in F_Q, and ⋆ is the commutative presemifield product. Translations and shears preserve lines by additivity of ⋆, and the scaling uses (kx)⋆(k⁻¹u)=x⋆u, by the common final-subfield linearity of the trace expression. These maps reach the group order just computed. With this parameterization the direction m_∞ maps to ((m+c)/k)_∞, and the vertical line x=m maps to x=km+b.

Absolute loops of the full simple polarity graph are recovered from degrees. Consequently an automorphism is exactly a collineation centralizing the coordinate polarity: after restoring the loops the symmetric point-by-polar-line adjacency matrix is its incidence relation. If g centralizes the polarity, compare the two images of the vertical polar of m_∞. We obtain (m+c)/k=km+b for every m, so k²=1, and hence k=1 and c=b in characteristic two. The affine origin has polar y=0. The image of that line has intercept d+b⋆b, while the polar of g(0,0) has intercept d. As b⋆b=b², it follows that b=c=0. Conversely, each g(x,y)=(x,y+d) commutes with the polarity by direct substitution in the affine and infinite incidence rules. Thus the full graph automorphism group is precisely the vertical translation group; it fixes every point on the translation line and acts freely and transitively on each affine vertical line.

## Count the marked deletion orbits

Use the [one-point reconstruction](../erdos552-superpolynomial-extremizer-multiplicity/PROOF.md), the [two-point equality theorem](../erdos552-exact-two-point-deletion/PROOF.md), and [unique marked completion](../erdos552-unique-polarity-completion/COMPLETION.md). Isomorphisms between these restrictions extend uniquely to isomorphisms of the completed hosts carrying the deleted set to the deleted set. In particular, an automorphism of a restriction is the same as a setwise stabilizer of its marked deleted set in the full graph. Different selected hosts give disjoint families.

At one deletion an absolute point must be removed. The unique infinite absolute point ∞ is fixed, and the affine absolutes (0,y) form a single free orbit, yielding one restriction with group (F_Q,+) and one asymmetric restriction.

At two deletions count the equality types in this same host.

- For two absolutes, {∞,(0,y)} gives one free orbit. Two affine absolutes are classified by their nonzero coordinate difference d, producing Q−1 orbits with stabilizer {0,d}, of order two.
- For the absolute point and the nucleus 0_∞, the affine absolute gives one free orbit and the absolute ∞ gives one orbit fixed by all translations.
- For an absolute point and another adjacent nonabsolute, the polar of (0,y) is the constant-height line at y, giving Q−1 free orbits represented by {(0,0),(x,0)} with x≠0. The polar of ∞ is the translation line, giving Q−1 fixed orbits represented by {∞,m_∞} with m≠0.

The three cases give the stated 3Q total. Their restrictions have the exact edge counts from the earlier extremal proofs.

## Size of the host family and verification

By Kantor's Theorem 4.4, the normalized tuples are equivalent exactly under simultaneous field automorphism. Every eligible tuple has orbit of size m since ζ₂ has full degree. If D_m is the number of elements of degree m in F_Q, the exact eligible host count on this chain is D_m·(Q−1)^(L−2)/m. The proper-subfield union bound gives D_m≥Q−m√Q. Combining L=log₃(log Q)+O(1) and n∼Q² yields the claimed leading exponent.

Run `node verify.js`. The order-64 binary-field control checks all 12,288 finite choices of scale and two shear/shift coordinates modulo vertical translations and enumerates the 192 marked two-deletion orbits with stabilizer counts 65, 63 and 64. This small replay checks the coordinate and orbit calculations; the exhaustion of the affine collineation group in the theorem is from Kantor's top-degree-five classification, not the small field example. No Lean verification or publication-priority claim is made.
