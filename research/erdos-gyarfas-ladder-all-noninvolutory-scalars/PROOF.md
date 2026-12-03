# All non-involutory scalar images in regular metabelian four-square ladder covers

**Theorem.** Suppose a finite regular cover of the four-square ladder has metabelian deck group, and some odd-characteristic simple constituent of its derived group has a scalar image of order greater than two. Then the cover contains a simple cycle of power-of-two length. This is a proof for these regular covers, not the full Erdős–Gyárfás conjecture or yet all metabelian ladder covers.

Normalize the upper rail and rungs. The four remaining gains generate the affine marker. Any gain with nontrivial angle has a noncommuting partner, because its centralizer is abelian and the whole marker is nonabelian. The two retained chords reduce to one of the three symmetric local cores T(1,3,3), B(1;4,4), or B(2;4,4). Center the chosen rotation, scale the partner's translation to one, and write their angular gains as ρ^u and ρ^t, where ρ is primitive of the order m of the joint angular group, u divides m, and gcd(m,u,t)=1.

The [large single-angle theorem](../erdos-gyarfas-ladder-large-scalar-no-faithfulness/PROOF.md) handles an individual angle of order at least 16. The new atlas handles all pairs where both individual angle orders are at most 15 but their joint order is at least 16. The latter joint order belongs to the 47 values lcm(a,b)≥16 with 2≤a,b≤15, so m≤210. There are exactly 788 profiles (m,u,t) for each core. The new proof does not require the joint group to be the full scalar image.

## Exact local replay for the 2,364 profiles

Each chart is the cyclically reduced commutator of two walks whose signed raw count is zero in each of the two chords. The returns commute in the actual metabelian deck group and hence give actual closure. The verifier checks dyadic length and computes every same-base, same-angle prefix difference as a polynomial in ρ. It reduces the polynomial modulo the m-th cyclotomic polynomial and takes the exact resultant. The residue characteristic is odd and does not divide m. Every collision prime must therefore divide the least common multiple of the resultants of collision polynomials after removing primes dividing 2m. If several charts are provided, a prime at which all fail must divide the gcd of their least common multiples. The verifier factors only this common gcd. For each prime left, factoring the modular gcds with the cyclotomic polynomial checks that there is no root shared by all charts' lists of possible collisions. This certifies every prime and every primitive root, without restricting the field degree or assuming faithfulness.

## Global scalar-image argument

If any chord had angle of order at least 16, choosing that chord and a noncommuter would already give a cycle by the large single-angle theorem. Likewise, the new atlas excludes any noncommuting pair with joint angle order at least 16 when the chord orders are smaller. The [small local atlas](../erdos-gyarfas-ladder-small-cyclic-scalar-atlas/PROOF.md) and the [orders-three-and-four replay](../erdos-gyarfas-ladder-cyclic-scalar-through-fifteen/PROOF.md) now leave only the following possible joint orders for an unresolved noncommuting pair containing a gain of angle order at least three:

| Residue characteristic | Locally exceptional joint orders |
|---|---|
| 3 or 5 | 4 |
| 7 | 3, 6 |
| 13 | 3, 4 |
| all others | none |

These lists are conservative: some roots at the displayed characteristics already have local witnesses. For each chord of order at least three, apply the noncommuting-partner argument separately. Its angle order divides one of the remaining joint orders. Chords of order one or two cannot enlarge the full scalar image beyond the least common multiple of two and the exceptional joint orders. Thus a hypothetical exception with a non-involutory scalar image would have full scalar image of order dividing 4, 6, or 12. But the linked full-graph theorem handles **every** full scalar image order from 3 through 15, including fields where some local charts remain exceptional. This contradiction establishes the theorem.

Run `python verify.py` with SymPy. No end-to-end Lean claim is made.
