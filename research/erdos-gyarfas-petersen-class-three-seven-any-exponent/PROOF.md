# Arbitrary exponent in the seven-primary class-three case

**Theorem.** Every finite connected Petersen cover with nilpotent monodromy of class at most three has a simple power-of-two cycle if a Sylow subgroup at any odd prime p ≥ 7 is nonabelian. There is no exponent bound on any Sylow and no regularity assumption.

For a nonabelian Sylow at p ≥ 11 use the [large-prime theorem](../erdos-gyarfas-petersen-class-three-large-marker/PROOF.md). At seven choose a short theta specifically in the seven-primary group, with two noncommuting gains, and a faithful local orbit on which their commutator moves a sheet. The [class-two arbitrary-exponent theorem](../erdos-gyarfas-petersen-class-three-seven-class-two-any-exponent/PROOF.md) handles a class-two local action. We prove the remaining class-three case. All new witnesses have trivial integral Magnus return through degree three, so the other local Sylows close without assumptions on their order or exponent.

## Local normalizations over the 7-local integers

Let P be the selected faithful transitive two-generator class-three 7-group and H a point stabilizer. In the Lazard Lie ring write X,Y for the generator logarithms, C=[X,Y], D=[C,X], E=[C,Y]. We use the same letter H for its stabilizer subring. It meets the center trivially. Choose a nonzero linear functional F on the third lower central factor modulo seven, with values A and B on D and E. The Frattini direction of H is zero or a line L. The [earlier unrestricted-exponent directional packet](../erdos-gyarfas-petersen-class-three-five-seven-characters/PROOF.md) already handles all but three pairs (L,F): horizontal with F=(0,1), vertical with F=(1,0), and anti-diagonal with F=(1,1).

For the remaining pairs choose the exact integral vector U given by X, Y, or X−Y, respectively. We distinguish whether H contains a unit lift of C: an element C+rD+sE in exact 7-local Lie coordinates. If a degree-two expression with coefficient prime to seven lies in H, multiplication by that coefficient's inverse gives such a lift. In the unit-lift case choose one and call its cubic-coordinate value R=F(rD+sE) mod seven.

Likewise ask whether H contains a lift U+c₀C+d₀D+e₀E of the exact U. If it does and a unit C-lift exists, subtract c₀ times that lift to normalize the chosen U-lift to U plus a cubic term of value z₀. If no U-lift exists, no unit-normalized degree-one expression with exact integral direction U can belong to H, even after conjugation. Conjugating preserves the existence of both types of lift, since it changes a U-lift only in higher grades and a C-lift only in degree three.

For every same-site phase difference the checker requires one of:
- Its literal integral horizontal vector is nonzero modulo seven. If eligible modulo L, it is on the *exact* line of U, so it can be normalized by a 7-local unit to U+cC+dD+eE.
- The horizontal vector is zero and the literal degree-two coefficient is nonzero and a unit modulo seven. Normalize this to C+rD+sE when testing membership.
- It is genuinely of degree three and has nonzero F-value, so is central nonidentity and cannot fix a sheet.

The clean exact-line and unit requirements are the bridge to higher exponents. Simply finding a simple cycle in the exponent-seven group would not be sufficient.

## Finite necessary conditions, not an exponent-seven quotient

If there is no unit C-lift, a degree-two unit difference cannot belong to H. An eligible degree-one difference, after normalization, can belong to H only if c=c₀ mod seven: otherwise subtract the chosen U-lift and divide by the unit difference of their C-coefficients, obtaining a prohibited unit C-lift. No condition on its cubic coefficient is needed in this branch. When the U-lift is absent we may assign c₀ arbitrarily, since there is no candidate membership.

If the unit C-lift exists, subtracting a multiple of it and the normalized U-lift leaves an exact element of the third lower central subgroup. This central difference must be zero if the original discrepancy fixed the sheet. Thus membership for each eligible degree-one difference of normalized cubic value f requires f=z₀+cR mod seven, and for each normalized degree-two difference requires f=R mod seven. If the U-lift is absent, z₀ may be chosen arbitrarily because the degree-one condition is not needed.

These tests transform by the exact class-three conjugation formula under any conjugator. Reducing the coefficients and applying F to cubic terms gives the finite BCH model in the verifier; this calculation imposes no exponent restriction on P. More explicitly, to test a conjugate stabilizer we conjugate the phase difference by the inverse conjugator before applying the displayed conditions. BCH reduction commutes with this operation in the formal five-coordinate ring after reducing modulo seven and projecting the cubic coefficients by F. Any conjugating vector in the finite model lifts to a 7-local combination of X,Y,C,D,E. The modeled four-coordinate subspace in the unit-lift case is spanned by (U,0,z₀) and (0,1,R), in horizontal/degree-two/cubic coordinates. In the other case the checker uses only the first three coordinates of the modeled line for degree-one discrepancies, not equality of the cubic coordinate. Thus a real collision would force one of the verified finite membership tests to succeed. The verification excludes all of them.

## Exact certificates

Run python verify.py. It checks all 294 rows (both types, all residues, all three directional pairs), along with every same-site difference and full integral degree-three Magnus return. It uses a concrete conjugator when needed. Distinctness in the chosen seven-primary factor and universal closure give a simple dyadic cycle in the full action. The same argument works for regular covers. The group-theoretic reduction and this new atlas are not yet an end-to-end Lean proof. The remaining unrestricted class-three cases can only have nonabelian odd Sylows at three or five.
