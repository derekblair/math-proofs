# Class-three Petersen covers with an exponent-prime Sylow and abelian companions

**Theorem.** Let a finite connected cover of the Petersen graph have nilpotent monodromy of class at most three. Suppose that, among the odd Sylow subgroups, at most one is nonabelian. If that subgroup has exponent dividing its prime, then the graph contains a simple power-of-two cycle. In particular an arbitrary abelian odd companion is allowed, with no exponent bound on it. More generally, the large-prime theorem already permits class-three odd Sylows at primes at least eleven with no exponent assumption in the setting stated there.

## Proof

Quotient the action by orbits of the normal Sylow 2-subgroup; a simple dyadic cycle in the quotient lifts to a simple dyadic cycle in the original cover, since its return permutation on the initial fiber is a 2-element. In a finite transitive nilpotent action the stabilizer splits as the direct product of its intersections with the Sylow subgroups: the Sylow coordinates of an element are suitable integer powers of that element. The quotient sheet set is therefore a product of the transitive odd Sylow sheet sets. An abelian transitive faithful factor is regular.

If the odd quotient has class at most two, apply the all-prime class-two theorem, which already allows arbitrary mixtures of Sylows. The local two-generator short-theta commutator argument and small-prime atlas reduce the other cases to the same exponent-prime models as in the [odd-primary proof](../erdos-gyarfas-petersen-class-three-small-exponent/PROOF.md). In more detail: choose the short theta with noncommuting gains in the nonabelian Sylow, and a faithful local orbit on which their commutator acts nontrivially. The resulting factor has class two or three. If the selected local factor has class two, then the entire odd local group has class at most two. It is nonabelian by construction, so apply the [local nonabelian theta theorem](../erdos-gyarfas-nonregular-petersen-class-two/PROOF.md) directly to the product action; no universal closure requirement is needed in this branch. At class three, the main atlas words close in the universal class-three group, so they also have zero winding. At p=3 the local two-generator exponent-three group has class at most two. At p=5 or 7 the remaining class-three models are precisely the 594 rows of the odd-primary proof.

For the residual models, replace the original witnesses with the supplied words. Each still gives a simple local cycle on a sheet of the selected p-factor, but now its abelianized voltage over the integers is exactly (0,0). This stronger condition is checked for each row, not just modulo p. Every closed walk on the theta is a word in its two gauged return gains. Its value in any abelian factor depends only on those two integer exponents, so the new words return to their starting sheets in all abelian companions simultaneously. Pairwise distinctness in the selected factor ensures pairwise distinctness in the product. The Sylow 2 lift finishes.

## Replay and scope

Run `python verify.py`: verify every subgroup model independently, including all same-site pairs and both signed winding coordinates. The atlas does not imply closure in arbitrary nonabelian companion factors. The proof from general graph covers to the finite atlases is not formalized in Lean.

## Stronger seven-primary theorem

If the only odd Sylow subgroup of class three has exponent dividing seven, the other odd Sylow subgroups may now have **arbitrary class at most two**. This assertion also covers the case where none has class three (by the previous theorem). As above, if the short theta has a class-two local group, apply the class-two theorem to that nonabelian local action directly. Otherwise the class-three selected factor is 7-primary, and its same finite atlas applies.

The extra witnesses in `class2-companion-models.json` have trivial return in the free class-two group on the two theta gains. To verify this, give that group integral normal coordinates with multiplication
`(x,y,z)*(u,v,w)=(x+u,y+v,z+w+x*v)`. This is the integral Heisenberg group, with free generators (1,0,0) and (0,1,0): every word has a unique collected normal form since the commutator is central and freely generates the integral center. The extra verifier checks all three return coordinates vanish exactly. Consequently the selected 7-primary cycle closes in arbitrary class-two companion factors; distinctness is witnessed in the chosen 7-primary component alone. Their lengths are powers of two, including 128 for six models.

Run `python verify_class2_companion.py` for all 294 rows. No analogous all-row claim at five is made for nonabelian companions.
