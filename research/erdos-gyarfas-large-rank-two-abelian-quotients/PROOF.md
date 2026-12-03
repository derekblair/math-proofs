# Regular covers with a large rank-two abelian quotient and nilpotent kernel

**Theorem.** Let a finite group G have a normal nilpotent subgroup N such that G/N is abelian and has a quotient C_m², where m is a prime power. Then:

* If m≥12, every finite regular G-cover of K4 contains a simple power-of-two cycle.
* If m≥11, every finite regular G-cover of the four-cell ladder P5×K2 contains a simple power-of-two cycle.

There is no order, nilpotency, or prime restriction on the full group G. In particular this covers arbitrary finite metabelian deck groups with the stated quotient of their abelianization, without restrictions on the action or on splitting. It is independent of the special cyclic action results. The theorem applies to a larger base when its connected restricted component has a deck meeting the hypothesis.

## Integral charts survive and kill the whole abelian quotient

Normalize the tree in the base and take two chord voltages whose projections generate C_m². Such a pair exists among the normalized gains: their images mod p span a two-dimensional space (p is the prime dividing m), and any independent pair lifts to an invertible two-by-two matrix over Z/m. The pair lies in exactly one of the literal rank-two templates of the earlier theorems: T(1,2,2) for K4, and T(1,3,3), B(1;4,4) or B(2;4,4) for the ladder.

Use the corresponding **integral** template chart. For the tetrahedron use the scale-32 chart in the [all-nilpotent tetrahedron packet](../erdos-gyarfas-k4-all-finite-nilpotent/PROOF.md); the largest nonzero gcd of equal-site phase coordinate differences is 11. For the ladder use the scale-16, scale-32 and scale-16 charts, respectively, of the [prime-eleven packet](../erdos-gyarfas-prime-eleven-nilpotent-ladder-covers/PROOF.md). On these three charts the maximum gcds are 8, 10 and 8; these follow from the full integer coordinate lists of the existing charts (run the small wrapper below to check them). Thus no phase collisions occur mod m. The resulting marker chart is a uniform dyadic subdivision of the original small base.

Project the chart paths to the rank-two template and substitute them for source edges. The return gains of the substituted walks form a subgroup H of the actual two-generator subgroup. Crucially, the chart closed over **Z²**, not just modulo m. Thus every closed substituted source walk has zero integer exponent sum in each of the two chord labels, and its gain vanishes in **the entire abelian quotient G/N**, not merely in the selected quotient C_m². Hence H≤N and H is nilpotent. The cover of the source with the induced H-voltage labels embeds, after subdivision, in the original cover: marker phases separate distinct source phases, and reverse transport from any common interior phase separates different lifts of its starting endpoint. Apply the already proved finite nilpotent regular theorem on the small source and lift its cycle. The dyadic subdivision scale preserves the cycle-length property.

For K4 there is a useful extra case: if G/N itself is elementary abelian of characteristic 7 or 11 and rank at least two, the two chosen chord projections span C_p² inside G/N. The explicit finite charts at 7 or 11 in the tetrahedron packet give H≤N immediately, since any closed marker walk has zero image in the entire span of the selected pair. This extra argument does not require those finite charts to lift integrally, but does require G/N itself to be elementary abelian. For the ladder an analogous special case follows at p=7 if an independent pair is chosen at distance three (the two-edge barbell chart already has no collision modulo 7).

Run node verify-max.js to recheck the three ladder charts and the precise magnitude, not just prime support, of their excluded coordinate differences. This result is about finite regular covers; arbitrary decks or nonregular covers are not asserted. It is not end-to-end formalized in Lean.

## A hereditary metabelian kernel and derived-length-three examples

In both conclusions the hypothesis that N is nilpotent can be replaced by: N has odd abelian derived subgroup and its conjugation image there is cyclic of order dividing three. The same applies to the extra elementary-quotient cases above. The reason is that any subgroup H of N again satisfies that condition: H' is contained in N', and the action of H on H' factors through the cyclic image of N on N'. Thus, after the very same marker step leaves H inside N, one uses the [nonsplit K4 theorem](../erdos-gyarfas-k4-nonsplit-order-three-action/PROOF.md) or the [nonsplit ladder theorem](../erdos-gyarfas-ladder-all-nonsplit-cyclic-three/PROOF.md) instead of the nilpotent result. The larger deck need not be metabelian.

For a concrete derived-length-three example take N=F25 ⋊ C3 with the multiplier a primitive cube root, and the involution sends (v,j) to (v⁵,−j). Then N ⋊ C16² using that involution lies in the theorem for both bases. Its derived contains the whole F25 (from internal N commutators) and all of C3 (since inversion acts by a nontrivial difference on C3); thus the derived equals the nonabelian N, and the group has derived length three.
