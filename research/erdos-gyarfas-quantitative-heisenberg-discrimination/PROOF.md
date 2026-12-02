# Deterministic single-quotient compression for class-two cover tests

Take a finite list of nonidentity words in the free class-two nilpotent group of rank \(d\). Let \(k_1\) have nonzero abelianization and \(k_2\) be purely central. Choose an odd prime \(p\) such that, in the relevant nonzero abelian or central coordinates, the word does not become zero coefficientwise modulo \(p\), and
\[
k_1+(p+1)k_2 < p^2.
\]
There is a homomorphism to the three-coordinate finite Heisenberg group over \(\mathbb F_p\) that detects every word on the list. It can be constructed deterministically with a number of finite-field operations polynomial in the list length and \(d\). For a sufficient explicit bound, take a prime larger than both the maximum absolute coefficient and \(2k_2+\sqrt{2k_1}+1\); by Bertrand's postulate the prime can be chosen within a factor of two of the least integral sufficient bound. The group has only \(p^3\) elements regardless of \(d\).

Qualitative simultaneous discrimination in torsion-free nilpotent groups is classical; see [Ordering the space of finitely generated groups, §4.1](https://aif.centre-mersenne.org/item/10.5802/aif.2984.pdf). The point here is the explicit mixed finite-field count and its deterministic implementation for bounded walk tests, not a priority claim.

## Mixed first moment

Give generator \(i\) the Heisenberg coordinates \((a_i,b_i,0)\), where the two vectors \(a,b\) are initially independent uniform vectors over \(\mathbb F_p\). A word with nonzero exponent vector \(x\) is guaranteed detected unless both \(x\cdot a\) and \(x\cdot b\) vanish, an event of probability \(p^{-2}\). This is a sufficient detection test; the central coordinate could detect additional words.

For a purely central word, write its ordered commutator exponents as a skew matrix \(C\), with the sign convention for which its central image is \(a^\top C b\). This matrix is nonzero, and at least one \(2\times2\) principal minor is nonzero, so its rank \(\rho\) is at least two. Conditional on \(a\), the linear form in \(b\) is identically zero with probability \(p^{-\rho}\) over \(a\); otherwise its zero probability over \(b\) is \(1/p\). The total failure probability is \(p^{-1}+(1-p^{-1})p^{-\rho}\le p^{-1}+p^{-2}\). Thus the expected total failure count is less than one.

## Deterministic selection without a loop over the prime field

Choose coordinates of \(a\) one at a time, keeping \(b\) uniform. For either word type, the only term depending on the current coordinate is a nonnegative multiple of the conditional probability that a prescribed linear form or linear map in \(a\) vanishes. Modulo the span of the images of the still-unassigned basis coordinates, the equation after assigning the next coordinate \(t\) has the form \(u+t v=0\). If \(v=0\), its contribution is constant. Otherwise at most one value of \(t\) passes, and its probability on the unassigned suffix is exactly \(p^{-r}\), with \(r\) the suffix-map rank. So the conditional expectation is a constant plus a dictionary of at most one weighted spike per word. Compute ranks and representatives by finite-field elimination, and pick the value with minimum spike weight. If there is an unlisted value, choose the least such value by scanning the sorted spike keys; otherwise a minimum among the keys suffices. Thus the search for each coordinate touches at most a linear number of field values in the number of tests. Exact rational weights have a common power-of-\(p\) denominator with polynomial bit length.

After fixing \(a\), no central word can have zero linear form in \(b\), since this would give conditional expected failure at least one. The remaining test for each central word and each noncentral word whose first coordinate vanishes is a nonzero linear form in \(b\). There are fewer than \(p\) such forms, again because their expected failure count is below one. Assign \(b\) in order; each form forbids just one value when assigning its last nonzero coordinate. This finishes the deterministic construction.

## Bounded cycle tests

In the canonical class-two cover of a finite connected base, normalize the tree gains and use the free generators on chords. To preserve closure and simplicity of some bounded list of base walks, include every nonidentity chord word needed for their total closure or intervening same-base position collision tests. Identities are always preserved by the homomorphism, and the listed nonidentities are preserved by discrimination. If full three-coordinate deck generation is desired and \(d\ge2\), include one basic commutator as a mandatory nonidentity; its two images have independent abelian projections and generate the whole Heisenberg group. This is a general bound for the canonical cover, not a bound for simultaneously embedding arbitrary class-two quotient laws. The [literal prism construction](../erdos-gyarfas-three-coordinate-prism-covers/PROOF.md) uses a tailored search to get a much smaller explicit prime in its special case.

Run node discriminate.js for independent literal multiplication and probability controls. The theorem is not a Lean formalization, a general power-of-two cycle theorem, or a claim that this is the smallest possible quotient.
