# Faithful Heisenberg-three monodromy on the remaining cubic bases

Every connected cover of a prism (with at least three columns), K4, K3,3, or the Petersen graph with faithful monodromy H_3 has a simple power-of-two cycle, regardless of whether the cover is regular. All other bases containing a four-cell ladder are also covered. The [previous H_3 ladder theorem](../erdos-gyarfas-nonregular-small-exponent/PROOF.md) already gives all prisms with at least five columns. Here we handle the triangular prism, the cube, and the three nonprism bases.

The regular case was handled by the [class-two regular theorem](../erdos-gyarfas-six-cubic-class-two-covers/PROOF.md). For a nonregular cover, the point stabilizer in H_3 has order three and can be normalized to S=〈u〉. The same upper-triangular coset action and 36 S-preserving automorphisms are used throughout. The verifier reconstructs the group multiplication and action independently of the search, and obtains the automorphisms by enumerating admissible images of the two generators and verifying the entire multiplication tables.

## A complete assignment reduction

Take one fixed spanning tree per base and normalize its labels to identity. Enumerate every possible ordered chord-gain tuple in H_3 up to the S-preserving automorphism group. At each position extend only with the least gain in its orbit under the subgroup fixing the preceding prefix, then restrict to the new prefix stabilizer. The standard prefix induction gives exactly one representative per orbit absent pruning. Each pruning condition is invariant under these automorphisms, so it cannot drop a needed orbit.

- If a projected simple base 4- or 8-cycle has a gain fixing a sheet, it lifts immediately to a cycle of the same length. Enumerate those base cycles directly; check the test when the largest-index chord on the cycle is assigned.
- Two noncommuting chord gains generate H_3. Retain their rank-two tree-and-chords core. In the seven template shapes with every nonregular H_3 slope [verified positive](../erdos-gyarfas-nonregular-small-exponent/PROOF.md), that core contains a dyadic cycle regardless of regauging. The seven shapes are T(1,2,2), T(2,2,2), B(2;4,4), T(2,2,4), T(2,2,5), T(2,3,3) and B(1;3,3). The verifier reconstructs the core shapes from the two edges and the tree.
- A final commuting tuple can be handled by the earlier abelian subgroup argument. For every other surviving representative, the packet supplies a literal lifted cycle.

| Base | Surviving leaves | Noncommuting representatives needing literals | Supplied lengths |
|---|---:|---:|---|
| K4 | 48 | 0 | All noncommuting cases already disposed locally |
| K3,3 | 198 | 24 | 24 C8 |
| Triangular prism | 2,437 | 2,025 | 2,025 C8 |
| Cube | 2,489 | 1,209 | 1,089 C8 and 120 C16 |
| Petersen | 6,800 | 360 | 360 C16 |

The verifier re-enumerates the canonical survivors and checks all 3,618 independent literal witnesses. Its graph construction, matrix model, and stabilizer-bitmask enumeration are separate from the search implementation. This is a computer-assisted proof, not a Lean theorem. It does not generalize the H_3 conclusion to every class-two group of exponent 3 or settle the original conjecture.

Run:

    node verify.js K4.json K33.json trianglePrism.json cube.json Petersen.json

Compare with REPLAY.log.
