# Regular covers with abelian kernel and quotient C₄, C₆, C₈ or C₉

For each of the four indicated cyclic quotients, every simple regular cubic dipole cover whose group is an extension of a finite abelian kernel by that quotient contains a simple cycle of length 4, 8, 16 or 32. No splitting is assumed. This only addresses regular covers for these quotient orders, unlike the preceding prime-order results. The four checks support the small cyclic-abelianization cases in [the primitive-relation theorem](../metabelian-witness/PRIMITIVE-RELATION.md).

Embed the extension into the wreath product by cyclic-coordinate shifting. For the regular cover, two same-side prefixes can coincide only if their quotient exponents agree and their full translations agree in each coordinate. The ancestral lattice tracks the genuine vanishing integer coefficient vectors on the unknown translations. No conjugation normalization is used here, since a nonzero exponent need not generate the cyclic quotient. Each candidate either supplies parallel edges at the root or a checked closed dyadic walk. The exact verifier processes every possible repeated prefix by adjoining its separate coordinate differences. The same identity-root embedding preserves both the valid cycle and the checked obstruction to simplicity.

| Order | Exponent choices | Verified lattice nodes |
|---:|---:|---:|
| 4 | 16 | 163 |
| 6 | 36 | 367 |
| 8 | 64 | 491 |
| 9 | 81 | 642 |

Run `bash replay.sh` to regenerate the certificates, check their hashes and verify all nodes independently using column Hermite normal form. Requires Python 3 with SymPy 1.14.0 and C++17. This is not a Lean verification, a priority claim, or a proof for arbitrary cyclic quotients.
