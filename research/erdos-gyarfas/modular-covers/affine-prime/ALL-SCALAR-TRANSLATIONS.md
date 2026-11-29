# Extension to arbitrary scalar translation spaces

**Theorem.** Let (K) be any finite field with a primitive cube root of unity (omega), and let (V) be any finite-dimensional (K)-vector space. Every regular voltage lift of (K_{3,3}) or (Q_3) by (V\rtimes C_3), where the generator acts as the scalar (omega), has a simple cycle of length 4, 8, 16, or 32. This includes arbitrary extension degrees and translation dimensions, not just the prime fields in [the initial sharp theorem](COVER-ALL-PRIMES.md). A uniform bound of 32 is still sharp by the earlier connected examples with translation dimension one. It is not claimed sharp for each particular field and dimension. The updated sharpness checker additionally verifies connected examples over the smaller primes 139 (K₃,₃) and 103 (Q₃), with 2,502 and 2,472 vertices respectively.

At each node of the rational certificate, all linear equations can be interpreted as vector equations on (V), rather than scalar equations on the field. Solving for a pivot remains valid because scalar multiplication by a nonzero field element is invertible on every vector space. The gauge argument, affine conjugation, identities giving closure, and relation for every possible collision are otherwise unchanged. Thus the same descent covers every (V), in every characteristic where the checked rational pivot norms are units. In particular it is unnecessary to enumerate vectors.

For the remaining characteristics, certify over the smallest field containing (omega): (mathbf F_4) in characteristic 2, (mathbf F_{25}) in characteristic 5, and the prime subfield in characteristics 7, 13, and 19. For each, the independent checker verifies every quotient exponent and every collision branch. Each identity and nonzero pivot remains valid in any field extension of that coefficient field. Either choice of primitive root gives isomorphic groups via inversion on (C_3). Characteristic 3 has no primitive cube root in a field.

| Characteristic | K₃,₃ checked nodes | Q₃ checked nodes |
| --- | ---: | ---: |
| 2 | 162 | 486 |
| 5 | 651 | 1,575 |
| 7 | 188 | 1,163 |
| 13 | 502 | 1,372 |
| 19 | 488 | 1,429 |

The generator and independent exact verifier replay all of these certificates with:

```sh
bash replay-extension.sh
```

This argument requires that a single scalar (omega) acts on the full translation vector space. It does not assert the result for arbitrary non-scalar (C_3) actions, for arbitrary semidirect products, or for all graphs of minimum degree three. The algebra and search checks here are standalone C++ and Python, not a Lean formalization.
