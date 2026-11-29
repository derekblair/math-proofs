# A sharp dyadic bound for linear C₃ covers of the cubic dipole

**Theorem.** Let (D_3) be the two-vertex base with three distinct links. Let (V) be any finite-dimensional vector space over any finite field, and let (T) be a linear automorphism with (T^3=I). Every **simple** regular voltage cover of (D_3) by (V\rtimes_T C_3) has a simple cycle of length 4, 8, 16, or 32. The bound 32 is sharp even for connected covers. The same upper bound holds for (A\rtimes_T C_3) whenever (A) is finite abelian of order coprime to 210, with (T^3=I).

The dipole is relevant because every cubic bipartite graph has a proper 3-edge-coloring and thereby a permutation-cover presentation over (D_3). This dossier covers only simple **regular** covers with the specified groups, not all cubic bipartite graphs or all permutation covers.

## Proof ingredients

Orient the three links in the same direction, gauge label 0 to the identity, and allow the two remaining labels to vary. The cover is simple exactly when the three labels are distinct; equal labels give parallel edges at every corresponding sheet. After fixing the quotient exponent of each label, there are nine roots. For each nonzero exponent vector, conjugate away the part of the first such label on which (T^b-I) is invertible; in characteristic three, conjugate away its first two Jordan coordinates instead. The fixed or remaining coordinate is retained.

Each node of the proof gives either a pair of distinct projected links that are formally parallel throughout that region, or an **edge-indexed** dyadic closed walk. The parallel outcome cannot arise in a simple cover. A non-simple specialization of the walk yields two prefixes at the same base vertex and exponent whose translation vectors agree. Their difference gives all simultaneous linear equations at that child. Because at least one equation is new, the proof descends in remaining dimension. The checker redoes every step, verifies both types of leaves, and requires a child for every possible collision.

The rational certificate treats a trivial block and a nontrivial block with coefficient (z) satisfying (z^2+z+1=0); actual module reduction uses the projector ((I+T+T^2)/3). If no prime factor of (2\cdot3\cdot5\cdot7) divides the underlying group order, the projector and every verified pivot are invertible. On the nontrivial part use ((a+bT)(a+bT^2)=(a^2-ab+b^2)I) to specialize Eisenstein pivots. This yields the stated coprime-order abelian extension. In the other characteristics the checker uses the quadratic field for 2 and 5, the three eigenspaces for 7, and the regular length-three Jordan module for 3. Every shorter Jordan block embeds equivariantly into a regular block; a witnessed walk starting in the identity sheet stays in that embedded lift. All row operations and walks apply coordinatewise to arbitrary dimension.

| Coefficient mode | Roots | Verified nodes |
| --- | ---: | ---: |
| Exact rationals and Eisenstein rationals | 9 | 61 |
| Characteristic 2 | 9 | 18 |
| Characteristic 3 | 9 | 52 |
| Characteristic 5 | 9 | 60 |
| Characteristic 7 | 9 | 66 |

## Sharp connected cover

Use (p=19) and (T(x,y)=(x,7y)) on (mathbf F_{19}^2), and take the two nonidentity labels to be ((1,0;2)) and ((3,1;1)), where the last entry is the quotient exponent. The first label cubed gives a nonzero fixed translation, so the subgroup it generates contains the fixed-coordinate line and a pure generator of the quotient. The second label, multiplied by elements in that subgroup, produces a nonzero translation on the other line. The labels therefore generate the full group and the 2,166-vertex cover is connected. They are distinct from each other and from identity, so the cover is simple. The standalone checker tests absence of 4, 8 and 16 by actual lifted-vertex enumeration, and verifies a 32-cycle explicitly from the rational root witness.

## Replay

```sh
bash replay.sh
```

The replay regenerates the 61-node rational search certificate byte-for-byte, independently checks its arithmetic over the rational fields, then constructs and independently checks all four exceptional characteristics and the sharp example. It is computer-assisted and not an end-to-end Lean proof or a priority claim.

## Related work

[The structured-search paper of Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) gives general lower-order exclusions. [The honeycomb-torus preprint](https://www.researchgate.net/publication/400024915_A_Mechanism_Dichotomy_for_Power-of-Two_Cycles_in_Honeycomb_Toroidal_Graphs_of_Girth_6) gives a distinct girth-six class and its bound. The present proof treats explicitly specified, potentially nonabelian semidirect voltage groups. No priority is inferred from these comparisons.

## Strongest verified results in this PR

- [All regular metabelian cubic dipole covers](metabelian-witness/ALL-METABELIAN.md): sharp uniform bound 32, even for nonsplit groups.
- [Nonregular metabelian covers with no short marked quotient relations](metabelian-witness/LOCALLY-UNWRAPPED-SCHREIER.md): sharp bound 32, including arbitrary stabilizers under the stated quotient condition.
- [Nonregular abelian-by-C₃ monodromy](NONREGULAR-COVERS.md): sharp bound 32, including nonsplit extensions.
- [Nonregular abelian-by-C₂, C₅ and C₇ monodromy](prime-cyclic/README.md): sharp bounds 16, 16 and 32 respectively.

These are scoped computer-assisted theorems, not the unrestricted Erdős–Gyárfás conjecture. [Lean checks the finite word-flow certificate](metabelian-witness/lean/Replay.md), not the full group and graph result.
