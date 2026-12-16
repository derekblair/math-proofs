# All finite abelian translation kernels, with no characteristic exception

**Strengthening.** In the [dipole theorem](README.md), replace the vector space by **any finite abelian group** (A) and (T) by any automorphism with (T^3=I). Every simple regular voltage cover by (A\rtimes_T C_3) has a simple cycle of length 4, 8, 16 or 32. The earlier connected example still gives sharpness. No coprimality, elementary-abelian, or field assumption remains. This does not apply to every nonregular cover of the dipole.

Let (R(x_0,x_1,x_2)=(x_2,x_0,x_1)). The map (a\mapsto(a,T^2a,Ta)) embeds the original action into the cyclic-coordinate action on (A^3). A cycle found from identity using labels from the embedded subgroup stays in that subgroup. It therefore suffices to treat arbitrary labels in (A^3\rtimes_R C_3), with the tree edge at identity. Conjugation by a translation changes the first nonzero-exponent label by some element of (operatorname{im}(I-R^b)). For (b=1,2) this image is exactly all triples that sum to zero: for (I-R), any ((u,v,-u-v)) is obtained from ((0,v,-u)), and (I-R^2=-R^2(I-R)). We can thus set the first two coordinates of that label to zero without dividing by 3 or any other integer.

Let the six possible translation coordinates of the two labels be the images of the standard basis under an evaluation map (phi:mathbb Z^6\to A). A certificate node represents an explicitly generated lattice (L\subseteqkerphi). The three translations of any prefix can be represented by coefficient vectors modulo (L); the group action merely permutes those three vectors. A node witnesses either two distinct links that are forced parallel or an edge-indexed closed dyadic walk. The former is impossible in a simple cover. If the walk specializes with a collision, both prefixes have the same base vertex and exponent, and all **three** coordinate differences lie in (kerphi). The checked child adjoins exactly these differences to (L). It is strictly larger than (L), verified by exact lattice membership. Every possible prefix collision gets a branch. The finite certificate and strict inclusion ensure termination at a simple cycle.

The certificate has nine roots and exactly 120 checked lattice nodes. All arithmetic uses integral lattice membership, not rational span; torsion and mixed prime powers are not lost. The C++ generator uses a row-lattice reduction. The independent Python verifier uses SymPy's column Hermite normal form and checks closure, parallel leaves, every prefix pair, and exact child lattice inclusion.

```sh
bash replay-integral.sh
```

The replay requires Python 3 with SymPy (tested with 1.14.0) and a C++17 compiler. It regenerates the certificate byte-for-byte and checks the literal certificate independently. This is not an end-to-end Lean proof or a resolution of the unrestricted conjecture.
