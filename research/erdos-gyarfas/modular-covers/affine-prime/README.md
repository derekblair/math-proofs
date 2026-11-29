# Generic 32-cycle certificates for all affine primes

Start with K₃,₃ or Q₃ and a regular voltage cover by the group of maps
(x\mapsto \omega^b x+a\), where (a\in\mathbf F_p), (p\equiv1\pmod3), and (omega) is a primitive cube root of unity. Span-tree gauge leaves 4 or 5 labels respectively. Fix their exponent digits (b\in\{0,1,2\}) arbitrarily, and let the translation coordinates range over (mathbf F_p^r).

**Scoped theorem.** For every such fixed exponent vector and every prime (p>9) congruent to 1 modulo 3, the proportion of translation assignments having a simple cycle of length 16 or 32 is at least (1-17/p) for K₃,₃ and (1-14/p) for Q₃ (read a negative bound as zero). For 179 of Q₃’s 243 exponent vectors, the bound improves to (1-3/p), with a cycle of length 16. This does not assert all assignments have a dyadic cycle. The separate finite (p=7) dossier does establish that for (p=7).

## Certificate and proof

In the ring (mathbb Z[z]/(z^2+z+1)), write the lifted state along a base walk as (base vertex, exponent, vector of (r) translation coefficients). Start at the identity sheet. Forward multiplication by a label at exponent (b) adds (z^b) times that label’s translation, and adds its exponent modulo 3. For a reverse edge use the inverse label. Formal equality of states implies equality after every specialization (z=\omega), (a=a_1,\ldots,a_r).

For each exponent vector, `witnesses.txt` provides a projected walk of length 16 or 32, starting and ending at the same formal state. Before the closing edge, all formal states are distinct. A collision can only occur between two prefixes at the same base vertex and exponent. Their nonzero coefficient difference yields a homogeneous linear form in the translations and thus at most (p^{r-1}) collapsing assignments, provided its coefficient vector does not vanish at (z=\omega).

If every coefficient (x+yz) of one of these differences vanished at (\omega), the prime would divide each integer norm (x^2-xy+y^2), because the norm is the product of both specializations. The verifier takes the gcd of the nonzero norms for each form. It confirms that the maximum gcd is 9 for K₃,₃, 1 in the 16-cycle Q₃ rows, and 4 in the 32-cycle Q₃ rows. Thus no relevant coefficient vector vanishes at (p>9). The verifier counts distinct possible collision forms up to sign and confirms maxima of 17, 3, and 14, respectively. A union bound proves the claimed proportions.

| Base | Certificate length | Exponent vectors | Most forbidden hyperplanes | Largest gcd of coefficient norms |
| --- | ---: | ---: | ---: | ---: |
| K₃,₃ | 32 | 81 | 17 | 9 |
| Q₃ | 16 | 179 | 3 | 1 |
| Q₃ | 32 | 64 | 14 | 4 |

The row splits are properties of the supplied witness selection. The theorem does not require a lower bound on the shortest possible cycle.

## Replay and remaining work

```sh
python3 verify.py witnesses.txt
c++ -std=c++17 -O3 -Wall -Wextra symbolic32.cpp -o symbolic32
./symbolic32 > generator-summary.txt 2> regenerated-witnesses.txt
python3 verify.py regenerated-witnesses.txt
cmp witnesses.txt regenerated-witnesses.txt
```

`verify.py` derives base edges and the spanning tree independently, multiplies coefficient polynomials explicitly, checks every exponent vector exactly once, and verifies closure, distinct formal prefixes, and the collision bounds. The generator uses a meet-in-the-middle match of 16-edge paths to find the length-32 witnesses. The generator is not needed to replay the certificates.

This is an exact symbolic certificate with a written specialization and counting argument, not a Lean formalization, a cryptographic assertion, a full Erdős–Gyárfás proof, or a verified novelty claim. All remaining translation assignments for each exponent vector are contained in a union of at most 17 or 14 explicit hyperplanes. Proving or disproving elimination on these exceptional hyperplanes is an open part of this investigation.
