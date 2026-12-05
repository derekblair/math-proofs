# No three-site cut in either remaining nineteen-point profile

The two nineteen-point profiles for the rank-eight weight-136 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4) cannot have **any** three-site spectral side. This is a sign argument and does not enumerate the sixteen-site opposite side. It does not yet settle either half-distance or the conjecture. The finite arithmetic below has an exact replay but no Lean proof.

In the local seven-dimensional row, three distinct spectral sites form an affine basis of rank two. Normalize them to 0 and the two unit vectors, with positive signs. The ternary-centered inverse in two bits is (0,1,1,−1); after lifting, the integer Walsh row A is (32,32,32,−96) on its two-dimensional frequency plane and zero elsewhere.

As in the [short-side phase argument](RANK-EIGHT-D166-FINAL-EXCLUSION.md), the zero set rules out both an odd local correction count and nonzero correction XOR. It forces the ordinary quadratic phase everywhere, because the frequency hull has codimension five. In the equation A=3T+σb, with b in {6,−2,−10,−18}, the signed value σT is congruent to 6 modulo eight, and |T| is at most the total correction count, hence at most 27. Checking these scalar conditions with the actual sign of A forces T=+10 or +14 on each of the three entries A=+32, and T=−26 on the entry A=−96.

Move that last frequency to zero and negate T. These operations only multiply the spatial signed correction terms by signs. The new zero-frequency value is 26, so there must be exactly 26 correction terms and every term is now positive. On the translated linear two-plane, the other three transform values are at most −10. Summing the four transform values counts four times the number of correction sites in the orthogonal spatial flat. That sum is nonnegative, but it is at most 26−30=−4. Contradiction.

The same argument works without an assumption that this cut is the minimum. Run `python3 w136-m19-three-cut-signs-1955.py` to replay the palette and fiber arithmetic.
