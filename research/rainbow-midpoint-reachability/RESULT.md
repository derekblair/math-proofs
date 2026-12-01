# Explicit exponential reachability in the batched rainbow degree-state model

#232 groups literal half-paths by their 0/1/2 degree vector while building a batched rainbow 2-factor generator for a deleted vertex of a one-factorization of K_(2m). At every prefix it retains exactly the reachable states of max degree two that leave at least one requested root at degree zero. Its setup bound uses 3^(2m)=9^m possible signatures. Here is a lower bound on explicit-state enumeration for a prescribed color order and split, not on arbitrary algorithms or color-order optimization.

**Theorem.** There are arbitrarily large orders 2m, fully specified one-factorizations and color orders, with at least

    108319 · 1145639^(m/8−1) = Ω(5.7198017158^m)

distinct reachable degree states at the terminal layer of the length-m half, even if one prescribed deleted root must have degree zero throughout. The same lower bound holds when all roots are requested. The exponent shown in decimal is rounded down; exact base is 1145639^(1/8). These are distinct signatures, not merely that many literal paths.

## Product lift

Let q=16, s≥2 and E=F_(q^s). View the vertices as F_q×E, giving N=q^(s+1)=2m. Each nonzero additive difference d yields the perfect matching pairing each v with v+d, because characteristic two implies adding d is a fixed-point-free involution. Every unordered pair receives exactly its own difference, so this is a one-factorization.

Fix c∈E outside F_q. For each a∈E take the q-vertex flat

    G_a = { (x,(1+cx)a) : x∈F_q }.

For each first coordinate x the multiplier 1+cx is nonzero (if x≠0, equality would put c=−1/x in F_q), so these flats partition the vertex set. The internal edge colors of G_a are precisely the q−1 differences (y,cya) for y∈F_q nonzero. For a≠b the two palettes are disjoint: equality fixes y by the first component and then a=b by field cancellation. Each listed color perfectly matches the whole flat internally. Replace the internal K_q's coloring by any K_q one-factorization using its same palette, leaving all external edges unchanged. This preserves the global matching property because for each recolored flat and each palette color the set of vertices covered within that flat was already the entire flat; no external edge of that color touches it.

Inside every flat use the circular factorization on labels 0,..,15. Start with row (0,1,...,15); each round pairs positions i and 15−i for i<8, then rotates positions 1 through 15 by moving the last occupant to position 1 and fixing position 0. There are 15 rounds indexed from 0. Choose rounds (0,1,2,5,6,8,9,11) for each flat. Their global color labels are distinct. Place these selected colors as the final m colors, grouping the eight colors of each flat consecutively in the specified local order. The other m−1 colors make the first half.

Restrict a subfamily of the right-half paths to edges internal to their own flats. Local choices in different flats have disjoint vertices, so independent local degree signatures concatenate injectively to global signatures, all on the same layer. In one flat require local vertex 0 to have degree zero; all partial choices then preserve that designated root because degrees only increase. This verifies the exact root pruning rule on every prefix, regardless of other flats. Any one prescribed root label can be accommodated by relabeling the final graph.

## Finite seed certificate

Exact packed-state recurrence (base 4 with one unused digit; loading a third incidence is explicitly forbidden) yields the following counts after the eight rounds:

    8, 64, 491, 3485, 21514, 110505, 425609, 1145639.

Of the terminal signatures, 108319 have vertex 0 degree zero. The separate C++ literal verifier traverses all admissible selected-edge sequences without state dedup while exploring, then independently deduplicates base-3 terminal vectors and reproduces both numbers. The Python field replay also verifies each color exactly matches all vertices in a completely instantiated 64-vertex version of the lift, including the palette rewiring. These two verified local integers and the product argument prove the claimed lower bound.

The construction does not show that 9^m is tight, or that an optimal ordering, compressed product representation, pruning only states that extend to full factors, or arbitrary algorithms require this setup work. It supplies an explicit exponential obstruction for any method materializing every legal degree signature in the specified DAG semantics. No factor-output lower bound, PP12 plane result, Lean verification or literature priority is asserted.

## Separate randomized decision comparison, not a listing replacement

For a deleted root fix N'=2m−1 surviving vertices. Give each allowed directed arc u→v a private indeterminate x_uv, and put x_uv z_c in the (u,v) entry for its undirected edge color c. Zero forbidden arcs and diagonals. The determinant has color degree N'. Its all-colors inclusion–exclusion sum over setting each z_c to 0 or 1 extracts exactly the monomials containing all N' colors, each once. A term is a directed cycle cover: its cycles cannot have length two because both arcs of a two-cycle would have the same color, and no loop is allowed. Hence the underlying undirected edges are a rainbow 2-factor. Conversely separately orient each cycle of any rainbow 2-factor to obtain such terms. Distinct permutations use distinct private directed-arc monomials, so formal coefficients ±1 do not cancel; assigning undirected-paired arc variables instead can lose this property.

Evaluate over a field of size sufficiently larger than N' with random independent arc values. A false positive is impossible, and a positive instance can return zero with probability at most N'/|field| by Schwartz–Zippel. It costs O(2^(N') poly(N')) field operations and polynomial workspace per root. This is only one-sided randomized detection; neither exact full listing, output-sensitive enumeration, nor true-count extraction is claimed. General determinant-summation theory, including cycling-cover sieves, is prior (see [Björklund, Exact Covers via Determinants](https://arxiv.org/abs/0910.0460) and [Determinant Sums for Undirected Hamiltonicity](https://arxiv.org/abs/1008.0541)). The replay compares this formal filter's evaluations against literal degree-two tests on 48 finite circular-factorization restrictions; this does not remove the randomized theoretical false-negative probability.

## Replay

Run sh replay.sh with Python 3 and a C++17 compiler. The full replay is small enough to regenerate rather than trusting archived logs. No external packages or remote writes.
