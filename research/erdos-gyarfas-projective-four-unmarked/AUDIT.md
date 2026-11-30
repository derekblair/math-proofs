# Independent cold replay audit

Verified the supplied exact integer and literal map controls with Node
v24.22.3, and independently checked the mathematical reductions.

- Source contraction: `0384d69ad73881eb14eb6ebfa4b9dd13dfd42985`,
  `research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md`,
  file blob `b17ebce1e67bf447199c537b7285b763eef3c44a`. The proof is
  surface-independent: vertex-disjoint facial triangles shrink disjoint
  disks in any closed surface. The new parallel-edge cases both yield
  original C4, and a purported newly shared point traces to an already
  shared external edge. Other boundaries shorten by at most half, so
  they stay simple and have at least three edges.
- The comparison source at `06acdb8f505ff0236956537e3eaa98f8469d2419`,
  `research/erdos-gyarfas-projective-at-most-three-unmarked/PROOF.md`,
  indeed states both the projective three-unmarked theorem and the
  prior order bound `178u−90χ`.
- For the projective four-unmarked theorem, the exact profiles split
  by square / 2 T / 3 T / 4 T as 1 + 3 + 6 + 3 = 13. The quotient
  8-cycle rule holds only with at most four globally unmarked vertices;
  the general-surface proof does not use it except for specific marked
  configurations. In the T=4 case a pair of common long neighbors
  would need their same shared edge to meet four distinct triangle
  corners; only two endpoints exist. Its cap is 7 in the written
  affine estimate, or 6 in the exact three profiles. No case survives.
- The literal control has 28 original vertices, 12 quotient vertices,
  exactly four unmarked quotient vertices, at least one edge between
  unmarked vertices, a quotient facial triangle, and original C8/C16
  but no C4. The checker tests vertex links, edges, faces, and Euler
  characteristic, not just the graph.
- For the surface bound, three faces at one vertex have three distinct
  shared edges through it; polyhedrality permits no other pairwise
  identifications. Their union is a disk by gluing the third face
  along the two adjacent spokes. The common corner alone disappears
  from the boundary and the other endpoint of each shared edge appears
  once. This makes the nine triangle+hexagon tests exact.
- For a dirty face of size d with j unmarked vertices the charge rate
  is max(0,15−5d/3)/j. At a nontriangle unmarked vertex the maximum
  is 35/3 (at most one single-unmarked pentagon; with a square, no
  two-unmarked hexagon). At a triangle's unmarked corner the maximum
  is 35/3 (one three-unmarked hexagon can leave only a length-≥9
  third face). The order conversion is 3(70u/3−30χ)−2u.
- These are exact reproducibility checks with written topological
  reductions, not full Lean formalizations or priority findings.
