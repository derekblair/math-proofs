# The GP(4k,k) slice of Pensaert’s conjecture

For every integer k ≥ 3, GP(4k,k) is Hamilton-connected when k is even and Hamilton-laceable when k is odd. More precisely, for odd k there is a Hamilton path exactly between opposite colors. The statement also covers k=1 with the same rule. At k=2 the only exceptions are inner pairs whose indices differ by 4 modulo 8.

This is an unbounded written construction using kernel-checked finite data. The full graph splicing proof has not yet been assembled end to end in Lean. No priority claim.

## The four-rail representation

Use columns i from 0 through k−1 and rows 0 through 7. Row r represents the vertex with index rk+i in the outer cycle if r<4, and the inner vertex with index (r−4)k+i otherwise. Inside each column, the inner rows form a square and there are four spokes. Horizontal edges between successive columns lie on the four outer rails. At the seam, the outer edge from row r in the last column goes to row r+1 modulo 4 in column zero.

For odd k, color an outer vertex by the parity of its index and an inner vertex by the opposite parity. Outer edges reverse parity, inner edges change the index by odd k, and spokes reverse the layer bit. Hence this is a bipartition. A Hamilton path on the 8k vertices alternates colors and has odd length, so its endpoints have opposite colors. At k=2, the independently known antipodal inner exception reduces by rotation to inner indices 0 and 4. The included Lean depth-first recursion establishes nonexistence for that pair in the literal 16-vertex graph.

## Insertion in two columns

A cut after a column carries the subset of outer rails whose crossing edges are used by the path. For each of the 14 nonempty proper masks, the certificate gives paths through a two-column square segment. The paths partition all 16 new vertices and take each selected rail from its own row in the first column to the same row in the second. They use only spokes, inner square edges and straight rails.

Insert the segment and replace each used crossing edge by its row path and the two attachments. The right attachment at the seam retains the old cyclic row shift. Reverse a replacement when the old Hamilton path traversed its edge backwards. The inserted interiors are disjoint, and every new vertex appears once. All other edges of the path remain valid under the column shift. The selected mask also appears at the trailing cut of the insertion, so the operation repeats arbitrarily at the same site. Distinct sites remain valid after shifting their column numbers.

## Reduction to the checked table

Rotate the cyclic indices so the first endpoint is at column zero and row a=0 or a=4. The other endpoint has column d and row b. If d=0, reduce the one gap k−1. If d>0, reduce both gaps d−1 and k−d−1. A gap of length 0 or 1 stays unchanged. Every larger gap x is reduced to 2+(x−2 mod 2), leaving a nonnegative even number of columns to restore. This preserves the parities of k and d, hence the color condition, and it does not reduce any k≥3 case to k=1 or k=2. Reduced k is at most 8.

The finite table supplies one literal Hamilton path for each of the 235 admissible reduced cases. In each gap of reduced length 2 or 3, it specifies an insertion site with a nonempty proper rail mask. For two distinct marked columns, the first site is after the first and before the second, and the second site is after the second, possibly the seam. For the same marked column, the sole site is after it. Repeating the two-column insertion reconstructs all original gap lengths. This proves each positive case for all k.

## Reproduce and scope

- `lean PetersenSquareBase.lean` (Lean 4.34.1) kernel-checks the reduction, 235 endpoint cases, 14 gadgets, and the known GP(8,2) exception. The terminal run exited 0 using only standard axioms; no native shortcut.
- `node audit.js compact.json` rebuilds the literal Hamilton paths and local gadgets without the frontier transfer, and checks 1,309 paths with zero to three insertions at each applicable site. The unchanged audit ran successfully in V8. These finite tests are not used as a substitute for the unbounded insertion argument.
- `node generate.js` regenerates the compact table using exact frontier paths.

[Pensaert’s thesis](https://uwspace.uwaterloo.ca/items/9349e19e-79a4-4dd1-8249-3ccc53beb909) formulates the broader n>3k, k>2 conjecture and proves the different n=3k+1 slice. This report is for n=4k only. [Vanderspek, chapter 2](https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/loretta-v.pdf#page=16) treats the small jump-two endpoint classes. The antipodal GP(8,2) pair is not a counterexample to Pensaert, which assumes k>2.