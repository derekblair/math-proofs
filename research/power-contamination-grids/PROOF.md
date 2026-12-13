# Power contamination on grids — proofs of Conjectures 2 and 3 of arXiv:2509.12756v3 (Mehiri–Nadji)

Grid G(n,m), cells (i,j). Section 1 uses 1-indexed columns; Section 2 uses 0-indexed rows/columns. A cell u gets contaminated from contaminated v,w by rules (a)-(h):
(a),(b) v,w diagonally opposite around u; (c),(d) v,w VN-opposite around u; (e)-(h) v,w are two perpendicular VN neighbours of u.
In every rule v,w ∈ M(u) (Moore nbhd), hence d∞(v,w) ≤ 2.  C(S) = closure. alpha_{n,m} = # minimum contaminating sets.

## Conjecture 2: alpha_{2,2k+1} = (k+1)(3k+2)2^{k-1}

Column contents x_j ⊆ {U,D}. For n=2 rules (a)-(c) never apply. Hence:
* an empty column gains row r only by (d): r ∈ x_{j-1} ∩ x_{j+1};
* a nonempty column gains the other row r iff r ∈ x_{j-1} ∪ x_{j+1} (rules (e)-(h), or (d)).
(Boundary columns have one neighbour.)

**Theorem A (characterisation, m ≥ 2).** S contaminates G(2,m) iff
 (1) columns 1 and m are nonempty, (2) no two consecutive columns are empty, and
 (3) some column is full, or some two adjacent nonempty columns are singletons in different rows.
*Necessity.* (1): an empty end column could only gain via (d), needing two horizontal neighbours. (2): two adjacent empty
columns each need the other to be nonempty first. (3): if it fails, the invariant "no full column, any two adjacent nonempty
columns are equal singletons" is preserved by every single step (a singleton r-column can only gain r' from a neighbour
containing r'; an empty column gains r only between two r-singletons, creating an r-run), so the grid never becomes full.
*Sufficiency.* (3) produces a full column (U next to D: both become full by (e)-(h)). A full column F makes an adjacent
nonempty column full; an empty neighbour of F has (by (1),(2)) a nonempty column on its other side, sharing a row r with F,
so it gains r by (d) and then becomes full. Induction spreads F across the grid.

**Count for m = 2k+1, k ≥ 1.** By (1),(2) at least k+1 columns are nonempty, and k+1 cells (all singletons in the unique
alternating pattern, no two nonempty columns adjacent) violate (3). So gamma_c = k+2 (achieved). Sets of size k+2:
* k empty columns: pattern forced (even columns empty); one of the k+1 nonempty columns is full, rest singletons:
  (k+1)·2^k, all valid by (3).
* k-1 empty columns: k+2 singleton columns; choose k-1 pairwise non-adjacent empty columns among the 2k-1 interior ones:
  C(k+1,k-1) = C(k+1,2) patterns; nonempty columns form k maximal runs; (3) fails iff each run is constant: 2^k of the
  2^{k+2} letterings. So C(k+1,2)·3·2^k = 3k(k+1)2^{k-1}.
* fewer empty columns would need > k+2 cells.
Total (k+1)2^k + 3k(k+1)2^{k-1} = (k+1)(3k+2)2^{k-1}.  ∎  (Also reproduces alpha_{2,2k} = k·2^k.)

## Conjecture 3: alpha_{2k+1,2k+1} = r_k (large Schröder, A006318(k): 1,2,6,22,90,394,...)

**Lemma S (stability).** Let U be a union of full axis-parallel boxes, pairwise at Chebyshev distance ≥ 3. Then no cell outside
U can be contaminated from U. (A rule uses v,w with d∞(v,w) ≤ 2, so v,w lie in one box B; B = [r0,r1]×[c0,c1] is a product of intervals, so if two
VN neighbours of u, or a diagonally opposite pair around u, lie in B, then u's row and column lie in [r0,r1] and [c0,c1], i.e. u ∈ B.)  Consequently C(S) ⊆ U whenever S ⊆ U.

**Merge procedure.** Start with the 1×1 boxes of S; while two boxes have d∞ ≤ 2 replace them by their bounding box.
The final family F is pairwise d∞ ≥ 3, its union U ⊇ S, so C(S) ⊆ U. If |F| ≥ 2, a cell VN-adjacent to a box but outside
it is in no box, so U ≠ V. Hence: **S contaminating ⇒ the procedure ends in the single box = whole grid.**

**Weight.** t(box) = height + width + 2. For d∞(A,B) ≤ 2 the bounding box has height ≤ h_A + h_B + 1 and width
≤ w_A + w_B + 1, so t(merge) ≤ t(A) + t(B), with equality iff A,B have disjoint row ranges separated by exactly one row and
disjoint column ranges separated by exactly one column. t(point)=4, t(G(n,m)) = n+m+2.
**Corollary L.** gamma_c(G(n,m)) ≥ (n+m+2)/4. For n=m=2k+1: |S| ≥ k+1, and if |S| = k+1 every merge is tight; by induction
each box built from p points has height and width 2p-1 with its points on every second row and column, one per row/column.
So a minimum set is {(2π(j), 2j)} for a permutation π of {0..k} (this re-proves the square case of the paper's Lemma 5, i.e. Prop 9; gamma_c = k+1 by the paper's
Theorem 1 or by the construction below).

**Theorem B.** For π ∈ S_{k+1}, P_π = {(2π(j),2j)} contaminates G(2k+1,2k+1) iff π is ⊕/⊖-separable (equivalently avoids 2413, 3142: Bose–Buss–Lubiw 1998).
*⇐* Induction on the ⊕/⊖ tree: closure of a block contains its bounding box. Merge lemma: if A=[r0,r1]×[c0,c1] and
B=[r1+2,r2]×[c1+2,c2] are full, then (r1+1,c1+1) is hit by (a); row r1+1 and column c1+1 fill outward by perpendicular VN
rules; the two remaining quadrants fill cell by cell from the corner (each cell has two perpendicular filled VN neighbours).
⊖ symmetric with (b).  The root box is the whole grid.
*⇒* Run the merge procedure. Invariant: the boxes' point sets partition P_π, and each box is the bounding box of an interval block of π (consecutive columns and
consecutive values) whose pattern is separable. Two such boxes have row distance 2·(index gap) ≥ 2 and column distance ≥ 2,
so d∞ ≤ 2 iff they are adjacent in both columns and values, i.e. their union is an interval block equal to A⊕B or A⊖B,
again separable. Contaminating ⇒ one final box ⇒ π separable.
Combined with Corollary L: alpha_{2k+1,2k+1} = #separable permutations of length k+1 = r_k (Shapiro–Stephens 1991, 'Bootstrap percolation, the Schröder numbers, and the N-kings problem'; West 1995). ∎

Computer checks (/var/tmp/wide/pc): brute force over all subsets of size gamma: 2×m for m ≤ 13, n×n for n=3,5,7,9 (incl. structure);
permutation characterisation vs separability for k ≤ 5 (and more in pcperm).

Review: agy (Gemini 4 Neon xhigh) adversarial referee, 2026-12-06: VERDICT CORRECT; minor gaps (wording of Lemma S, partition clause, indexing, citation) fixed above. Report: REVIEW.md.
