# Tokushige length 30: exclude 3+1+1 row sums

This checkpoint is a computer-assisted exclusion of a single row-sum partition, not of the other partitions or arbitrary lengths. It uses the existing four-row neutral-block atlas at lengths 11 and 12 and the prior two-eleven-fibres obstruction, which did not depend on an ambient margin filter.

## Gauge and all ten phases

Here irreducible means no 3-, 6-, or 9-position block that can be marked with all five hue histograms flat. For each pair of rows no residue fiber can have more than 11 positions (collapse its rows and use the four-row 12 result) and two 11 fibres are impossible. For length 30, equal row sums modulo three force a flat pair margin (10,10,10) and unequal sums force a skew margin. Indeed if the three counts are (9,10,11), the residue sum is heavy minus light, not zero; the flat margin has zero residue sum.

Label the size-three class A={0,1,2}, and the two singleton classes B=3 and C=4 in cyclic order of their row sums. Orient all seven cross edges A→B, B→C, C→A. The row sum difference on each oriented edge is +1 modulo three. For such an edge with heavy residue h, the ordered counts at h,h+1,h+2 are (11,10,9). Use independent row translations to gauge the tree of three A→B edges and one B→C edge to heavy residue zero. Since the word has length 30, row sums do not change under these translations. The phases H_i on C→A_i are now the three independent oriented triangle sums. Permuting the three rows of A sorts H_i, yielding exactly the ten multiset representatives in {0,1,2}^3. No reflection equivalence or omitted phase is required. After fixing a sorted representative, its preserving permutations of A still act; since the first fiber is B→C, it is invariant under this action even if normalization uses a different row in A after permutation.

## Exact touching-edge table filter

For a normalized column (0,x1,x2,x3,x4), let U_e=x_head-x_tail-h_e. Each cross edge equality U_e=0 is a size-11 fiber and falls in the complete 72-template weighted four-row atlas, lifted with the known phase. Enumerate 27 row translations, giving 1,944 states on each edge. Any pair of distinct cross edges has nine common normalized types: their affine equations have independent coefficient vectors because the two-element supports differ. On this common slice, both states must agree on all nine integer multiplicities.

For touching cross edges e,f, put their U_e,U_f values into a 3-by-3 count table whose row and column margins are each (11,10,9). The histogram of U_f on the heavy fiber of e is the first row; that of U_e on the heavy fiber of f is the first column. Two extra constraints follow:

- If the edges have the same head or the same tail, U_f-U_e is a same-class difference, up to sign and an additive constant. Its margin must be (10,10,10).
- Otherwise the edges are oriented consecutively and form a triangle on all three row-sum classes with a third cross edge g. If its phase sum is F=h_e+h_f+h_g, then U_e+U_f+U_g=-F. Thus the count of antidiagonal U_e+U_f=s is M[-F-s] for M=(11,10,9) indexed modulo three.

The exact precomputation enumerates every compatible table by choosing its first two rows with prescribed row sums, deriving its last row from the column margins, retaining nonnegative entries, and checking the specified cyclic diagonal. It yields 55 flat-difference tables and 55,45,55 triangle tables for F=0,1,2; the numbers of distinct admissible ordered (first-row, first-column) pairs are identical. This gives a rigorously necessary local test, not any assumption that a compatible table by itself can be realized globally.

## Bounded exact search and results

Choose B→C first (up to the A-phase-preserving row permutations), then repeatedly choose a shortest remaining fiber domain. Keep only states compatible on all nine intersection counts and the touching-edge table test when applicable. A selected assigned union is well-defined; a global profile must extend it, so an overflow in any exact ambient margin excludes it. Any neutral block in the union rules out irreducibility; the same exact triple-complement oracle from length 31 both finds and validates the literal marking. No unresolved terminal is treated as failure.

All ten phases ran within a strict cap of 2,200 visited nodes each:

| flux | visited | empty future-domain proposals | positive neutral six | margin overflow |
|---|---:|---:|---:|---:|
| 000 | 419 | 1,017 | 23 | 0 |
| 001 | 1,061 | 2,421 | 15 | 2 |
| 002 | 252 | 1,414 | 0 | 0 |
| 011 | 1,061 | 2,225 | 17 | 0 |
| 012 | 468 | 2,560 | 0 | 0 |
| 022 | 87 | 1,149 | 3 | 0 |
| 111 | 396 | 808 | 0 | 0 |
| 112 | 252 | 1,336 | 0 | 0 |
| 122 | 84 | 1,140 | 0 | 0 |
| 222 | 12 | 408 | 0 | 0 |

Total visited 4,092, empty proposals 14,478, positive literal six-blocks 58, margin overflows 2. No branch reached a third selected fiber, no terminal was left, and no cap was hit. Thus there is no irreducible five-row length-30 profile with this row-sum partition.

## Replay

Invoke tokushige-30-three-one-one-control.js with the frozen 72-template JSON as sole argument. Input SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Control source SHA 385da3aa966116f98b2eacaaf159cc4b95557844ac6ad2a504ab1f08f77acbd7; exact V8 log SHA b908f800f10e7faf3f08650cfe1682b1db33db353b9e623140044fe5d5525675. No Lean, other partition, or first-six resolution claim.
