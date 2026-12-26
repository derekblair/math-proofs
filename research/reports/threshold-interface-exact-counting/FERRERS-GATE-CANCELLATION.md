# Remove exact cancellations before the hierarchical rank test

2026-12-03. A completed public Neon XHigh peer pass independently proposed exact Frobenius rank certification and a new explicit cancellation stress-test. The following preprocessing and example are independently verified. They refine the [hierarchical counting algorithm](HIERARCHICAL-DISPLACEMENT-SCORE-COUNTING.md), without claiming a general THR∘THR solver.

## Canonical finite keys, constant removal, and cancellation

On a rectangle X×Y, a bottom gate has matrix G_xy=[α(x)≥β(y)]. First replace the combined α and β scores by integer order ranks **with equal values sharing a rank**. All comparisons are preserved, and after initial evaluation/sorting the orthant backend no longer depends on bottom-coefficient bit widths. Top weights and any displacement labels still have their own bit costs. Interval minima and maxima can identify constant blocks early.

More generally the row-one sets of G are nested. Its labelled row sums therefore impose the inclusion order, tied rows being identical. Sorting by these sums makes each column contain precisely the suffix of length equal to its labelled column sum. Hence the complete labelled pair of row and column margins uniquely determines the original binary matrix, regardless of the order used by the gate or the numerical sizes of its coefficients. All margins are computed via one-dimensional sorted sweeps. Apply the same rule to the complement, which has margins obtained by subtracting each original margin from its opposite dimension. Use the lexicographically smaller of the two margin keys; a complemented occurrence contributes the original weight to the constant and its negative to the canonical gate coefficient. Sort keys exactly, cancel weights and discard zeros. This costs O*(m(|X|+|Y|)) with polynomial bit overhead; the rank-learning Gram batch then pays the square of the number of **remaining** gate classes rather than the square of m. It is safe even for gates with incompatible numerical projections. Marginals alone are not generally enough to identify an arbitrary matrix; nested rows are essential here.

When all remaining gates happen to have a simultaneous common column order, it can be tested by sorting the column margin vectors lexicographically and checking componentwise monotonicity. Each row then has at most one jump per remaining gate as one crosses the columns. Sorting and sweeping the jump positions counts that row exactly without invoking rank geometry. This is a fast path; a failure falls back to the general hierarchy rather than assuming the total score has high rank.

## An explicit stress test from the peer pass

Let h be the half-bit length, N=2^h, and write x,y for integer half-labels. Let rev reverse the h bits and let s(x) be Hamming weight. Set
```
B(x,y)=(2h+1)(rev(x)−rev(y))+s(x)+s(y)
F_xy=2[x≥y]+2[x_low=y_low=1] + 2[B≥2h]−2[B≥2h+1]−1.
```
The bracket difference vanishes except at (N−1,N−1), where it is one. This follows because a strict reverse-order difference forces both thresholds to agree, and equality forces x=y, for which B=2s(x). Nevertheless, on any dyadic sibling off-diagonal rectangle of side M≥2, sorting the free labels by reversed bits makes each of these two gate matrices triangular of rank M−1 or M. The bit that split the siblings gives the strict/weak diagonal; earlier fixed bits agree, and later bits occupy higher reversed positions. The equal **labelled** margins cancel them identically on every off-diagonal rectangle. The surviving F block is a nonzero constant plus an outer product of the lowest bits, hence rank two when the free lowest bits vary. Acceptance count is (5N²+2N)/8: all x≥y plus the pairs where both lowest bits are one and x<y.

For completeness the full score and reciprocal ranks hold at all h. Put K=N/2. Base matrices have even-class/odd-class upper and lower entries a0,c0 and a1,c1, where class 1 means both indices odd. Set Δ_i=c_i−a_i. In descending row order subtract row i−2 from row i, i≥2, then subtract row 0 from row 1. Rows i≥2 have only two possible entries, in columns i−1,i, with pairs (Δ0,Δ0) for even i and (Δ0,Δ1) for odd i. Expanding in column 0 and then row 1 gives the determinant
```
c0((c1−a0)Δ0^(K−1)Δ1^(K−1)
     +(a1−a0)Σ_{j=1}^{K−1}Δ0^(K−1+j)Δ1^(K−1−j)).
```
The leading odd-size minor has determinant Δ0 times the preceding even-size determinant (or c0 at size one). Apply this formula and the bottom-right cofactor update to (a0,c0,a1,c1)=(-1,1,1,3), update +2 for the score, and (-1,1,1,1/3), update -2/15 for its reciprocal. The determinants are respectively (N+1)2^(N−1) and 4^(K−1)(7·3^K+3(−1)^K)/(5·3^K), both nonzero. In addition, the even rows and **odd** columns are disjoint and form a ±1 triangular-step submatrix of determinant magnitude 2^(K−1). The same holds for reciprocals. Thus both ranks stay at least N/2 after any diagonal edit. Using disjoint row and column sets here repairs a diagonal-intersection oversight in the peer's suggested argument.

## Independent checks

Run `node check-ferrers-gate-cancellation.js` and `node check-ferrers-peer-fixture.js`. The first checks all 230 Ferrers three-by-three matrices, 11,818 scored sites in 145 fixtures, exact constant/complement/cancellation, and 161 direct common-order row counts. The second checks both determinants and counts at N=4,8,16,32, the disjoint minor, 52 off-diagonal blocks and 1,240 cancelling entries. The results are written proofs and exact replays, not a general Lean proof. No priority is claimed.
