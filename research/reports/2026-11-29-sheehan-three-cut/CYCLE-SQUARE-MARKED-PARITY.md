# Cycle squares: exact marked counts and the period-seven parity boundary

In the simple quartic graph (C_n(1,2)), (n\ge5), let (A_j) be the number of subsets of a linear (j)-position word with selected indices at distance at least three. Then (A_0,A_1,A_2=1,2,3), and (A_j=A_{j-1}+A_{j-3}) for (j\ge3).

The counts of undirected Hamilton cycles using a specified step-1 edge or a specified step-2 edge are respectively
$$
A_{n-2}+2\quad\text{and}\quad 2A_{n-5}+n-2+(n\bmod 2).
$$
The total is their sum. Thus the step-2 marginal is always even, and the total and step-1 marginal are odd exactly when (n\bmod7\in\{0,1,2,4\}). In those residue classes the whole one-edge parity vector and the unmarked parity are identical to the displayed Hamilton cycle alone. This supplies another infinite family, now on a positive density of all graph orders; unlike the preceding arbitrary-step theorem, this statement is specifically for the square of a cycle.

## Direct gap classification

Use bits (a_i,b_i) for edges (i\!-!(i+1)), (i\!-!(i+2)), with indices taken modulo (n). Define (t_i=a_i+b_{i-1}+b_i), the number of selected edges whose short circular trace crosses the gap ((i,i+1)). At each vertex the degree equation gives
$$
t_{i-1}+t_i=2+2b_{i-1},\qquad 2a_i+t_{i-1}+t_{i+1}=4.
$$
In particular all gaps have the same parity.

* In the odd case all (t_i\in\{1,3\}). A pair of consecutive 3's would force a blue bit to be 2, and 3's separated by two would force a red bit to be negative. Conversely any cyclic set (I) of gaps at distance at least three gives the Hamilton cycle obtained by swapping adjacent vertices (i,i+1) of the reference cyclic order for every (i\in I). The swaps are disjoint, their edge changes agree with the displayed equations, and those equations recover all red and blue bits uniquely.
* In the even case (t_i\in\{0,2\}). Two zero gaps disconnect the selected edges: any edge joining the intervening vertex arc to its exterior has a short trace crossing at least one of the two gaps. With no zero gaps the set consists exactly of step-2 edges, a Hamilton cycle iff (n) is odd. With exactly one zero at (j), delete the blue edges with indices (j-1,j) and take the red edges indexed (j-1,j+1), leaving all other blue edges. Unwrap the circle at that gap. The remaining step-2 edges form the two index-parity paths, and the two selected red endpoint edges join their ends into one Hamilton cycle.

## Marked counts

For the step-1 edge indexed 0, the odd case needs neither (-1) nor (1) in (I). Splitting on whether 0 is chosen yields (A_{n-5}+A_{n-3}=A_{n-2}). The even case contributes exactly the two single-zero choices that select this red edge.

For step-2 edge indexed 0, the odd case needs exactly one of 0 and 1 in (I), contributing (2A_{n-5}). The even case contributes all but two single-zero choices, and the all-step-2 cycle when (n) is odd. Edge transitivity by color and the common length (n) imply the total is the sum of the two marginals. Modulo two the recurrence for (A_j) has the repeating list ((1,0,1,0,0,1,1)); shifting by two gives the stated residue classes for the red marginal.

The nontrivial cut minimum is six. With two red crossings the nontrivial shore is a circular interval and four distinct step-2 edges cross it. With four red crossings, zero step-2 crossings would require a union of the step-2 components. For odd order there is only one such component; for even order the only proper possibilities are the parity classes with red cut size (n\ge6). Thus no smaller nontrivial cut is possible. An adjacent pair has cut six.

## Verification and prior results

Interactive Gemini Neon XHigh independently proposed the period-seven cycle-square construction and the gap classification. The displayed local equations, the reconstruction and the exact mark cases were independently derived and checked. Literal path search and separate gap generation compare all 3,216 Hamilton edge sets through order 18 and 322 literal edge marginals. The exact formulas were also compared to an independent degree/connectivity frontier calculation through order 40 and to the published total-count recurrence through 256. Lean checks the local identities and the recurrence arithmetic, with the seven-term period checked without axioms. The graph classification and counting interpretation remain written proofs.

[Golin and Leung, *Unhooking Circulant Graphs*, §3](https://www.cse.ust.hk/~golin/pubs/golin_WG_04_new.pdf), already give a recurrence for the unmarked cycle-square count, by a transfer formulation partitioned by three seam edges. The unmarked counts are not a novelty claim. The purpose here is the short classification, marked formulas, and explicit parity scope. The full Sheehan conjecture remains open.
