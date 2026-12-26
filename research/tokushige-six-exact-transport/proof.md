# Exact sixth-tail contraction by first-five projected column type

Subtract row 1 columnwise from every relative label and corresponding mark; all hues are unchanged. In a class with identical first-five relative type, let p be the counts of mark colors, q the counts of sixth-row labels, and r the proposed sixth hue histogram. All first-five histograms depend only on p and the type. Write z_ij for the number of positions in the class assigned mark i having sixth label j. Then z has row sums p, column sums q and cyclic diagonals r_h for i−j=h mod 3.

Require nonnegative integer inputs of equal total and hue moment sum_i i*p_i − sum_j j*q_j − sum_h h*r_h = 0 mod 3. With indices 0,1,2 set
3A = p0-p2+q0-q1+r0-r1
3B = p0-p2+q0+2q1-2r0-r1
3C = p0+2p2-2q0-q1+r0+2r1
3D = -p0-2p2+2q0+q1-r0+r1
3E = -p0+p2-q0+q1+2r0+r1
3F = 2p0+3p1+p2-q0-2q1-r0-2r1.
Reducing modulo 3 and using equal totals, 3A is congruent to the negative hue moment, and each remaining numerator is congruent to 3A or −3A. The moment condition is also necessary directly by summing the pointwise hue relation. Set u=z21 and v=z22. Substitution in the first two column/diagonal sums and the three row sums gives exactly:
[A+u       B+v       C-u-v]
[D+v       E-u-v     F+u  ]
[p2-u-v    u         v    ].
Conversely direct substitution verifies the seven constraints; the last column and diagonal follow from common totals. This table is feasible iff
max(0,-A,-F) + max(0,-B,-D) <= min(C,E,p2),
by taking u and v to be the two lower bounds. The witness is literal: for each sixth input label j distribute z_ij marks of color i among its original occurrences.

For fixed p list all attainable r in O(m²) time per class; allowing all p costs O(m⁴). A DP or exact constraint model can combine class transitions with the five earlier hue constraints on p and two independent aggregate sixth counts. For fixed p choices, project only the exact two-dimensional sumset, in its fixed total-moment coset; store predecessors to restore positional witnesses. This is not a universal feasibility proof, nor does it assert a common first-five witness extends. If all classes are singleton, it buys no reduction of the number of choices. No convex relaxation is assumed. Small exact controls enumerate every nonnegative 3-by-3 table and every candidate (p,q,r) at each common total 0..8 (173,613 marginal triples), and directly check reconstructed margins. Additional finite Minkowski-hole testing was only a scout and yields no general claim.
