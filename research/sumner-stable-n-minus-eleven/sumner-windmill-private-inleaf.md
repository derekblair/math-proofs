# A windmill with one incoming private leaf

Let \(r\ge3\) and \(s_1,\dots,s_r\ge1\), and put \(S=\sum_i s_i\). The tree has centers \(c_1,\dots,c_r\) pointing to a common sink \(p\), \(s_i\) private out-leaves at \(c_i\), and one additional private in-leaf \(z\to c_1\) at a specified center. Its order is \(n=S+r+2\). The dual statement follows by reversal.

**Theorem.** This tree is \((2n-3)\)-unavoidable when \(r\) is even, and \((2n-2)\)-unavoidable when \(r\) is odd.

Put \(D=S+\lfloor(r+1)/2\rfloor+1\) and \(N=2D+r-1\). This is \(2n-3\) in the even case and \(2n-2\) in the odd case. For a tournament of order \(N\), let \(H\) consist of the vertices of outdegree at least \(D\), let \(X\) be its complement, and write \(h=|H|\) and \(m=|X|\). Internal averaging gives \(m\le2D-1\) and hence \(h\ge r\).

If \(h=r\), then \(m=2D-1\). Every vertex of \(X\) has total and internal outdegree exactly \(D-1\), so all high vertices point to \(X\). Choose an arc \(z\to c_1\) inside \(H\) and use all of \(H\setminus\{z\}\) as \(r-1\) centers. Choose an arc \(c'\to p\) inside the regular tournament on \(X\) and use \(c'\) as the last center. It has outdegree \(D-1\), and the others have at least \(D\).

If \(h>r\) and \(m>0\), the number of arcs from \(H\) to \(X\) is at least
\[
 hm-m(D-1)+\binom m2=m(h+r)/2>rm.
\]
Some \(p\in X\) therefore has at least \(r+1\) predecessors in \(H\). Choose \(r+1\) of them, use any ordered arc \(z\to c_1\) among them, and use the other \(r-1\) vertices as the remaining centers. If \(m=0\), an indegree-averaging argument gives a \(p\) with at least \(r+1\) high predecessors, since \((N-1)/2\ge r+1\). Perform the same selection.

In all cases the chosen vertices are distinct, the core arcs hold, and the total outdegree of any \(k\) chosen centers is at least \(kD-1\). For each center let its private out-leaf pool be its out-neighbors excluding all other centers, \(p\), and \(z\). If \(k\) centers have total demand \(b\) and their union of pools contains at most \(b-1\) vertices, their outdegree sum is at most
\[
 k(b-1)+\binom k2+k(r-k)+2k
 = k(b+r-(k-1)/2).
\]
Set \(\epsilon=D-S-(r+1)/2\ge1/2\). The lower bound \(kD-1\) exceeds the last expression by at least \(k(1+r-k)/2-1\), since the omitted demands contribute \(S-b\ge r-k\). This is at least \(r/2-1>0\). Hall's theorem applies to all private out-leaf copies.

The order-21 literal residue of the \(n-11\) Sumner computation is the reversal of this tree with \(r=4\) and \((s_1,s_2,s_3,s_4)=(9,2,2,2)\). Its host order is 39. Increasing the designated center's outgoing private leaves preserves the shape, so this independent proof also applies along the full larger-order insertion family. The arithmetic is an adaptation of the [sink-tail windmill argument](https://github.com/derekblair/math-proofs/blob/9eb3c11294583b8e213e8186358bd165584cec68/research/sumner-heterogeneous-windmills/PROOF.md).
