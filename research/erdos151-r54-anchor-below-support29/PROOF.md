# Recovering the ambient link bound below support 29

Let \(G\) be \(K_4\)-free of order 62, of maximum degree at most 12, and suppose it has no 13-set containing neither a triangle nor an ambient-lone edge. Let \(F\) be an edge-minimal triangle-Ramsey subgraph with active support \(S\), where \(s=|S|\). Use the inherited minimum active \(F\)-degree eight and minimum \(F\)-edge codegree two. Write \(A=\sum_{v\in S}(d_F(v)-8)\). This is even.

For \(s=28\), the full ambient nonisolated link at every vertex has independence number and maximum degree at most four. Also a degree-at-most-eleven anchor cannot have four independent nonlone neighbors. Both were available at support 29 with the bare mark-count bound; at support 28 the old bound has one mark too few. The charge below supplies the missing information. For \(s=27\) the same conclusions hold when \(A\ge4\), and the table below gives further sufficient conditions.

## Refined one-anchor cut

Take an anchor \(b\) and an independent subset \(J\) of its nonlone neighbors. Delete \(D=\{b\}\cup(N_G(b)\setminus J)\). Suppose \(|D|\le8\). Pad to an eight-vertex deletion using only inactive vertices outside \(J\), which is possible here since \(s\le30\), \(|J|\le12\), and there are 62 vertices. Let \(p=|D\cap S|\), and let \(k=s-p\) be the number of active marks retained in the 54-vertex residual \(Q\); padding does not change \(p\). A free 12-set in \(Q\) extends by \(b\).

Use the inherited [\(R54\) noncolorable residual branch and the edge-coloring penalty table](../erdos151-one-anchor-support33-34/PROOF.md). If \(Q\) remains without a free 12-set, its good red/blue edge coloring can be augmented by adding the ambient-lone edges to each color. For a mark \(v\), let \(h(v)=15-d_Q(v)-l_Q(v)\), where \(l_Q\) is its number of retained ambient-lone incidences. Then \(h\ge0\) and write \(H=\sum h\). Each mark has at most four ambient-lone incidences, since it has at least eight edges of \(F\) and the degree cap is twelve. If \(E\) is the sum of the augmented edge counts, the upper bound is \(2E\le1188-7k-H\). The pointwise minimum pair penalties at \(h=0,\ldots,7\) are \(27,36,48,60,73,86,103,120\); values outside this range already contradict the color minimum-degree bound. In particular each penalty is at least \(27+9h+3\,1_{h\ge2}\). The upper bound on their total is \(32E-16092\).

The sum of retained \(F\)-degree excesses and the number of \(F\)-edges crossing from \(D\cap S\) to \(S\setminus D\) give
\[
H\ge 8p-k+A-2e(F[D]).
\]
Indeed, if a retained mark loses \(x\) incident \(F\)-edges, then \(d_Q+l_Q\le 2d_G-d_F-x\le24-d_F-x\). Summing \(h\ge d_F-9+x\) and using the exact cut-edge count gives the inequality.

If \(b\in S\), the \(p-1\) erased active neighbors induce a triangle-free graph, so Mantel gives \(e(F[D])\le p-1+\lfloor(p-1)^2/4\rfloor\). Moreover at least \(9-p\) of \(b\)'s \(F\)-neighbors survive as protected active wings. Each loses \(b\) and all its at least two common \(F\)-neighbors with \(b\), since \(J\) is independent, so \(h\ge2\) there. If \(b\notin S\), \(p\le7\) and \(e(F[D])\le\lfloor p^2/4\rfloor\) by the same triangle-free link. No protected mark is needed in that case.

## Exact scalar consequences

For active and inactive \(b\) respectively put \(j=9-p\) and \(j=0\), and let \(M\) be the appropriate upper bound on \(e(F[D])\). Using \(H_0=\max(0,2j,8p-k+A-2M)\), the following strict inequality rules out the residual:
\[
27k+9H_0+3j >
32\left\lfloor (1188-7k-H_0)/2\right\rfloor-16092 .
\]
All larger \(H\) or \(A\) only strengthen it. The supplied constant-time integer replay checks every permitted \(p\) and gives the sufficient even surpluses below (they are thresholds for this calculation, not necessarily optimal).

| Support \(s\) | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28–30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sufficient \(A\) | 32 | 28 | 24 | 18 | 14 | 10 | 4 | 0 |

For example, at support 28 only \(p=8\) misses the old 21-mark shortcut. The new lower bound there is \(H\ge6+A\), already enough. At support 27 and \(A=4\) the tight \(p=8\) row has \(k=19,H_0=11\); it needs the protected-wing bonus \(3j=3\), since without the bonus the two scalar sides are equal.

Five independent nonlone neighbors give \(|D|\le8\) at any anchor. Four independent nonlone neighbors also do so when the anchor degree is at most eleven. For the support and surplus ranges in the table neither can occur. The nonisolated part of an ambient link therefore has independence at most four, and its maximum degree is at most four because it is triangle-free. This establishes the input to a fresh support-28 atlas; it does not close support 28, order 62, or Erdős #151. It is a written argument with exact scalar replay, not a Lean proof.

Replay: node anchor54.js. Its tabulated penalties are recomputed from the cited primary degree-edge rows and all integer comparisons are exact.
