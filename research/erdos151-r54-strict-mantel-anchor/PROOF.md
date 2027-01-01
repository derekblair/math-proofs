# Refine all R54 active-anchor Mantel caps by one

Under the order-62 maximum-degree-12 no-free-13 setup, let F be a
selected edge-minimal triangle-Ramsey core of support s∈[21,30]
and even degree surplus A above eight. This refines the sufficient
surpluses for the ambient-link reduction in the prior
[R54 anchor cut](../erdos151-r54-anchor-below-support29/PROOF.md).
It does not rule out any of these support sizes by itself.

Choose an independent nonlone wing set J at an active center b,
with |{b}∪(N_G(b)−J)|≤8. Let p be the erased active count after
padding to size eight with inactive vertices outside J. The p−1
erased actives other than b are its erased active neighbors U.
If p≤2, F's link at b is bipartite: its only possible link edges
go from a single erased F-neighbor to kept F-wings, which are
independent. An empty or star link permits every precoloring to
extend by assigning opposite spoke colors to its two parts.
Thus p≤2 is impossible by minimality.

For p≥3 the old cap M=(p−1)+floor((p−1)^2/4) is strict. Equality
would force every erased spoke to be in F and the triangle-free
F[U] to be a Mantel-equality complete balanced bipartite graph.
Each retained F-wing touches at most one of its two parts (else
a cross edge and b give an ambient K4). Since the retained wings
are independent, the whole F-link at b is bipartite. This again
extends any precoloring. Hence use e(F[D])≤M−1 at every active
anchor. Inactive anchors keep their prior cap floor(p^2/4).

The R54 arithmetic is otherwise unchanged: k=s−p, j=9−p at an
active anchor and zero at an inactive one, and
H0=max(0,2j,8p−k+A−2 cap). The residual contradiction is
`27k+9H0+3j > 32 floor((1188−7k−H0)/2)−16092`.
Check each admissible p and both anchor types. The resulting
sufficient even surpluses are:

| Support | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28–30 |
|---|---|---|---|---|---|---|---|---|
| Prior calculation | 32 | 28 | 24 | 18 | 14 | 10 | 4 | 0 |
| Strict Mantel cap | 30 | 26 | 22 | 16 | 12 | 8 | 2 | 0 |

For support 27, a [separate sharper argument](../erdos151-support27-anchor-recovery/PROOF.md)
also handles the zero-surplus endpoint, and is not needed for the
displayed uniform table. The sufficient thresholds show that the
nonisolated links have independence and maximum degree at most four
and that no degree-at-most-eleven center has four independent
nonlone wings. Every such putative wing cut costs at most eight and
would extend a free twelve by the anchor. No Lean result.

Run `bash replay.sh` to regenerate the exact integer table.
