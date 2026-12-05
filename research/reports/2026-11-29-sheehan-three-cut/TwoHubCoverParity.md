# Two-hub spanning-cover parity and a symmetric three-port tensor

Let X be any finite simple graph of even order n≥4, and U its even-degree vertices. The number of ports |U| is even. Every path below is unoriented with distinct endpoints in U; a spanning two-path cover means two vertex-disjoint paths, each of at least one edge, covering every vertex of X.

Define these parities:
- P_ij: spanning paths with endpoints i,j.
- p_i(e): spanning paths with one endpoint i and the other in U, containing a particular marked original edge e.
- C_ij: spanning two-path covers in which i,j are endpoints of *different* paths; C_ij(e) counts only covers containing e.
- T_ij|l: spanning two-path covers in which i,j are endpoints of the same path and l is an endpoint of the other, its fourth endpoint arbitrary in U.

All indices below are distinct unless otherwise indicated. Then:

1. **Unmarked pair reciprocity:** C_ij = P_ij mod 2.
2. **Marked cut matrix:** C_ij(e) = p_i(e)+p_j(e) mod 2. Thus the entire marked different-path parity matrix (with zero diagonal) has F₂ rank at most two and satisfies the triangle cut relations.
3. **Symmetric three-port tensor:** T_ij|l + P_ij is independent of which pair is chosen from the same triple {i,j,l}.
4. For fixed i,j the sum over all other l of that symmetric tensor is zero: each two-path cover in T_ij|l is counted twice and |U|−2 is even.

These hold with no assumption on the odd-degree vertices beyond their parity and no assumptions on uniqueness or regularity.

## Two-hub proof

Partition U=A∪B. Add two new vertices x,y, join x to each A port and y to each B port. If |A| is even, also add xy; if |A| is odd, do not add xy. Every vertex of this auxiliary graph has odd degree. Apply Thomason's parity theorem to a single marked edge.

With xy present, Hamilton cycles using xy correspond bijectively to spanning paths crossing A,B (with one endpoint in each). Cycles not using xy correspond to spanning two-path covers with both paths crossing A,B. With xy absent only the second type occurs. Connectivity enforces the cross pairing, since a path with both endpoints attached to the same hub would form a separate cycle.

With an original marked edge e, let C(A;e) count crossing two-path covers containing e and P(A;e) count crossing spanning paths containing e. Thomason gives

$$
C(A;e)\equiv [|A|\text{ is even}]P(A;e).
$$

Take A={i,j}. Each crossing cover must contain i,j as endpoints of different paths, and the path count crossing A is p_i(e)+p_j(e) modulo two. This proves the marked identity and the cut matrix. It also explains why one cannot replace a marked-edge hypothesis with an unmarked Hamilton-cycle parity hypothesis: a graph of all odd degrees need not have an even *total* number of spanning cycles.

Instead, mark the new attachment xi, for i∈A. The same parity yields the attachment-port identity

$$
C(A;i)\equiv [|A|\text{ is even}]P(A;i),
$$

where the cover crosses in both paths and uses i as endpoint, and the single crossing path has endpoint i. Again take A={i,j}; then C(A;i)=C_ij and P(A;i)=p_i−P_ij, where p_i counts *all* spanning paths from i ending in U. To see p_i is even, add a single hub attached to all of U, and mark its edge to i. All old vertices are odd and the hub is the only even vertex; the Cameron–Thomassen fixed-edge parity theorem counts cycles containing every old vertex. Such a cycle containing the marked hub edge must use the hub and is exactly a spanning path of X with endpoint i and other endpoint in U. Thus p_i is even and C_ij=P_ij.

For A={i,j,l} use the attachment xi again. Now |A| is odd so C(A;i)=0 mod 2. Inspect each two-path cover having endpoint i:
- If neither j nor l is i's mate, the cover contributes to C_ij+C_il precisely with odd multiplicity when exactly one of j,l is an endpoint of the other path, exactly the C(A;i) condition.
- If j is i's mate and l is on the other path, it contributes to C_il and T_ij|l, but not C(A;i). The corresponding case for l is symmetric.
- All other configurations contribute zero on both sides modulo two.

Therefore C_ij+C_il=C(A;i)+T_ij|l+T_il|j modulo two. By pair reciprocity and C(A;i)=0 this gives T_ij|l+P_ij=T_il|j+P_il. Applying the same argument anchored at j proves full symmetry. The fixed-pair zero-sum claim follows by counting the other path's two endpoints.

## Relevance to the full degree-four target

Let G be a hypothetical even-order uniquely Hamiltonian quartic with red cycle H. Delete **any** matching D and choose X=G−D. Then U comprises the exposed vertices of D. If i,j∈U are adjacent in X, the closing correspondence identifies P_ij with the parity of cycles through ij in X. Under uniqueness it is exactly the indicator that ij is red and D avoids H. Hence the same indicator is the parity of spanning two-path covers separating i,j as endpoints. Similarly the marked cover matrix has the cut structure for every original mark e and every D. The symmetric three-port tensor relates covers joining different red/blue pairs even when the one-path endpoints are not adjacent.

These are constraints on nonlocal spanning configurations (rather than just local edge deletion coefficients). No general contradiction or resolution of Sheehan is claimed. In particular the red cycle alone can supply many of the required two-path covers, so these relations still need a nonlocal argument controlling covers that use chord edges.

## Exact verification

TwoHubParityArithmetic.lean checks the nine possible relative endpoint states in the three-port split, parity transport, the triangle cut law, binary crossing expansion, and the port equality, using Lean kernel only (no sorry/native; one axiom-free, others propext and/or Quot.sound). The graph correspondence and external parity theorem are written, not fully formalized.

two-hub-cover-replay.cjs independently enumerates literal paths and disjoint covers in 1,354 even-order graphs, 5,692 spanning paths, 2,382 two-path covers, 5,088 pair checks, 40,410 edge-marked checks, 3,480 triple checks (562 nonzero symmetric tensor entries), and all 15,838 port partitions. A simple all-even cycle already rules out the erroneous strengthening that all unmarked C_ij vanish.

The classical inputs are [Thomason 1978](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) and [Cameron–Thomassen 2020](https://www.sciencedirect.com/science/article/pii/S009589561930125X); their results are not new claims. Indexed literature search checked related parity and path cover terms on Dec. 5; actual Google results were inaccessible, so no priority assertion or claim of prior-art completeness is made.
