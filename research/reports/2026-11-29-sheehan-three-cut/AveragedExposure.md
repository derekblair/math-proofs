# Averaging all odd-cycle exposure choices in the marked-path parity system

Let G be a simple even-order quartic graph containing a specified Hamilton cycle H. The complementary 2-factor B consists of even and odd cycles, with an even number of odd cycles. Fix one alternating perfect matching on each even cycle (if any). On each odd cycle O choose a maximum matching, which is uniquely determined by its one exposed vertex. Let D range over all unions of those choices and the fixed even-cycle deletions. There are an odd number of such D, since each odd cycle offers |O| choices.

For each D, the marked path parity in G−D with both endpoints exposed by D is the marked Hamilton-cycle parity surviving in G−D. This is the single-mark specialization proved in MultiMarkPacketParity.md. Sum over all D modulo two. The result admits an explicit factorization over the odd cycles, with no enumeration of the possible D needed in the formula.

For any spanning path P (or Hamilton cycle C), use its occupied edge set W. Discard the term if W meets a fixed even-cycle deletion. In the path case both endpoints must belong to distinct odd cycles, since just one vertex is exposed in each. For every odd cycle O let S be the endpoints required in O (one prescribed vertex for an endpoint-bearing cycle, empty for other cycles and every cycle term). Compute a local integer w_O:

- If S has size more than one, w_O=0.
- If W uses no edge of O, w_O=|O| for S empty and 1 for S singleton.
- Otherwise delete from O the edges occupied by W. The remaining graph is a union of vertex-disjoint paths including isolated vertices. A near-perfect matching avoiding W exists iff exactly one component is odd. Every even component has a unique perfect matching. In the unique odd component, of length ℓ vertices, the allowed exposed vertices are exactly its positions 0,2,...,ℓ−1 in either path orientation. Hence w_O=(ℓ+1)/2 for S empty, and w_O is the indicator that the prescribed vertex lies at an eligible position for S singleton. In particular the unprescribed contribution is odd iff ℓ≡1 mod 4.

These statements follow by forced matchings from path endpoints: a path with an even number of vertices has a unique perfect matching, and removing the exposed vertex of an odd path leaves two even paths precisely at those positions. No independence assumption about the global spanning paths is made.

Write w(W,S) for the product of the local contributions after applying the fixed-even deletion and endpoint constraints. For a path, S means its two endpoints; for a spanning cycle S is empty. With i denoting the edge-incidence vector, the exact averaged relation over F₂ is

$$
\sum_{P} w(P,\operatorname{endpoints}(P))\,i(P)
=
\sum_{C} w(C,\varnothing)\,i(C).
$$

The paths and cycles on both sides are in the original graph. Indeed each one's coefficient is exactly the number of choices D compatible with its edge set and, for a path, with its prescribed exposed endpoints. Thus the displayed equation is the sum of the original marked parity equations.

If H were the unique Hamilton cycle of G, the right side would be exactly i(H): H uses none of B, so its coefficient is the product of the odd cycle lengths, an odd integer. This gives a path-only necessary identity with explicitly sharpened local mod-4 filters. It does not contradict uniqueness by itself. The same exposure weights also average the two-hub cover identities, as established below.

Verification: averaged-exposure-replay.cjs uses 48 simple quartic red-plus-blue fixtures spanning eight odd/even cycle profiles. Enumerates 161,326 spanning paths, 5,093 cycles, and 1,260 actual deletion matchings; all 242,992 local factor counts and 5,007,067 literal matching tests agree. The averaged parity vectors agree in all cases. odd-cycle-exposure-local-replay.cjs separately checks every banned-edge mask in odd cycles of length 3..15 (43,688 masks and 626,232 prescribed-exposure counts). ExposureAverageArithmetic.lean kernel-checks the odd-component mod-4 criterion and the parity of a product of odd exposure counts. The graph reduction is written, not fully formalized. Classical parity results are credited in the accompanying reports; no priority or Sheehan resolution claim.

## Averaged two-cover and three-port identities

The weight formula extends without change to an arbitrary required port set S (zero or one vertex per odd cycle). For any fixed ports i,j from distinct odd cycles, restrict the matching sum to choices exposing both, an odd number of choices. Use the same per-cycle rule for the union of these fixed ports and the endpoints of the spanning configuration. Thus:

- Weighted P_ij equals weighted C_ij (two covers separating i,j). Both use their own endpoint sets as required ports, since i,j already belong to them.
- For a marked edge e, weighted C_ij(e) equals the parity sum of spanning paths containing e with exactly one endpoint i or j. On the right the required set is the path's endpoints united with {i,j}. Paths with both endpoints i,j cancel from the two endpoint-marginal terms.
- For three fixed ports i,j,l in distinct odd cycles, weighted T_ij|l plus weighted P_ij is symmetric in those three ports. The path term requires exposure of all three, even though its endpoints are only i,j. The cover term requires its four endpoints (including the three specified ones).

If G has unique cycle H and i,j are adjacent original vertices in different odd cycles, any of the conditioned deletion matchings avoids H; hence the weighted unmarked path and cover pair parity is exactly the red/blue indicator of ij. The result transfers the three-port constraints to explicit local modulo-two weights on spanning configurations of the full graph. It has not shown that those weighted configurations cannot coexist in a counterexample.

averaged-cover-replay.cjs independently enumerates disjoint path covers rather than averaging previously computed matrices. On 18 quartic fixtures it checks 23,236 spanning paths between different odd cycles, 22,086 candidate covers with four distinct odd-cycle endpoint groups (494 nonzero weighted covers), 498 pair comparisons, 10,860 marked comparisons, 648 three-port triples and 636,364 per-cycle exact agreement tests. The same local arithmetic and classical two-hub theorem apply; there is no new end-to-end Lean result.
