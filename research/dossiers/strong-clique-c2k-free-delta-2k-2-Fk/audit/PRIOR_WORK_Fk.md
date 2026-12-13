# F_k-specific prior-work search (2026-11-29 ~07:50 PST, web search only; not exhaustive)

Queries: strong clique number / strong chromatic index for graphs with no long cycle (C_{>=2k}-free, bounded circumference),
C_{2k}-free strong clique constructions and counterexamples at Delta = 2k-2, the Cames van Batenburg-Kang-Pirot conjecture.

Found (all already known to us):
- Cames van Batenburg-Kang-Pirot, arXiv:1903.06087 (Conjecture 7; Theorem 8). Theorem 8(iii): omega'_2(G) <= (2k-1)(Delta-1)+2 for
  {C_2k, C_2k+1, C_2k+2}-free G. F_k has no cycle of length >= 2k, so it is in that class; at Delta = 2k-2 the bound is
  4k^2-8k+5 >= 2k^2-2k-1 (difference 2k^2-6k+6 > 0). Consistent; F_k does not contradict any proved result we found.
- Cho-Choi-Kim-Park, arXiv:2003.10139 / JGT 2021: notes Conjecture 5 fails for k = 2 (C_5); proves (2k-1)Delta + (2k-1)^2 for
  k >= 3 (F_k is far below this). No construction at Delta = 2k-2 for k >= 3.
- Cranston's survey (EJC Dynamic Survey DS25, 2026 revision v2; arXiv:2210.05915): still states the conjecture with
  Delta >= max{4, 2k-2} and lists no counterexample.
- Bounded-circumference extremal theory (Erdos-Gallai, Kopylov; e.g. arXiv:2607.10779, arXiv:2207.12465): the extremal graphs
  H(n, 2k-1) = K_{k-1} join (independent set + one edge) have circumference <= 2k-1. F_k minus its pendant leaves is a subgraph
  of such a graph (A on the K_{k-1} side, W = the extra edge, X on the independent side), so the cycle bound for F_k is the
  classical Kopylov-type mechanism. We found no use of these graphs for strong cliques / strong edge-colouring.

Conclusion: no statement of F_k or of any counterexample at Delta = 2k-2 for k >= 3 was found. "To our knowledge new"; the
structural idea (Kopylov-type graph plus pendant leaves) is natural and may be known informally. No priority claim.
