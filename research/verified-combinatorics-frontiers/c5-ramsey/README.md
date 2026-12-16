# An all-color upper bound for the five-cycle Ramsey number

For K>=1, the usual diagonal multicolor Ramsey number satisfies
    R_K(C5) <= 5 sqrt((54/5)^(K-1) K!).
The exact Lean statement for a complete coloring with no
monochromatic C5 is FiveCycleBound.multicolor_five_cycle_upper.
Writing k=K-1 and n for the number of vertices, it proves
    5^k (n+1)^2 <= 25 54^k (k+1)!.
The coloring maps ordered pairs symmetrically to K colors; diagonal
values never produce graph edges. The cycle condition uses actual
Mathlib length-five IsCycle walks, not induced cycles. Apply the
inequality to the largest avoiding complete graph (ordinary finite
Ramsey theory), where n+1 is R_K(C5).

The central graph statements are C5Radius.c5free_finite_global and
C5Radius.c5free_finite_sharp_six. They use Mathlib's independence
number and count undirected edges exactly once. The only graph
hypothesis is that no length-five cycle exists. The latter
e<=6 alpha^2 constant is attained by K4. The sharper large-alpha
coefficient, 27/5, is not asserted optimal.

Li's previous scale uses 18 rather than 54/5 under the square root;
see the comparison in the introduction to Lin and Chen,
https://arxiv.org/html/1506.04348 . The new bound gives an exponentially
smaller estimate as K increases, not necessarily a smaller number for
each small K. Compare also Axenovich et al., arXiv:2510.17981, a general
odd-cycle result. This does not resolve the ratio in Erdős #554.
No works were published or submitted outside this proof packet.

Replay in this Lean 4.27 / pinned Mathlib environment:
    bash replay.sh
The replay exhaustively checks the stated sample on all labelled
C5-free graphs of orders one through six, then cold compiles all Lean
source modules and prints theorem axiom audits. The finite
exhaustive Python check is only a control. No large graph assumptions
or finite experiments are used by the universal Lean proof.
