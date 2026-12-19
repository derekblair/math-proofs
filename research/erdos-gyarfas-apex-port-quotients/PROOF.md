# Bipartite-apex surgery in minimum Erdős–Gyárfás counterexamples

The all-port collapse forces a simple dyadic path in the bipartite graph after removing the apex, with no other apex neighbor internally. The one-side result forces such a path on a specified color side when the opposite side has at most two degree-two vertices. Balanced four-port apexes satisfy a second, simultaneous disjoint-path condition. For the nonadjacent degree-five two-shore case, a heavy shore additionally forces a path one edge shorter than a power of two, with the third apex neighbor excluded. See the two proof notes for the exact quantifiers.

These are analytic structural restrictions, not Lean results. A connected high-girth completion shows that the balanced four-port certificates alone cannot force any finite dyadic prefix. The conjecture remains open. The scope differs from the edge terminal constraint in [Ducoffe–Dumitru, Lemma 2.1](https://arxiv.org/abs/2609.28594); no historical priority claim.

The Python standard-library replay checks the cycle-to-path lift, degree accounting, one-side monochromatic repair and mixed pairing on literal small bipartite graphs. It runs all bipartite input graphs on fixed 3+4 sides (4+4 for mixed pairings), and adds larger exact fixtures. It does not exhaust possible minimum counterexamples and is not used in the analytic proof. Run bash REPLAY.sh.
