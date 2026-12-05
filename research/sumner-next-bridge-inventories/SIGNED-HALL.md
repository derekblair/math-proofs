# A signed leaf-extension capacity lemma for regular hosts

Let T be regular on 2m+1 vertices. Fix p and write S=N⁻(p), X=N⁺(p), each of size m. For s∈S exact degree bookkeeping gives
```
out_X(s) = in_S(s),     in_X(s) = out_S(s)+1.
```
For the first equality, the global outdegree m is the sum of outgoing degree in S and X plus one for s→p, while its two degrees inside S sum to m−1. For the second, its global indegree m has no contribution from p.

Let B′ be a rooted oriented tree that is m-unavoidable, and let B be obtained from it by appending t leaves, all different from its fixed root, each attached to a vertex of B′. For an outgoing added leaf at u put its capacity α=indegree_{B′}(u); for an incoming added leaf put α=outdegree_{B′}(u)+1. If their sorted capacities satisfy α_i≥i for all i=1,…,t, then any embedding of B′ into S can be extended using distinct new leaf images in X: the exact degree identities guarantee that at least α_i appropriate X vertices are available before accounting for choices, so the i-th job has one after at most i−1 earlier choices. The root has remained in S and thus dominates p.

Consequently the tree consisting of p, incoming branch B attached via its fixed root and a additional inward plus b additional outward singleton leaves also embeds, as long as |B′|+a≤m and t+b≤m. Choose the a additional in-leaves in unused S and the b out-leaves in unused X. There is no extra dependence on the root's attainable image or on unknown central median patterns. Without the inequalities this lower-capacity test need not succeed and it is not a counterexample condition.

For the n26 lone B14 shape on host49, m=24. Delete two nonroot leaves to leave B′ of order12, so its verified universal bound ≤23 is sufficient. The test requires the two signed capacities to be at least 1 and 2 once sorted; then it handles every regular49 host. That does not cover every oriented B14, and irregular hosts require separate arguments. The pure/mixed star companion-leaf lemmas handle genuine failures of a universal 24-seat branch shortcut without assuming regularity of the whole host.
