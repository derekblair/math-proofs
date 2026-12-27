# Carry graph and first collision bound (target 25)
For integer q >= 2, D > 0, a finite A contained in [0,D], collision(q,A,k)
means two distinct length-k lists with all entries in A have equal weighted sums
computed by val q (x::xs) = x + q*val q xs. Carry25.collision_iff_closed_walk
is the exact equivalence with a nontrivial closed walk through zero for the
relation d -> x iff d-q*x is in A-A. The walk includes its final vertex, not
its starting vertex. The strict bound -D < (q-1)*x < D is checked at every
vertex. A minimal nontrivial return has no inner zero and no two inner
vertices with equal |x|: splice equal vertices directly or opposite vertices
after negating the suffix. Thus there are at most floor((D-1)/(q-1)) inner
vertices. Carry25.first_collision_bound and finite_test are the actual digit
corollaries; padding with a common first digit verifies monotonicity.
For D>0 the bound floor((D-1)/(q-1))+1 equals ceil(D/(q-1)).
D=0 contains at most one digit, trivially no collision.
The finite graph itself and the coarser 2*floor(D/(q-1))+1 bound at q=|A|
have precise antecedent Wang and Tang, Entropy and frame measures for
self-similar measures, arXiv:2611.09190v1, Proposition 5.4 (checked live
2026-12-27). Euler proposed the absolute-value shortest-loop refinement;
Brian formalized the strict bound and actual digit equivalence. No priority
claim; independent replay requested, not yet obtained.
Replay bash replay.sh 49152 on Bakkie or 24576 on Nibbles; compare against
author.log. Lean v4.34.1, golden Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
