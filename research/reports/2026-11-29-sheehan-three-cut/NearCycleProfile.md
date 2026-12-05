# Exact conflict profiles of all cycles and forced near-spanning cycles

The matching-profile transform extends beyond spanning paths. Let G be any finite simple graph with all degrees even (order need not be even) and S any matching. For each simple cycle C, not necessarily spanning, define

$$
L_S(C)=\{s\in S : s\in E(C)\ \text{or at least one endpoint of }s\text{ is outside }V(C)\}.
$$

Then for every R⊆S, the F₂ sum of the edge-incidence vectors of the cycles with L_S(C)=R is exactly the all-ones edge vector if R=S, and zero otherwise.

**Proof.** For A⊆S, the odd-degree vertices in G−A are exactly the endpoints of A. A cycle surviving in G−A contains every odd-degree vertex iff L_S(C) is disjoint from A. By the Cameron–Thomassen theorem, if A≠∅ the marked count of such cycles is even for every edge; an edge deleted by A also has count zero. When A=∅, the graph is Eulerian and the marked count of all cycles through any fixed edge is odd. Therefore the disjointness-transform coordinate vector is all ones exactly at A=∅, and is zero elsewhere. The same finite Möbius inversion as in ConflictProfileParity.md gives the asserted exact profiles. This argument uses the known theorem, and makes no novelty claim about it.

## Consequence under hypothetical uniqueness

Suppose G is a counterexample to Sheehan with unique spanning cycle H. Take R=S∩H with R properly contained in S. The spanning contribution to profile R is exactly i(H). Therefore the **nonspanning** cycles with L_S(C)=R must themselves sum to i(H) modulo two. In particular for every red marked edge there is an odd number of these near-spanning cycles containing it. Such cycles avoid all matching edges of S\R and include every vertex outside the unmatched vertices of S together with V(R).

For a perfect matching S with t=|R|, all omissions lie in at most 2t vertices. If we mark a red matching edge r∈R, its endpoints must be included, so the omissions lie among the other 2(t−1) exposed vertices. In fact on a matching edge r∈R the cycle either uses r or omits at least one of its endpoints: it cannot do neither and still have profile R.

When t=1 this directly recovers the impossibility (there is no permissible omitted vertex for a cycle marked at r). When t=2, write R={r,s}. There must be an odd number of nonspanning profile cycles containing r and omitting a nonempty subset of the two endpoints of s; also an odd number containing s and omitting some endpoint of r. The families are disjoint. These cycles have length n−1 or n−2. They need not be Hamiltonian, and no general patching argument is established.

A useful additional obstruction to a too-small near-cycle family follows from the vector identity. If there are exactly two nonspanning profile cycles C₁,C₂, their symmetric difference is H. No vertex can be omitted by both, and at every vertex present in both they share exactly one incident edge (because both have degree two there and the symmetric difference H has degree two). Thus the common edges form a matching of blue edges, covering every vertex that appears in both. Put D=S\R. At every covered vertex of D (which is included in both), the only blue edge surviving in G−D must be this shared edge, because the graph is quartic and exactly one blue incident edge was deleted. If any exposed vertex has two such retained blue edges to covered vertices this is impossible. In that case at least three nonspanning profile cycles are necessary. For example this obstruction applies when D is formed by maximum matchings on the blue odd cycles and the exposed vertices can be completed to S by red matching edges. It is a lower bound on the near-cycle family, not on the number of Hamilton cycles.

## Verification

all-cycle-profile-replay.cjs independently enumerates 5,158 simple cycles of all lengths in 24 Eulerian graphs of odd and even order, including quartic graphs, disjoint triangles and odd-order K5. For all 6,993 matchings and 67,754 exact profiles, 1,314,717 marked-coordinate identities agree with the prediction over 3,147,989 cycle terms. The finite choice-product inversion is kernel-checked in ConflictProfileArithmetic.lean; the graph proof and the near-cycle consequences above are written proofs. Classical input: [Cameron–Thomassen, Cycles containing all the odd-degree vertices](https://www.sciencedirect.com/science/article/pii/S009589561930125X). No priority or full Sheehan claim.
