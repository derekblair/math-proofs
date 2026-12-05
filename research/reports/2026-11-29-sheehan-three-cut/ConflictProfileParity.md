# Matching-conflict profile inversion for spanning paths and Hamilton cycles

Let G be any finite simple even-order graph all of whose degrees are even. Fix an arbitrary matching S, possibly mixed between a planted Hamilton cycle and its complement. For a spanning path P define its conflict profile K_S(P) as the set of matching edges in S that either lie on P or are incident to either endpoint of P. For a Hamilton cycle C its profile is C∩S.

Then, for **every** R⊆S, the following exact parities hold:

$$
\sum_{P:K_S(P)=R} i(P)
=
\sum_{C:C\cap S=R} i(C)
\quad\text{over }\mathbb F_2,
$$

where i is the full edge-incidence vector. In addition, the number of paths on the left is even, and for every fixed vertex the number of those paths having that vertex as an endpoint is even.

## Proof

For A⊆S, a spanning path lies in G−A and has both ends even there precisely when its conflict profile is disjoint from A: since A is a matching, degrees at its covered vertices become odd while all other vertices stay even. A cycle survives precisely when its profile is disjoint from A. The even-order single-mark theorem in MultiMarkPacketParity.md gives equality of the marked sums for every A. Its zero-mark specialization gives even parity of the path count. For a prescribed vertex v, the endpoint-count parity is also even: it is zero if v is covered by A; otherwise use the Cameron–Thomassen one-hub parity theorem, marking the hub edge to v.

Möbius inversion recovers each exact profile separately. Indeed for each R sum the identities with A=S\B over all B⊆R. A configuration of profile K occurs as many times as there are intermediate subsets K⊆B⊆R; this coefficient is zero if K is not contained in R, and otherwise is 2^{|R\K|}, which is odd exactly when K=R. The same inversion applies to all three assertions.

## Consequences, and where the direct argument stops

Suppose S is perfect. Any profile-R spanning path has both endpoints in V(R).

- No path has profile zero. Hence the parity of cycles disjoint from S through each marked edge is zero.
- If R={r}, a path of that profile must have exactly the two endpoints of r as its own endpoints, and cannot use r when n≥3. Therefore applying the profile identity at mark r proves that the number of Hamilton cycles meeting S in exactly the prescribed single edge r is even.
- There is **no** analogous unconditional evenness claim for two prescribed edges, even in simple quartic graphs. The octahedral graph on vertices 0..5 with cyclic red edges and blue triangles {0,2,4},{1,3,5} has perfect matching S={01,23,45}. Exactly one spanning cycle has profile {01,23}: 0,1,5,3,2,4,0. Lean independently checks quartic degrees and the entire 120-permutation anchored cycle enumeration. This is not a uniquely Hamiltonian graph.

For a hypothetical uniquely Hamiltonian quartic with cycle H, take R=S∩H. The full marked profile sum must be i(H). Thus R cannot be empty or a singleton when S is perfect, recovering the known obstruction from a blue perfect matching or one with just one red edge. The latter, in a complementary 2-factor description, covers the case of exactly two odd chord components with a connecting red edge; it is not a new resolution of that case.

There is a further conditional structural obstruction for any such S (not necessarily perfect). Let U be the unmatched vertices of S together with V(R). Consider the graph on U whose edge x,y has coefficient equal to the parity of profile-R spanning paths with endpoints x,y. By the endpoint assertion every vertex has even degree in this parity graph. On the actual edges of G inside U the coefficient must be exactly the red-cycle indicator: a spanning path with adjacent ends closes a Hamilton cycle, and under uniqueness the only possibilities are H minus its closing edge. Conversely a red edge inside U yields such a path with profile R, since its endpoints conflict only with matching edges already in R.

Consequently, if a cut of U has an odd number of red-cycle edges across it but a structural argument forbids all profile-R spanning paths with nonadjacent endpoints crossing that cut, uniqueness is impossible. This gives a target for nonlocal path-exclusion arguments. In particular when S is perfect with |R|=2, if a vertex in V(R) is adjacent to all three other exposed vertices and has exactly one red neighbor there, its prescribed degree is already odd and cannot be repaired by nonclosing paths. This is only a sufficient condition, not a global proof.

The full profile identity is a reparameterization of the single-mark deletion identities, not independent axiomatic information. The local packet result explains why inversion alone cannot be counted as a resolution. The next need is a structural constraint on compatible nonclosing paths beyond these automatically valid parities.

## Verification

- ConflictProfileArithmetic.lean: kernel-only finite choice-product inversion lemma, octahedral quartic degrees, exact listing of cycles with the two-edge profile. Axioms at most propext and Quot.sound, no sorry or native reduction. The graph and set inversion proofs are written, not fully formalized.
- matching-profile-replay.cjs: 24 simple even-degree graph fixtures, including quartic graphs and cycles, all 8,630 matchings and 84,320 exact profiles. Compares 1,637,936 marked-coordinate parities, 825,350 endpoint checks, 9,984,186 path terms and 1,624 singleton perfect-matching profiles. There are 1,324 two-edge profiles with odd cycle parity, disproving an overstrong generalization.

Known single-mark parity credited to [Cameron–Thomassen](https://www.sciencedirect.com/science/article/pii/S009589561930125X), and prior [Thomason](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). No priority claim or full Sheehan result.
