# All-even-port incidence parity for the quartic residual

This extends the two-port proof to an arbitrary number of exposed vertices. No novelty or Sheehan resolution is claimed.

Let K be any simple graph of order n>=3, U its even-degree vertices, and P the undirected spanning paths with both endpoints in U, each counted once. Let C_e be the number of Hamilton cycles of K using e, P_e the number of paths in P using e, and T_u the number ending at u. Then for every original e and u in U,

    P_e ≡ [n even] C_e (mod 2),     T_u ≡ 0 (mod 2).

Add one new vertex z adjacent once to every even-degree vertex of K. The old vertices are exactly all odd in the augmented graph. Since the number of odd-degree vertices of K is even, deg(z) has the parity of n. The cycles through all old vertices using z correspond bijectively to P, and those avoiding z correspond to clean Hamilton cycles. The latter qualify for Cameron–Thomassen only when z itself is not odd. Mark e for the first identity and zu for the second; the augmentation always has at least one odd vertex. For even n, summing original-edge incidences proves |P| even, since a spanning path contributes n-1 and a Hamilton cycle n. In odd order one may not infer this last identity or retain the clean-cycle term.

Independent parity derivation for even n: close U by each perfect matching, using internally subdivided distinct virtual edges to allow already adjacent ports, and sum the marked Cameron–Thomassen identity over all matchings. For a cyclically joinable spanning system of d paths with given 2d distinct ports, the number of joining matchings on those ports is 2^(d-1)(d-1)!: fix start path and its orientation, order the others around the cycle and orient each. The remaining ports can be matched in an odd number of ways (including 1 when none remain). A clean cycle likewise contributes an odd number. Hence all d>=2 configurations cancel modulo two, leaving precisely the same clean-cycle and one-path terms. No path of length zero arises from deleting disjoint virtual edges in a simple cyclic tour through all originals.

## Consequence for the full even-order quartic target

Take any 4-regular Hamiltonian G of even order, delete any maximum matching D of the complementary 2-factor of the planted Hamilton cycle H, and put K=G-D. The exposed vertices U are any jointly selected one per odd chord cycle. **If G is uniquely Hamiltonian, then for every such D and every marked red edge, an odd number of spanning paths in K use that edge and have both endpoints exposed.** The endpoint-pair parity graph, putting an edge on U when its path count is odd, is Eulerian (all degrees even). Since each ordinary (cubic) vertex is internal in every such path, every retained off-H edge touching one is used by at least two of the paths: otherwise both of that vertex's H edges occur in all of P, contradicting their odd incidence. When all z-closures are absent for even one red mark, a genuine second H is forced; the certificate may choose both the maximum matching and the mark. This has no bound on the number of odd chord components. It is a necessary condition, not a proof that every G violates it, nor a solution of Left to Solve R2.

## Verification

Replay: `node all-even-port-replay.cjs`. 600 literal Hamiltonian-seeded fixtures orders 7 through 16, 19,918 endpoint pairs, 309,043 enumerated paths, 11,623 original-edge checks, 4,864 endpoint degree checks, plus 1,661 independently memoized path-count checks. Odd-order hub expansions are enumerated directly. `lean AllEvenHub.lean` checks three arithmetic implications in the kernel (propext and Quot.sound only); the graph identities are written proofs invoking [Cameron–Thomassen](https://doi.org/10.1016/j.jctb.2019.12.003). Their theorem and [Thomason's paper and lollipop endpoint-parity formulation](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) are credited. No priority claim.

Next target: on no-reversal/four-cut residual instances, choose D and e so response paths connecting exposed endpoints through e have even parity, or convert some of those forced spanning paths into a genuine cycle using edges of D, not virtual edges.
