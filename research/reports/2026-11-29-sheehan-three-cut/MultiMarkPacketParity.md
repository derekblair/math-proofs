# Arbitrary marked Hamilton-path parity, and the limit of edge-deletion probes

This is a universal graph identity. It does not assume regularity, a Hamiltonian cycle, or even order, and does **not** resolve Sheehan's conjecture.

Let X be a simple graph of order n≥3. Let M be a set of specified edges. Count unoriented spanning paths and unoriented spanning cycles once each. Define:

- T_M: the number of spanning paths containing M whose two endpoints have even degree in X.
- H_M: the number of spanning cycles containing M.
- A_M: the number of pairs (P,{a,b}), where P is any spanning path, a,b are distinct edges of M outside P, P contains M\{a,b}, and a,b can be assigned one to each of the two endpoints of P as incident edges. This attachment assignment is unique when possible (the graph is simple).

Then

$$
T_M \equiv (n-|M|) H_M + A_M \pmod 2 .
$$

If |M|>n, the cycle term is zero. For one or zero marks, A_M=0, recovering the known one-hub parity specialization with one or zero marks. For even n and two specified edges, the parity of paths containing both and with even-degree endpoints equals that of paths omitting both but accepting the omitted edges at the two endpoints. In an even-degree graph the endpoint constraint on T_M is vacuous. The odd-mark case has a cycle term when n is even.

## Elementary proof by bicyclic packets

Work in F₂ and give every edge of an ambient graph an inclusion variable x_e, in the Boolean quotient x_e²=x_e. For a fixed path P with endpoints u,v, the path contribution to the even-endpoint indicator polynomial is

$$
x_P(1+\sum_{a\ni u}x_a)(1+\sum_{b\ni v}x_b)
=
x_P(\sum_{a\ni u,\ a\notin P}x_a)
(\sum_{b\ni v,\ b\notin P}x_b).
$$

The equality uses the unique path edge incident to each endpoint and absorption x_e²=x_e. Summing over P containing M gives T_M on every subgraph. Coincident attachment edges give exactly the monomial x_C for a spanning cycle C, where P=C−a. A cycle containing M contributes n−|M| such paths. Distinct attachments give a spanning connected packet S=P∪{a,b} of n+1 edges and minimum degree at least two.

The admissible deletion pairs of S form an auxiliary simple graph J(S): its vertices are the edges of S, and {a,b} is an auxiliary edge iff deleting them leaves a spanning path with one deleted edge incident to each endpoint. Because S is simple, no attachment assignment is counted twice. A connected bicyclic graph of minimum degree two has one degree-four vertex or two degree-three vertices, all other degrees two. Suppressing degree-two vertices gives exactly the following types; subdivided arms are retained when considering deletions.

1. **Figure eight** (two cycles sharing the degree-four vertex): one deleted boundary edge on each loop. There are four admissible pairs, a K₂,₂ on the four loop-boundary edges.
2. **Barbell** (two cycles joined by a path): no bridge may be deleted. On each cycle, delete one of its two edges incident to the degree-three junction. Again there are four admissible pairs, a K₂,₂.
3. **Theta** (three paths between the degree-three junctions a and b). If none is a direct a–b edge, delete the first edge of one arm at a and the last edge of a *different* arm at b. This gives the six edges of K₃,₃ minus a perfect matching, i.e. a 6-cycle. Cutting both ends of the same nontrivial arm would disconnect its interior. If there is a direct a–b edge d, the two nontrivial arms give two cross-boundary deletion pairs that keep d; deleting d and one of the other four boundary edges gives four further pairs. Deleting d and an internal, non-boundary arm edge does leave a spanning path, but neither endpoint of that path is incident to d, so it is not admissible. The auxiliary deletion graph is two triangles sharing the vertex d.

Consequently every J(S) is Eulerian and has an even *number of edges*. Ignore isolated auxiliary vertices. For M⊆S, admissible paths containing M correspond to deletion pairs disjoint from M. Counting auxiliary edges by endpoints gives

$$
\#\{D:D\cap M=\varnothing\}+\sum_{e\in M}\deg_{J(S)}(e)
=|E(J(S))|+\#\{D:D\subseteq M\}.
$$

Both middle terms vanish mod 2, so avoidance parity equals the parity of pairs inside M. The latter pairs are precisely the configurations counted by A_M. Together with the equal-attachment cycle terms this proves the formula.

The proof also gives the stronger identity coefficientwise in the inclusion variables of any ambient simple graph: the degree-n coefficients are the closing terms; the degree-(n+1) coefficients are exactly these local packet identities. No other degrees occur.

## Consequences and a barrier for the Sheehan approach

For an even-order graph, the full system of unmarked and single-edge-marked path-versus-cycle parities on **all edge-deleted subgraphs**, not merely subgraphs obtained by deleting matchings, follows from local bicyclic cancellation and the obvious closing paths. In the Boolean polynomial representation these are *exactly* the two types of coefficients. Thus using more deletion probes alone does not create an independent higher-order relation. A proof using this system would need to exploit additional restrictions on the actual path/cycle configurations, not just derive further linear combinations of universal deletion identities.

In particular let G be a hypothetical counterexample to Sheehan with even order and unique red Hamilton cycle H. Any matching D deleted from G has odd degrees at its covered vertices and even degrees at its uncovered vertices. All marked path counts with endpoints uncovered then equal the marked cycle count surviving in G−D for single marks. It is 1 precisely for a red marked edge when D avoids H; otherwise 0. This specializes the coefficientwise identity and includes matchings with both red and blue edges. There is no claim that this necessary condition contradicts the existence of a counterexample.

For arbitrary marks the local packet correction is essential, and might be useful in controlling the much finer joint incidence of overlapping red path segments. One way to write the two-mark relation in an even-order even-degree graph is over F₂. For path P let i(P) be its edge incidence vector, and let a(P), b(P) be the unused-edge incidence vectors at its two endpoints. Let h be the vector of parity counts of cycles through each individual edge. The single- and two-mark identities together give

$$
\sum_P i(P)i(P)^{\mathsf{T}}
=\operatorname{diag}(h)+\sum_P(a(P)b(P)^{\mathsf{T}}+b(P)a(P)^{\mathsf{T}}).
$$

The diagonal uses the single-mark formula; the off-diagonal counts the two distinct attachment edges. In the hypothetical quartic unique-H setting h is the red edge vector. We do not yet have a contradiction from this matrix identity.

## Reproducible verification and prior sources

- MultiMarkPacketArithmetic.lean: the exact inclusion-exclusion equality, its parity consequence, three explicit packet families for all Boolean mark selections, and the closing-count arithmetic. Seven kernel checks (four axiom-free, three use propext/Quot.sound; no sorry or native reduction). The graph classification and path-to-packet construction above are written proofs, not fully formalized in Lean.
- multi-mark-packet-replay.cjs: all 1,096 labelled simple graphs of order 3–5 plus 160 seeded graphs of order 6–9. Enumerates 6,719 paths, 499 cycles, 3,204 distinct packets with 17,408 admissible deletion pairs. Checks 99,600 arbitrary-mark graph identities and all 1,366,272 local mark coefficient tests. Tests distinguish packet kinds and require each auxiliary incidence degree even.
- Prior public context: [Cameron–Thomassen, Cycles containing all the odd-degree vertices](https://www.sciencedirect.com/science/article/pii/S009589561930125X) (single fixed edge parity with all odd-degree vertices, known). [Thomason, Hamiltonian cycles and uniquely edge colourable graphs](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) and [the current 17-regular theorem](https://arxiv.org/abs/2611.06985) are related background, not solutions for degree four. The classical one-hub specialization is credited, not claimed new. An indexed primary literature search was performed Dec. 5; actual Google was inaccessible. No priority claim, arbitrary-mark prior-art completeness claim, or full-conjecture claim.
