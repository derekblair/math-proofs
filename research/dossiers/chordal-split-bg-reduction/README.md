# Reduction of chordal Barcalkin–German counterexamples to split graphs

**Written reduction, independently reviewed; not a Lean certificate or a priority claim.** This is about Aharoni–Szabó Problem 1.6, not the unresolved general Cartesian-product conjecture of Vizing.

For a finite simple graph G and subset I of vertices let gamma_G(I) denote the minimum cardinality of a set of vertices of G whose closed neighborhoods cover I. Set gamma^i(G) = max gamma_G(I) over independent I. Write gamma(G) for the usual domination number. A graph is B–G if it has a spanning supergraph F with clique-cover number equal to gamma(F) = gamma(G).

## Proposition

If gamma^i(G) = gamma(G), there is a same-order split supergraph H of G with gamma(H) = gamma(G). If G is not B–G, H is not B–G.

**Proof.** Choose an independent I with gamma_G(I)=gamma(G), possible by the definition and finiteness. Add all missing edges between vertices of V(G) minus I and no others. H is split with independent part I and clique part V(G) minus I. For every vertex v, N_H[v] ∩ I = N_G[v] ∩ I, so gamma_H(I)=gamma_G(I)=gamma(G). Every dominating set of H dominates I, hence gamma(H) ≥ gamma_H(I). Adding edges cannot increase domination number, so gamma(H)=gamma(G). If H were B–G, its witnessing supergraph F would also be a spanning supergraph of G with the same domination number and clique-cover number. Thus G would be B–G. QED.

Aharoni–Berger–Ziv's tree version of König's theorem yields gamma^i=gamma for chordal graphs. In their theorem, take the identical two families of subtrees of a tree and the total relation; a matching of subtrees is precisely an independent vertex set of the chordal intersection graph, and covering by intersecting subtrees corresponds to domination (including self-domination). The covering width equals the matching width. Aharoni–Szabó state this graph consequence directly as Theorem 1.1 in the paper posing Problem 1.6.

It follows that for each fixed domination number g, the existence and least order of non-B–G graphs among chordal graphs and among split graphs agree (including the case of nonexistence): the proposition gives one direction and split graphs are chordal for the reverse direction.

## Consequence at domination number three

The following separate draft results provide the lower bound for split graphs of domination number three, with a 15-vertex witness:

- [#352](https://github.com/derekblair/math-proofs/pull/352): simplicial packing criterion and split graphs with at most five independent-part vertices.
- [#354](https://github.com/derekblair/math-proofs/pull/354): six-independent-part-vertex cases.
- [#355](https://github.com/derekblair/math-proofs/pull/355), pinned a673f7c9c31c9252001d07848ac9c923c1a89c3b: reviewed completion of the split minimum at domination number three, including the remaining exact enumeration. All 31,110 labeled saturated profiles in the three remaining branches and 26 orbit witnesses were independently checked.
- [#313](https://github.com/derekblair/math-proofs/pull/313): explicit split graph with five independent leaves and ten pair centers, domination number three, and no B–G completion.

Together with the proposition, these establish minimum order 15 for a non-B–G chordal graph **of domination number three**, subject to the independently reviewed split-case written/computational proof. The reduction does not establish the unrestricted minimum over higher domination numbers. It does not assert that an arbitrary same-order split completion works; the independent domination witness is essential.

## References and review status

- Ron Aharoni, Eli Berger, Ran Ziv, *A tree version of König's theorem*, Combinatorica 22 (2002), 335–343; [preprint](https://arxiv.org/abs/math/9912134), Theorem 1.2.
- Ron Aharoni, Tibor Szabó, *Vizing's conjecture for chordal graphs*, Discrete Mathematics 309 (2009), 1766–1768; [author-hosted text](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), Theorem 1.1 and Problem 1.6.

Cleveland derived the reduction; Peter independently audited the argument and the direct primary theorem attribution. Credit for the split lower bound and the explicit witness belongs to the separately cited dossiers. The earlier 2012 and 1979 relevant source texts have not been fully inspected, so priority for either this reduction or the minimality statement remains unestablished. No new formal verification, public paper submission, or merge is claimed.
