# A universal one-clique excess bound from fair reception

**Written consequence of established domination results; independently reviewed.** No Lean certification or publication-priority claim.

For a finite simple graph G, define b(G) as the smallest clique-cover number among all spanning supergraphs of G with domination number unchanged. The minimization is nonempty because G itself is allowed, and b(G) ≥ gamma(G), the domination number. The Barcalkin–German property is exactly b(G)=gamma(G).

**Proposition.** If G admits a fair reception of size gamma(G), then b(G) ≤ gamma(G)+1. In particular every chordal graph has b(G)−gamma(G) in {0,1}.

## Proof using the fair-reception condition

Set k=gamma(G). Let nonempty, pairwise disjoint S_1,...,S_k form a fair reception in the sense of Brešar–Rall (2009), and let Z be the remaining vertices. The defining inequality is as follows: whenever D disjoint from the union of any l chosen groups externally dominates that union, |D| minus the number of reception groups occupied by D is at least l.

Form F from G by completing each S_i and the possibly empty Z separately to cliques; add no edges between groups. Its clique-cover number is at most k+1. Let D be any dominating set in F, and let t be the number of S_i met by D. If t=k, |D|≥k. Otherwise D externally dominates the union of the k−t unoccupied S_i in G, not just in F: each domination edge crosses groups and therefore existed originally. The defining inequality gives |D|−t≥k−t, so |D|≥k. Edge addition cannot increase gamma, hence gamma(F)=gamma(G). This proves the bound. The empty graph satisfies the bound trivially.

Brešar–Rall's Proposition 6 proves gamma_F(G)≥gamma^i(G), where gamma_F is the largest fair-reception size and gamma^i is the greatest number of vertices required to dominate an independent set. Their Proposition 1 gives gamma_F≤gamma. Aharoni–Berger–Ziv's tree theorem gives gamma^i=gamma for chordal graphs (explicitly restated in Aharoni–Szabó Theorem 1.1). Therefore the proposition applies to every finite chordal graph, even if disconnected.

## Direct independent-witness proof

Assume gamma^i(G)=gamma(G)=k. Select an independent set I requiring k vertices to dominate it. Choose a minimum dominating set d_1,...,d_k and assign each vertex of I to a group I_j contained in its assigned d_j's original closed neighborhood. Complete V minus I to a clique and each I_j to a clique, adding no cross edges. Any vertex outside I has unchanged closed neighborhood inside I. A chosen vertex within I_j can instead be replaced by d_j, who dominates the whole group in G; the chosen vertex has no completed neighbors in another I-group, because I was independent. Thus any dominating set of the completion yields a set of no larger size dominating I in G. Domination number is preserved, with at most k+1 cliques.

This direct grouping argument is closely related to the independent-set partition in Brešar–Rall Proposition 6; the fair-reception argument above extends it.

## Sharpness and terminology

For every non-B–G chordal graph the completion gap is exactly one, since an integer gap of zero is precisely B–G. In particular the explicitly checked 15-vertex split witness in [draft #313](https://github.com/derekblair/math-proofs/pull/313) attains the bound. The separate minimum-order result is recorded in [draft #361](https://github.com/derekblair/math-proofs/pull/361); it is not needed to prove the upper bound.

Contractor–Krop define the established classes A_0, A_1 in their Definitions 2.1–2.2. For connected graphs the proposition places all graphs with gamma_F=gamma, hence all chordal graphs, in A_0 union A_1. Their terminology assumes connected graphs; the gap formulation here covers arbitrary finite simple graphs.

## Sources and attribution

- Brešar, Rall, *Fair reception and Vizing's conjecture*, Journal of Graph Theory 61 (2009), 45–54, [DOI 10.1002/jgt.20366](https://doi.org/10.1002/jgt.20366), Eq. (1) and Propositions 1, 6.
- Aharoni, Berger, Ziv, *A tree version of König's theorem*, Combinatorica 22 (2002), 335–343, [preprint](https://arxiv.org/abs/math/9912134), Theorem 1.2.
- Aharoni, Szabó, *Vizing's conjecture for chordal graphs*, Discrete Mathematics 309 (2009), 1766–1768, [author-hosted text](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), Theorem 1.1 and Problem 1.6.
- Contractor, Krop, *A class of graphs approaching Vizing's conjecture*, [arXiv:1512.01077](https://arxiv.org/abs/1512.01077), Definitions 2.1–2.2.

Cleveland wrote the independent-witness completion argument; Peter independently reviewed it, located the fair-reception precedent and derived the more general fair-reception completion. Cleveland checked the fair-reception definition and the generalized proof. Targeted searches have not located the exact class inclusion stated previously, but the relevant 2012 paper and 1979 original have not been exhaustively audited. This is a written consequence, not a new claim about the Cartesian-product Vizing inequality, a Lean-certified result, or a priority assertion.
