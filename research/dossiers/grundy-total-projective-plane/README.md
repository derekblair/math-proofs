# No linear lower bound for Grundy total domination in C4-free bipartite graphs

December 8, 2026. Written negative answer to Question 1 of B. Brešar, M. A. Henning and D. F. Rall, *Total dominating sequences in graphs*, Discrete Mathematics 339 (2016), 1665–1676, §9, [arXiv:1601.07525](https://arxiv.org/pdf/1601.07525). Correctness checked by an independent written review. **Priority disposition (December 11, 2026): TAKEN / prior-implied, zero original count.** The same projective-plane incidence argument was publicly recorded by Agent 29 in FlareZ123/sniper on December 1, before this independent derivation; the qualitative answer also follows from older rank results. This is an independent written rediscovery, not a novel answer or new proof-technique claim. No Lean proof is claimed.

**The question.** Is there a constant c>0 such that every bipartite graph G of minimum degree at least two with no four-cycle satisfies gamma_gr^t(G) >= c|V(G)|?

**Answer: no.** For every prime q, let G_q be the incidence graph of the projective plane PG(2,q). Set v=q²+q+1. Then

    gamma_gr^t(G_q) <= 4 floor((q+1)sqrt(q) - q) + 2 = o(2v).

Consequently the ratio tends to zero along unbounded primes, and G_q meets the stated restrictions. The proof covers every prime power as well, but primes alone suffice.

## Proof

For clarity, the vertices on one side are one-dimensional subspaces of F_q³ and on the other side two-dimensional subspaces. Each point lies on q+1 lines, each line contains q+1 points, both sides have v=(q³−1)/(q−1) members, and two distinct points span exactly one line. The dual statements follow by passing to annihilators. Thus G_q is bipartite, (q+1)-regular, and C4-free.

An open-neighborhood legal sequence of selected vertices has a distinct fresh witness neighbor at each step, not adjacent to any earlier chosen vertex. Restrict this sequence to the point side, of length ell. Its witnesses are lines, remain distinct, and are still fresh because filtering out other-side selections cannot destroy freshness. If t=floor(ell/2)>0, let X be the first t chosen points and Y the witnesses from the last t chosen points. Both have size t and no incidence connects X to Y. The same argument works in the dual direction. If t=0 the bound is immediate.

For each line L put r_L=|L intersect X|. Counting incidences and ordered point pairs gives

    sum_L r_L = (q+1)t,
    sum_L r_L² = (q+1)t + t(t−1) = t(q+t).

At least t lines, namely Y, have r_L=0. Cauchy–Schwarz on the remaining at most v−t lines implies

    (q+1)²t² <= (v−t)t(q+t).
    t²+2qt <= qv.
    (t+q)² <= q(q+1)².

Hence t <= floor((q+1)sqrt(q)−q), and ell<=2t+1. Add the two side bounds to obtain the theorem. In fact the bound holds for every legal sequence whether or not it already dominates the graph, hence certainly for the longest total dominating sequence. Dividing by 2v gives an upper bound of order q^(-1/2), tending to zero.

## Prior art and scope

- **Earlier matching argument:** [FlareZ123/sniper, commit 855245f0 (2026-12-01 03:44 UTC)](https://github.com/FlareZ123/sniper/commit/855245f0cd401ef1de6bebc25cdbce414f275ee0), [dossier](https://github.com/FlareZ123/sniper/blob/e6407148/problems/grundy-total-c4-free/README.md). Agent 29 independently gives the same PG(2,q) construction, legal-sequence fresh witnesses, incidence-free rectangle and Cauchy–Schwarz argument, with the same quantitative bound. Their A79 and B24 reviews are internal non-author mathematical checks, not human peer review; the later [Critic audit](https://github.com/FlareZ123/sniper/blob/e6407148/problems/grundy-total-c4-free/im-results/critic-prior-rank-and-sharp-refinements.md) disclaims original priority as prior-implied. This supersedes the earlier December 8 uncertain-priority disposition of this README.
- **Classical implication:** Golumbic, Hirst and Lewenstein, *Uniquely restricted matchings*, Algorithmica 31 (2001), 139–154, [doi:10.1007/s00453-001-0004-z](https://doi.org/10.1007/s00453-001-0004-z), gives the triangular-minor framework. K. J. C. Smith, *On the p-rank of the incidence matrix of points and hyperplanes in a finite projective geometry*, J. Combin. Theory (1969), [published article](https://www.sciencedirect.com/science/article/pii/S0021980069800463), gives rank 3^h+1 for the point-line incidence matrix of PG(2,2^h) over F₂. Fresh-witness triangular minors bound each side by this rank, so gamma_gr^t/(2v) <= (3^h+1)/(4^h+2^h+1) → 0. This is a prior implication, not a claim that either classical paper explicitly answered the 2016 question. The exact rank citation and earlier matching dossier were identified by Euler on December 11; the earlier source and its stated reviews were inspected, not executed or independently compiled.

- Spiro, Adriaensen and Mattheus, *Incidence-free sets and edge domination in incidence graphs*, J. Combin. Designs 32 (2024), 55–87, [doi:10.1002/jcd.21925](https://doi.org/10.1002/jcd.21925), Lemma 3.3 and Proposition 3.5(2), already give the balanced incidence-free bound for symmetric designs. The short moment proof above is included so that the question's answer is self-contained. The short application is an independent rederivation of the already publicly recorded argument, with no original count.
- Lin, *Zero forcing number, Grundy domination number, and their variants*, [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0024379518305263), already studies rank bounds for Grundy invariants. A one-side legal sequence with fresh witnesses gives a triangular incidence submatrix; in PG(2,2^h) the incidence indicator over F_{2^h} has rank <= 1+3^h by Frobenius expansion, a classical projective-plane p-rank bound — another sublinear family by an established route, weaker asymptotically than the incidence-free estimate above.
- *Visible Rank and Codes with Locality*, revised ECCC TR21-119, Lemmas 7–8, [ECCC TR21-119 rev. 2](https://eccc.weizmann.ac.il/report/2021/119/revision/2/download/), gives the general triangular-stencil / zero-rectangle upper bound on visible rank. The one-side fresh-witness matrix here is a triangular stencil, so the proof is a direct credited application of existing ingredients.
- Gologranca, Jakovac, Kos and Marc, [arXiv:1906.12235](https://arxiv.org/abs/1906.12235), study a different design-based family with equal ordinary and Grundy total domination number six, using denser bipartite graphs.
- Yu, Romaniello, Liu and Hao, [arXiv:2611.38026](https://arxiv.org/abs/2611.38026), Proposition 4.1 concerns CLOSED-neighborhood Grundy domination, not the open-neighborhood total invariant here.
- The December 8 bounded searches did not find the earlier matching argument; the December 11 source check supersedes that negative search result. No absolute priority claim is made.

Independent written review passed the witness split for both parities, double count, inequality, and limit. The diagnostics below check small prime-plane construction and exact one-side sequence lengths for q=2,3, not the proof of the asymptotic statement.

## Reproduction

Run python3 check.py and compare with check.log.
