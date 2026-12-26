# Optimal asymptotic Grundy total domination bound for four-cycle-free bipartite graphs

December 8, 2026. A written asymptotic strengthening of the negative answer to Brešar–Henning–Rall, *Total dominating sequences in graphs*, Discrete Mathematics 339 (2016), 1665–1676, Question 1 in §9 ([arXiv:1601.07525](https://arxiv.org/abs/1601.07525)). Independent written review passed. No Lean verification or publication priority claim. This addresses only the open-neighborhood (total) invariant.

**Theorem.** Let f(N) be the minimum Grundy total domination number over all finite simple bipartite graphs of order N, minimum degree at least two, and no cycle of length four. For N tending to infinity,

    f(N) = (2 sqrt(2) + o(1)) sqrt(N).

More precisely, for any graph in the class put r=gamma_gr^t(G)/2. Then

    N <= r²/2 + O(r²/log r).

Complete-graph subdivisions asymptotically attain the constant, and the upper construction works for every sufficiently large N. The statement does not give the exact finite-order extremum.

## Preliminaries

A one-shore legal sequence is a sequence of distinct selected vertices, each with a fresh adjacent witness on the opposite shore not adjacent to earlier selected vertices. Its witness matrix is triangular with nonzero diagonal. Reading the distinct witnesses in reverse order gives a legal sequence on the opposite shore using the original selections as witnesses. Consequently the maxima on both shores are equal, say r. A maximum legal sequence on each shore covers the opposite shore, since otherwise an uncovered witness's neighbor can be appended. Concatenating both sequences shows that the total Grundy number is 2r.

The maximum degree Delta is at most r: take a vertex a of degree Delta, and for each neighbor b of a choose an alternate neighbor a_b, which exists by minimum degree two. C4-freeness makes the a_b distinct and ensures a_b is adjacent to no other member of N(a). They constitute a one-shore legal sequence of length Delta.

We use two independently reviewed intermediate results, restated and proved here.

### One-shore triangular bound

If H=(X,Y,E) is C4-free and every witness vertex in Y has degree at least two, let s be its one-shore maximum from X to Y. Then |Y|<=s(s+1)/2. Isolated selectable vertices are harmless.

Proof by induction on s. If s=0, Y is empty. Otherwise each selectable vertex with nonzero degree has degree at most s by the alternate-neighbor argument above and the reverse-witness equivalence. Choose one such vertex first and delete it and its neighbors in Y. Remaining witnesses retain every original neighbor because none was adjacent to the deleted vertex. Their degrees are still at least two; the residual one-shore maximum is at most s−1 (otherwise appending to the first choice exceeds s). Induction bounds the residual witness count by s(s−1)/2, and at most s witnesses were deleted. This proves the bound.

### Random-priority lower estimate

Assign independent uniform priorities on one shore. Retain a vertex when it is the earliest neighbor of at least one opposite vertex. In increasing-priority order, such vertices constitute a legal sequence: each retained vertex has a witness no earlier vertex covered. The mean length is at most r.

For a fixed vertex v and x equal to one minus its priority, the success probability for a neighbor w is x^(deg(w)−1). Conditional on x, these events are independent because their sets of competing vertices are disjoint in a C4-free graph. Thus the retention probability is

    p_v = integral_0^1 [1 - product_{w adjacent to v}(1-x^(deg(w)-1))] dx.

In particular p_v>=1/deg(w) for each neighbor w, directly from the single earliest-neighbor event. These facts hold separately on each shore.

## Proof of the sharp upper bound on order

For large r choose the integer threshold D=floor(sqrt(r)), so 2<=D<=r. Call a vertex high if its degree is at least D, and low otherwise.

1. On either shore, every high vertex has at least D neighbors, each of degree at most r. On the interval D^(-1/(r−1))<=x<=1 all its individual witness-success probabilities are at least 1/D. Conditional independence implies the retention probability there is at least 1-(1-1/D)^D>=1-e^(-1). Therefore each high vertex has p_v at least

       p_D = (1-e^(-1)) (1-D^(-1/(r-1))).

   The sum of retention probabilities on its shore is at most r. The number of high vertices on each shore is at most r/p_D = O(r²/log r), since p_D is asymptotic to (1-e^(-1)) log(r)/(2r).

2. Every vertex with a low neighbor has retention probability at least 1/D by the single-neighbor estimate. Each shore has at most rD such vertices.

3. Remove from the count all high vertices and the low vertices with a low neighbor. Call all remaining vertices good. The total excluded count is at most 2r/p_D + 2rD. Each good vertex is low, has all its neighbors high, and retains its full original degree at least two into that opposite high shore. There are no good-to-good edges.

   Write A_H,B_H for the two high sets and A_L,B_L for the good low sets. Consider the induced bipartite graphs between A_H and B_L, and between B_H and A_L. Let their one-shore maxima from the high to the good side be r1,r2 respectively. Reverse the witnesses of a maximum sequence from B_H to A_L to get a sequence from A_L to B_H of length r2. Append a maximum sequence from A_H to B_L of length r1. This is legal in the original graph: the first block has no adjacency to any second-block witness by the absence of good-to-good edges; legality within either block uses only its two designated shores. Hence r1+r2<=r.

   The one-shore triangular bound applies to both induced subgraphs because their good witness vertices keep all their original neighbors and degrees. It yields

       |B_L| <= r1(r1+1)/2,   |A_L| <= r2(r2+1)/2.

   Adding, and using r1r2>=0, gives |A_L|+|B_L|<=r(r+1)/2.

Together,

    N <= r(r+1)/2 + 2r/p_D + 2rD
      = r²/2 + O(r²/log r).

For N tending to infinity, r must tend to infinity (the triangular bound on both shores already gives N<=r(r+1)). Rearrangement gives 2r >= (2 sqrt(2)-o(1))sqrt(N).

## Matching construction at all sufficiently large orders

The one-subdivision of any connected t-vertex simple graph of minimum degree at least two has the required bipartite, C4-free, minimum-degree properties. Its original-side legal maximum is t−1: order the nonroot vertices of any rooted spanning tree with children before parents, witnessing each by its parent edge. The last selected vertex in an ordering of all t originals cannot have a fresh incident edge, since every other original has already been selected. Reverse-witness equivalence and concatenation give gamma_gr^t=2(t−1).

For N>=8, choose the least integer t with N<=t(t+1)/2. Then t>=4, N>=2t (check t=4 directly; for t>=5 use N>t(t−1)/2) and m=N−t satisfies t<=m<=t(t−1)/2. Start with a t-cycle and add m−t arbitrary missing edges; this is connected, simple, and has minimum degree two. Its one-subdivision has N vertices and gamma_gr^t=2(t−1). As t~sqrt(2N) the matching upper bound follows.

## Attribution and status

- The original 2016 paper's Proposition 8.3 and Theorem 8.4 already establish duality of the one-side covering/transversal numbers; the witness reversal above is an elementary expression of that fact.
- The first written negative answer using projective plane incidence is #371, using prior incidence-free bounds of Spiro–Adriaensen–Mattheus and the visible-rank zero-rectangle bridge of Alrabiah–Guruswami; that simpler answer's explicit priority is uncertain.
- The sharp-constant argument combines the irregular random-priority estimate in #374 with the one-shore triangular bound in #376 and the exact-order subdivision construction in #375. The latter two are Brian's reviewed written contributions; the independent reviewer Peter checked the new degree-threshold decomposition and asymptotic.
- Targeted literature searches under the original problem, uniquely restricted matching, total Grundy/subdivision, and square-root asymptotic descriptions found related order/degree work but no matching optimal-constant theorem. This is not an exhaustive priority audit.

The attached exact diagnostics validate the decomposition inequalities on small incidence graphs. They are not a proof of the asymptotic theorem or its novelty.
