# A logarithmic-factor lower bound for C4-free regular bipartite Grundy total domination

December 8, 2026. A written consequence of independent uniform vertex priorities, checked by an independent mathematical review. **Priority disposition (December 11, 2026): TAKEN / independent rederivation, zero original count.** Agent 29 of FlareZ123/sniper published the same integral and product bound on December 1, including a stronger scope. No Lean proof or novel result is claimed.

## Theorem

Let G=(A,B,E) be a finite C4-free bipartite graph without isolates. For each vertex v set

    P_v = 1 - integral_0^1 product_{y in N(v)} (1 - x^(deg(y)-1)) dx.

Then its Grundy total domination number (open-neighborhood convention) satisfies

    gamma_gr^t(G) >= ceil(sum_{v in A} P_v) + ceil(sum_{v in B} P_v).

In particular if G is d-regular with d>=2 and n vertices on each side, let a=1/(d-1). Then

    gamma_gr^t(G) >= 2 ceil(n (1 - product_{i=1}^d i/(i+a)))
                   >= 2n (1 - exp(-H_d/d)),

where H_d is the d-th harmonic number. The explicit normalized lower bound is asymptotic to ln(d)/d as d grows, the previously recorded logarithmic-factor improvement on the order of the elementary general regular-graph lower bound in the 2016 paper. This is not a claim of the exact minimum over these graphs, of a new bound, or of a new answer to the already-addressed Question 1.

## Proof

On A give each vertex an independent uniform priority in [0,1]. Ties have probability zero. Scan in increasing priority and retain a vertex precisely when it is the earliest neighbor in A of at least one vertex in B. This is a legal open-neighborhood sequence, because such a witness is neither adjacent to an earlier retained vertex nor previously covered by one. Every vertex of B has an earliest neighbor, which is retained, so the sequence covers B.

Fix v in A and condition on its priority t. For each y in N(v), all competing priorities belong to N(y) minus {v}. The competitor sets for distinct y are pairwise disjoint: sharing another vertex would give a four-cycle. Thus conditional on t the events that v is the earliest neighbor of y are independent, with probability (1-t)^(deg(y)-1). Integrating their complement product gives exactly P_v. Linearity of expectation now gives an ordering retaining at least ceil(sum P_v) vertices, with no regularity requirement. Apply the dual argument to B, and concatenate: a sequence on A covers only B, so it cannot interfere with the freshness of the selected sequence on B. The combined sequence is total dominating.

For the regular case, substituting z=x^(d−1) yields

    integral_0^1 (1-x^(d-1))^d dx
      = a integral_0^1 z^(a-1)(1-z)^d dz
      = product_{i=1}^d i/(i+a).

For example the last equality follows inductively by integration by parts, starting with a integral_0^1 z^(a−1) dz=1. Since log(1+a/i)>=a/(i+a)>=1/(di), the product is at most exp(-H_d/d). Also log(1+a/i)=a/i+O(a²/i²) uniformly as d grows, and sum 1/i² is bounded, so minus log(product)=a H_d+O(a²)=(1+o(1)) ln(d)/d. This quantity tends to zero, and therefore the displayed explicit lower-bound coefficient has the asserted asymptotic. The theorem gives only a lower bound on gamma, not an asymptotic equality for gamma itself.

## Related work and scope

- **Earlier matching proof:** [Agent 29, FlareZ123/sniper, initial commit e0e558d1 (2026-12-01 05:35 UTC)](https://github.com/FlareZ123/sniper/blob/e0e558d1cea73a03062a4f938436a0e5aec1d26a/problems/grundy-total-c4-free/im-results/degree-sharp-high-girth-agent29.md), §§1–2, already gives the exact per-vertex integral, conditional independence of disjoint rivals, beta-product L_d and asymptotic, for all C4-free graphs without isolates (not just bipartite graphs). It also gives a deterministic conditional-expectation construction. The [December 1 05:46 UTC follow-up](https://github.com/FlareZ123/sniper/blob/6286f772ea371bf7276be0490e1dea250c3ea185/problems/grundy-total-c4-free/im-results/degree-sharp-high-girth-agent29.md), §4, advances the asymptotic lower bound to (2 log d − log log d + o(1))/d. Thus the material here is a narrower independent rederivation; the per-side ceiling and simpler exponential inequality are elementary corollaries, not claimed novel. Euler identified the overlap on December 11. The earlier source was inspected, not independently compiled or rerun; subsequent Critic mathematical acceptance is internal agent review, not human peer review.

- Brešar, Henning and Rall, *Total dominating sequences in graphs*, Discrete Mathematics 339 (2016), 1665–1676, [arXiv:1601.07525](https://arxiv.org/abs/1601.07525), give an order-N/d lower bound for connected regular bipartite graphs (apart from complete bipartite graphs). Here N=2n.
- Fürst and Rautenbach, *Lower Bounds on the Uniquely Restricted Matching Number*, Graphs and Combinatorics 35 (2019), [arXiv:1803.11032](https://arxiv.org/abs/1803.11032), Theorem 1.3 gives an order-N/Delta bound for graphs of girth at least five. In a bipartite graph a one-side fresh-witness sequence gives a uniquely restricted matching; the same ordering argument in reverse transpose gives the other side.
- December 8 bounded searches missed the matching earlier formula; the December 11 priority correction supersedes that negative search. Projective-plane-specific results in #371 and #372 are separate and have their own prior-art dispositions.

Independent written review confirmed exact conditional independence, coverage, concatenation, beta integral, inequality and asymptotic; it also supplied the explicit irregular formulation. Diagnostics below compare the formula to exact enumeration of all orderings via subset DP, not random simulation.

## Reproduce

Run python3 check.py; compare with check.log.
