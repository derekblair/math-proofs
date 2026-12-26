# Ordered-bag dynamic program for all five Grundy sequence variants

**Status:** written theorem and exact small checks; independent review, Lean and novelty pending. This is a separate follow-up to draft #395; the reviewed head of #395 remains untouched.

## Result

On an n-vertex graph G of treewidth k, the maximum lengths of ordinary, total, Z-, L-, and local L-Grundy sequences can all be computed in deterministic time 2^{O(k log(k+2))} n. This improves the quadratic exponent of Scheffler, arXiv:2508.18104v5, Corollary 36, for these five optimization problems. It does not claim single-exponential treewidth dependence, the connected variants, or a resolution of the general nonbipartite uniquely restricted matching question.

## Witness slots

A sequence has distinct selected vertices. For each selected u choose one fresh legal witness v. Introduce a row copy l_u and an ordinary witness copy r_u for every vertex, and for L or local L an additional private copy s_u. Each chosen row must be matched to exactly one witness slot, each slot to at most one row.

For ordinary Grundy both eligibility and earlier coverage are the closed neighborhood, for total both are open, and for Z eligibility is open while coverage is closed. In these three cases use ordinary slots only, with eligible edges l_u r_v given by the eligibility relation and interference edges given by the coverage relation. A witness cannot be reused because it was covered by the earlier row that chose it.

For L and local L, coverage is open, eligibility closed. A nonself witness v uses r_v and requires uv an edge; a self witness uses s_u, eligible only for l_u. Distinct nonself uses of v cannot coexist, since the first would cover v. But a self use may precede a nonself use, so the separate slots are essential. The interference edges are l_u r_v and l_u s_v for neighbors uv; the latter can never be selected. There is no interference edge from l_v to r_v for a mere self selection. This exactly models earlier open coverage.

## Existence of a legal sequence

On the selected rows and used witness slots, add arc l_u -> w for every matched pair, and for every interference edge from l_a to a used slot w not itself matched with l_a add arc w -> l_a. In local L, additionally whenever l_u is matched with r_v require l_v selected and add arc l_v -> l_u (v is a neighbor, not u). This is the only extra local condition; a self witness automatically occurs by its own selection.

Claim: a legal sequence with chosen witnesses exists iff this directed constraint graph is acyclic. Forward: order each selected row followed immediately by its matched witness slot, in sequence order. Freshness implies that every other selected row covering its witness must occur later. The predecessor constraint in local L also holds. Hence every arc points forward. Conversely take any topological order and read the selected rows in that order. If a previous row covered the current row's matched witness, the two arcs through the witness slot would force the current row before that previous row, contradiction. All matches are eligible, and the extra local arc requires a nonself witness to be a chosen earlier vertex. Distinct row selection and slot usage are enforced. This proves the equivalence.

## DP over the original decomposition

Lift each original bag by replacing each vertex with its two copies (three for L variants). Bag size at most 3(k+1). Every eligible/interference edge and every local-predecessor constraint is contained in a bag covering its original endpoint(s). Use nice introduce-vertex, forget-vertex, join and introduce-relation events; each original edge is processed once with all constraints involving its endpoint copies; each diagonal/self relation once while its copies are present.

As in #395, each copy has target participation bit s and used-matching-incidence bit m<=s, and the bag state includes a total order of participating copies. Forget requires m=s. At a relation event enumerate choices of which eligible row-slot pairs are matched (there are at most two neighbor-eligible pairs per original edge or one self/diagonal pair), reject repeated incidence, require selected pairs l_u -> w in the order, and require reverse arcs w -> l_a for interference edges not matched. Unselected eligible-only edges impose no condition. Interference-only pairs can never be matched. For local L when a neighbor pair l_u r_v is selected, enforce l_v participation and its precedence before l_u at this same event; all three copies are present. Each selected pair contributes one to the score.

Introduce copy: select s and position if s=1, set m=0. Join: agree on s and order, sum matching incidences with no overflow, sum scores (relation events disjoint). The common ordered participating bag anchors permit gluing two topological orders by concatenating their disjoint interior blocks between consecutive anchors, so every valid witness in the child tables extends to a valid witness in the parent. No cross-interior constraints can appear: any relation contains only copies of a vertex or the endpoints of one original edge. Induction of the exact maximum over this state follows from this gluing and the local transitions. The empty root gives the optimum.

There are at most 3^b b! states at lifted bag size b, and even quadratic join scans remain 2^{O(k log(k+2))}. There are O(kn) relation and nice decomposition nodes, up to a polynomial factor in k. Use Korhonen's 2^{O(k)}n treewidth 2-approximation if no decomposition is supplied; constant-width blowup preserves the bound. Recover a legal sequence by storing maximizing transitions and topologically ordering the recovered constraint graph.

## Prior art

Scheffler, *On the Parameterized Complexity of Grundy Domination and Zero Forcing Problems*, arXiv:2508.18104v5 (13 November 2026), §3 definitions, §4.2 local L, and Corollary 36, establishes 2^{O(k^2)} n for the five problems; the text explicitly notes that L witnesses can be used by themselves and another vertex. https://arxiv.org/html/2508.18104v5 . The ordinary and total cases were proved in draft #395. The ordered bag technique is standard for directed feedback vertex set (Bonamy et al. arXiv:1707.01470); the contribution here is the witness-slot and interference formulation covering all five variants with bounded-size bags. The literature search located no existing explicit combined improved bound, but priority is not established.

## Diagnostic replay

Run python verify.py. It compares a literal legal-sequence recurrence over selected vertex masks against exhaustive assignments to ordinary/private witness slots and Kahn DAG testing, for all labeled graphs on 1–5 vertices and 100 seeded six-vertex graphs. For Z, L and local L: 3,597 graph-variant comparisons and 592,796 tested distinct-slot DAG assignments, all PASS. This checks the reduction, not a separate implementation of the general tree-decomposition DP (the latter's join/transition logic is written above and base case verified in #395).
