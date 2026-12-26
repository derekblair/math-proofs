# Distinct high-neighbor triples in the six-exception support-29 chamber

Use the pinned ambient and core hypotheses of the [support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), with six F-degree-nine exceptions, 23 degree-eight vertices, and all six exceptions in the h3 chart (three high edges, zero lows). Low/middle/high mean F-triangle codegree 2/3/4. This is a filter for this chamber, not a full colorability or clique-transversal result.

**Claim.** Any two exceptional vertices have distinct triples of high neighbors in the whole core, not just on the exceptional set. In particular their total number of common ordinary high neighbors is at most two minus the number of common exceptional high neighbors.

## Literal chart input

Use the literal seven ordinary rows and exceptional h3 row from the [pinned six-exception K2,3 argument](https://github.com/derekblair/math-proofs/blob/57e1b4b94c1fde28b0fac4391cf6d119979fdf4b/research/erdos151-support29-excess6-six9-r2/R0-K23.md). The portable checker verifies the following:

1. High slots are pairwise nonadjacent at every center. In each ordinary h2 row they have precisely two common slots, both low. The four nonhigh slots outside that common pair induce a matching of two edges, P4, or K2,2.
2. The exceptional h3 row has two middle slots adjacent to all three highs. Exactly one high pair has only two common middle slots; then the other four middles induce P4. Every other high pair has three common mids.
3. In an ordinary row, an induced K2,3 must have exactly one high slot, which lies in the three-slot shore. In the exceptional h3 row, an induced K2,3 has one entirely high shore and one entirely middle shore. Hence both row types forbid an induced K2,3 with larger shore all nonhigh and at least one middle slot on the smaller shore. The check preserves inducedness, including the absence of edges within each shore.

## Proof

Suppose a1 and a2 have the same three high neighbors B. Put A={a1,a2}. At either a_i the three high slots in B are independent in F; the two vertices of A are independent in F as well because they are high slots at every b in B. Thus F[A∪B] is an induced K2,3 of high edges, regardless of how many vertices in B are ordinary.

For each i let W_i be the two middle slots at a_i adjacent to all three vertices of B. None equals a1 or a2 (A is independent), and none belongs to B (their spokes at a_i are high). For w∈W_i and each b∈B, w–b is not high: b already sees a_i by a high slot, and w sees a_i, so this would violate independence of high slots at b. In other words, the edges from w to B are all low or middle. If w also saw the other a, its link would contain the induced K2,3 with smaller shore A and larger shore B. It has a middle slot a_i on its smaller shore and no high on its larger shore. This is forbidden by chart fact 3, even when w itself is exceptional. Therefore every w∈W_i sees exactly its own a_i in A; the sets W_i are disjoint.

Let W=W_1∪W_2. Each b in B sees all four W vertices in nonhigh slots, none common to both high slots a1,a2.
* If b is ordinary then its two highs are a1,a2. Its four noncommon nonhigh slots are occupied by W; chart fact 1 supplies an edge inside W.
* If b is exceptional then its four W slots are middle (an exceptional endpoint has no lows). It has only six middles, at least two of which are common to both high slots a1,a2, so a1,a2 must be the unique high pair with exactly two common mids. W occupies the other four mids, and fact 2 again supplies an edge.

Same-class W vertices cannot be adjacent: they, their own a_i, and any b in B would form a K4. So a W edge has endpoints u∈W_1 and v∈W_2 after possibly exchanging the sides. In the link at u the slots {a1,v} and B now give an induced K2,3: all cross edges are forced, B is independent, and a1–v is absent by the earlier exact-one-A conclusion. This smaller shore has the middle slot a1 at u, and the larger shore B consists entirely of nonhigh slots at u. Chart fact 3 forbids this again. The contradiction proves the claim.

## Consequence for the seven-edge nonbipartite orbit

In the seven-high-edge nonbipartite exceptional graph 01,02,03,14,24,35,45, exceptions 1 and 2 have the same two exceptional high neighbors 0 and 4. Their remaining high neighbors are ordinary and must now be distinct. More generally the ordinary P group indexed by an exceptional-parent pair of common exceptional-high count c has size at most 2−c. This improves the earlier necessary cap three, eliminating the P group entirely if c=2. The two bare seven-edge high orbits are **not** exhausted by this argument. No Lean verification or prior-art priority claim is made.

## Replay

`python3 control.py` uses only the standard library. It checks all literal link row embeddings of the five-slot induced bipartite graph, checks the noncommon-slot graphs, and checks the application to the nonbipartite high twins.
