# Five-port parity and an exponential packing obstruction

**Written theorem.** In a finite simple graph H with five distinct even-degree ports and odd degree at every other vertex, let t(i,j) count spanning undirected paths between ports i and j. Fix an omitted port j and a pairing P of the other four port labels. Let A(j,P) be the number of spanning two-path covers of H that join to one cycle against exterior pairing P; their pairing must differ from P. If (a,b) is either pair in P, then

    A(j,P) ≡ t(j,a) + t(j,b) mod 2.

The formula controls the **sum of the two compatible pairing counts**, not either individual count.

## A five-cycle tester

Add a disjoint C₅ and match its vertices to the five ports. Choose its cyclic order so the vertex matched to j has neighbors labeled a,b. Matching edges change the parity of every port; all vertices in the enlarged simple graph now have odd degree. Apply [Thomason's edge parity theorem](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf): the number of Hamilton cycles through each fixed edge is even.

A Hamilton cycle crosses the seam positively and evenly, either twice or four times. In the two-crossing case the tester half is a spanning path of C₅, and its ends are adjacent in the tester cycle. It uses four tester-internal edges. In the four-crossing case its omitted vertex has two used internal edges, so that vertex and its two neighbors form one path, and the remaining adjacent pair is the other path. This is the unique tester cover for that omission and it uses three tester-internal edges. In particular when j is omitted the tester pairing is exactly P.

Summing the five tester-internal edge parities shows that the total number F of four-crossing cycles is even: the two-crossing cycles contribute four incidences each and disappear modulo two, and four-crossing cycles contribute three each. The matching edge at j lies on F−A(j,P) four-crossing cycles and on exactly t(j,a)+t(j,b) two-crossing cycles. Applying edge parity and substituting the evenness of F gives the identity. Choosing the other pair as the two neighbors gives the same left side and the other representation.

If all ten spanning path counts are even, every fixed exterior with a positive completion count has at least two completions: for a two-crossing exterior this is directly evenness of t, and for four crossings it is the identity. If all ten t vanish then all three individual cover counts for an omission have the same parity. Neither assertion says they are individually even. For example, let the five ports be 0–4, put a K₂,₃ with parts {5,6} and {0,1,2}, and attach triangle {3,4,6} at vertex 6. All ten port-to-port spanning paths are absent, while at omitted port 3 the three counts are exactly one each. This makes the two local alternatives bound sharp for the abstract parity model; this example is not a 5-connected cap.

## Packing disjoint caps

Let a simple Hamiltonian quintic graph contain r pairwise vertex-disjoint vertex sets, each with a five-edge cut whose five **inside** endpoints are distinct and each with even t(i,j) on the induced cap. The cap has even degrees at these ports and odd degrees elsewhere. Then the graph has at least 2^r Hamilton cycles.

Start with any Hamilton cycle and keep all edges outside the cap interiors fixed. At a given cap its current active boundary is two or four edges. The exterior consists of one or two open paths on the active seam labels; even if two outgoing seam edges meet immediately on the outside, this can be treated as a zero-length exterior connection between those label occurrences. At four crossings read the current exterior pairing (it need not be the same on different branches), and use the parity identity to make two distinct valid choices inside the cap without changing any exterior edge. At two crossings use the even spanning path count. Continue through the disjoint interiors. Earlier choices cannot be undone by later changes, so the 2^r resulting edge sets are distinct. In particular the pure-four caps of the companion construction cannot be packed in unboundedly many disjoint interiors in a bounded-count family. The argument does not cover nested overlapping caps or arbitrary thin cuts with repeated inside endpoints.

## Verification boundary

Run `node five-cycle-replay.js` for the exact parity replay on 35,332 five-, seven- or nine-vertex caps with the required parities. It checks 2,119,920 identities and independently verifies 540 glued-graph Hamilton totals by direct enumeration. Run `python3 quintic-five-tester-sharpness.py` for an independent exact check of the seven-vertex witness and all 120 labeled tester orders. Lean checks the incidence arithmetic, parity and doubling lemmas, not Thomason's theorem or the whole graph replacement. Indexed primary sources were rechecked; direct Google results were unavailable, no priority asserted. The [unrestricted quintic bounded-count question](https://arxiv.org/abs/2104.06347) remains open.
