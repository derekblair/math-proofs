# A preserving three-clique completion for six leaves and at most nine centers

December 8, 2026. Written result; no Lean certificate or priority claim.

## Question and scope

A graph has the Barcalkin–German property when it admits a spanning supergraph with both its domination number and its minimum vertex clique-cover number equal to the original domination number. This is the property in [Aharoni–Szabó, Problem 1.6](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), not the Cartesian-product Vizing inequality.

**Theorem.** Let a finite split graph have domination number three and a fixed vertex partition into a clique C of size at most nine and an independent set L of size exactly six. It has the Barcalkin–German property.

## Proof

For each vertex of C, call its set of neighbors in L its mask. If a pair of leaves has no common center neighbor, their closed neighborhoods are disjoint cliques. Leave both neighborhoods unchanged and complete their complement to a clique. A dominating set that uses a vertex of the complement needs at least two more vertices to hit the two disjoint neighborhoods; one avoiding the complement uses only unchanged neighborhoods. Thus the completion preserves domination number three. Its clique cover has at most three parts and cannot have fewer (selecting one vertex per clique would dominate). Hence assume every leaf pair is contained in some mask.

Every mask has size at most three. Otherwise, its complement in L has size at most two and is covered by another mask (extend any smaller remainder to a pair if necessary). The corresponding centers then dominate C and L together, contrary to the hypothesis. Likewise no two masks can cover L.

Let D be the set of leaf pairs meeting every mask. For a partition L=B1 ∪ B2 into two triples, complete each triple to a clique and leave all other edges unchanged. This preserves domination number three if neither triple is a mask and no edge of D crosses the partition:

- Two centers cannot newly dominate because their neighborhoods do not change.
- A center and a leaf leave a vertex of the opposite triple undominated, since a mask cannot contain that triple.
- Two leaves in the same triple cannot dominate the other triple. Two leaves in different triples dominate C only if their pair lies in D, since completion adds no center–leaf edges.

The supergraph has the three cliques C, B1, and B2. To find an eligible partition, consider D.

If D is empty, there are ten unordered partitions into two triples. Each distinct center mask forbids at most one, so at most nine are forbidden.

If D consists of one pair ab, keep a and b together. There are four choices for the triple abx; the other triple is disjoint from ab and hence cannot be a mask. Each of the six pairs outside ab requires its own center mask consisting of that pair and exactly one of a,b. These six distinct centers cannot forbid any triple abx. At most three centers remain to forbid four choices.

Finally suppose D contains two different pairs. If disjoint, a mask covering the two leaves outside their union must also hit both pairs, exceeding size three. Otherwise write them ab and ac and let X=L minus {a,b,c}. Every mask contains a or contains both b,c. Each pair Q in X forces the triple {a}∪Q. Consequently a mask {b,c,x} with x in X is impossible: it and {a}∪(X minus {x}) would jointly cover L. Each of the nine pairs in L minus {a} other than bc now forces a separate mask consisting of a and that pair. Pair bc requires a tenth center. This contradicts the bound and closes the proof.

## Evidence and limits

The argument is constructive, and the main proof does not depend on enumeration. This is a continuation of [the five-leaf dossier](https://github.com/derekblair/math-proofs/pull/352) and Cleveland's complementary small-center bound. Together they leave seven/eight leaves as the only possible split, domination-three branches below order 15; this does not establish a global minimum or eliminate those branches.

The literature lookup on December 8 checked the original Problem 1.6 and searched the exact named property with split, chordal, domination and completion terms. [Pilipczuk, Pilipczuk and Škrekovski (2012)](https://www.sciencedirect.com/science/article/pii/S0166218X12002466) concerns a related Barcalkin–German Cartesian-product inequality; its complete proof was not audited here. No priority conclusion, no Lean verification or independent review of this exact draft, and no merge request.
