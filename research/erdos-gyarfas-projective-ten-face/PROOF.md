# Projective polyhedral cubic maps with face lengths 5 through 10

**Theorem.** Let G be a finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, with every facial length from five through ten. Then G has a simple cycle of length 4, 8, 16 or 32. There is no graph-girth, cyclic-connectivity or width assumption. More precisely, if the last three lengths are missing, G has at most 42 vertices. This is not the unrestricted projective-plane or Erdős–Gyárfás conjecture.

Assume no C8, C16 or C32. A face of length eight would already be C8. A vertex of the embedded dual is dirty if it belongs to a nonfacial triangle, and clean otherwise. If no face has length ten, the [5–9 bound](../erdos-gyarfas-projective-nine-face/PROOF.md) already gives n≤40. So suppose there is a face of length ten.

## Local inputs and dirty adjacency capacities

The [ten-face innermost disk lemma](../erdos-gyarfas-innermost-triangle-ten-face/PROOF.md) shows every nonfacial dual triangle is essential. Any two essential triangles in the projective plane meet. Every ten-face is dirty by the exact clean wheel census in the same packet. The supplemental `wheel-audit.cpp` replays its needed local implications and adds the following tests. Clean pentagons have no pentagonal mates. Clean heptagons and enneagons see only hexagons and ten-faces. A clean hexagon without a ten-face mate has at least two enneagonal mates and no pentagonal mate. A clean hexagon with a ten-face mate has at least one heptagonal mate, at least two mates among enneagons and ten-faces combined, and at most two pentagonal mates.

Let D_k be the number of dirty dual vertices of degree k and D their sum, and let t be the sum of the two largest degrees among distinct dirty vertices. There is at least one essential triangle since a ten-face is dirty, so D≥3. For an essential triangle Q, all dirty vertices lie in its closed dual neighborhood because their own essential triangles intersect Q. The [six-slot discount](../erdos-gyarfas-projective-essential-triangles/PROOF.md), Section 2, says the entire closed neighborhood of Q has at most sum_{v∈Q}d(v)−9 vertices. Its proof is purely simplicial and length-independent. In particular, write k_min for the least dirty degree and select Q through a dirty vertex of that degree. Then

    D ≤ k_min + t − 9 ≤ 21.

Each dirty degree-k vertex lies in some essential Q and has at least two dirty neighbors. Every clean neighbor of this vertex also lies in the closed neighborhood of Q but is not among its D dirty vertices. Therefore that degree-k vertex has at most min(k−2, k+t−9−D) clean neighbors. Write c_k for D_k times this bound; if D_k=0 use c_k=0. An actual dirty class never makes this quantity negative.

A dirty vertex with k<9 must see at least one degree-nine or degree-ten vertex in its own Q if D>k+5, since the two other degrees would otherwise sum to at most 14. If D>k+8 it must see at least two, since with only one high vertex their sum is at most 17. The sum of these per-vertex demands for dirty degrees 5,6,7 is at most 9D9+10D10 by counting edges from the lower-degree endpoint. All the high-degree endpoints counted here are dirty because they lie on the essential triangles.

## Clean-face side budgets

Let A count clean pentagons with all-six mates; B count the other clean pentagons without ten-face mates; and C count clean pentagons with a ten-face mate. Let H0 and H1 count clean hexagons respectively without and with a ten-face mate, L all clean heptagons, and M all clean enneagons. Put P=A+B+C.

* An A-pentagon uses five hexagon sides; a clean H0 cannot meet a pentagon, and each H1 can meet at most two. Thus 5A≤c6+2H1.
* Each B-pentagon needs at least two heptagons and two enneagons by the local census. They are dirty because clean ones cannot meet a pentagon. Thus 2B≤min(c7,c9).
* Each C and each H1 uses at least one side of a dirty ten-face, so C+H1≤c10.
* Every H1 meets at least one heptagon (clean or dirty), and B also uses 2B dirty heptagon sides. Hence H1+2B≤c7+7L.
* Let z count H1 faces with at least one enneagonal mate. The others use at least two dirty ten-face sides. The ten-capacity forces z≥max(0,C+2H1−c10). Counting all enneagon incidences from H0, B and these z faces then gives 2H0+2B+z≤c9+9M.

Two additional ledgers are helpful. Each clean pentagon has five sides to hexagons or dirty faces of degree 7,9,10. Such sides can use at most c6 sides of dirty hexagons and 2H1 of clean hexagons. Count these 5P sides jointly with at least 2H0 sides into enneagons, and at least three separate H1 sides into 7,9,10 (at least one 7 and two 9/10). None is double-counted: H0/H1 contributions use their edges to 7/9/10, not their edges to the pentagons. This yields

    5P + 2H0 + 3H1 ≤ c6 + 2H1 + c7 + 7L + c9 + 9M + c10.

Alternatively count the 5P sides and at least 2H0 sides into enneagons, and only one required H1 side into a ten-face. No clean seven serves any of these demands, so

    5P + 2H0 + H1 ≤ c6 + 2H1 + c7 + c9 + 9M + c10.

Finally Euler at characteristic one gives

    D5 + P − D7 − L − 3(D9+M) − 4D10 = 6;
    n + 2 = 2(D + P + H0 + H1 + L + M).

## Exact arithmetic and conclusion

The integer relaxation above gives n≤42. The C++ program orders dirty counts and maximizes H0 directly from the three upper bounds, using the least permissible z. Its independent Python counterpart enumerates dirty multisets rather than count grids, loops over L instead of M, and counts every H0 up to the three direct inequalities. All values are exact integers and both programs find maximum 42. The maximizing row is only a feasible relaxation, not an actual graph. Lean verifies the elementary threshold and ledger compressions; it does not kernel-check the entire finite enumeration or the topology.

By the known [cubic bound through 48](https://arxiv.org/abs/2609.28594), Theorem 5.1(3), the residual n≤42 has a power-of-two length at most 32. In the residual only C4 is possible. This establishes the theorem; in a graph also of ordinary girth at least five, the outcome is C8, C16 or C32. That cited cubic SAT computation was not independently rerun or formalized here. This is a proved restricted family with different assumptions from [Culus's large-width projective result](https://arxiv.org/abs/2610.26403); no priority claim.
