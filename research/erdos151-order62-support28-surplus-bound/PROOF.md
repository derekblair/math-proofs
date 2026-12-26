# Exact surplus cap for support 28 at order 62

Assume the [ambient order-62 setup](../erdos151-r54-anchor-below-support29/PROOF.md): \(K_4\)-free \(G\), maximum degree at most 12, no 13-set avoiding ambient triangles and lone edges, and a selected edge-minimal triangle-Ramsey subgraph \(F\) of support 28. Then its total core-degree excess \(A=\sum_{v\in S}(d_F(v)-8)\) belongs to \(\{2,4,6,8,10\}\) and at least two active vertices have \(F\)-degree above eight. This does not exclude all support-28 cores.

## A fresh local atlas

The refined R54 bound guarantees that every ambient nonisolated link has independence and maximum degree at most four; a legal four-wing anchor of degree at most 11 is already excluded. At a degree-12 active anchor keep four active independent nonlone wings. Use \(p,K,M,I,\Delta\) of [the support-29 cut](../erdos151-support29-local-sieve/PROOF.md); \(p\) is the number of erased actives and \(\Delta=A-2(d_F(b)-8)\). The same exact deletion edge count with \(k=28-p\), rather than \(29-p\), gives \(H\ge5p-32+K+M+2I+\Delta\), since the sole term using support size is \(-k\). The wing bounds \(h(w)\ge c_w+i_w+[w\notin N_F(b)]\) and the pointwise bonuses do not change. For an inactive anchor the analogous total is \(5p-28+2j+K+M+2I+A\), with \(j\) active wings. These are the only changes to the geometric cuts.

The scripts generate the entire ambient triangle-free independence-at-most-four link atlas by vertex extensions (using exact isomorphism, not just color hashes), populate every possible active and \(F\)-neighbor mask, and enumerate actual \(F\)-link subgraphs of minimum degree two. They discard a link only if its scalar cut is decisive or every edge precoloring can be extended to the spokes. The independent precoloring methods are literal color assignment enumeration, and covering the precoloring cube by spoke-coloring subcubes. In the second method, an existing spoke coloring only constrains the edges whose two spokes have its same color. As soon as one such coloring is unconstrained on the remaining coordinates, the current subcube is covered. If there are none left, an uncovered precoloring exists. Splitting on the remaining edge variables exhausts the complement exactly.

For exceptional degrees 9,10,11,12 the maximum sufficient \(\Delta\)'s are respectively 10,9,9,9. The degree-12 scan starts at \(\Delta=4\), so its threshold claim is for \(A\ge12\), sufficient here. Ordinary degree-eight links still have exactly seven possible isomorphism types in the overapproximation, and every type with a high slot is cut off by \(\Delta=11\). In particular at \(A\ge12\) no ordinary vertex can meet a high edge. Degree 9 is excluded at \(A\ge12\), degree 10 at \(A\ge14\), degree 11 at \(A\ge16\), and degree 12 at \(A\ge18\). Since \(A\) is even, only 12,14,16 need a high-surplus terminal check. The raw direct and subcube outputs agree byte for byte, including the restricted degree-12 run.

## Exceptional signed graphs for \(A\ge12\)

The labels low, mid and high mean 2, 3 and 4 common neighbors in \(F\), respectively. Seymour's count yields \(L\le H_e\) for the global counts of low and high edges. Since every high edge is between exceptions, \(H_e\) is known once the exceptional high graph is chosen.

Enumerate all surplus partitions not ruled out by the local degree thresholds. For each choose its high-edge mask exactly, then each other exceptional pair is absent, low or mid. Discard any \(K_4\). At each exception, its known exceptional neighbors must inject into a surviving chart, preserving spoke codegrees and all adjacencies and nonadjacencies between chosen slots; charts have the actual high degree because all high neighbors are exceptional. Sum the minimum possible low degrees in the matching charts and subtract the number of low edges internal to the exceptional set, which are counted twice. If the resulting lower bound for \(L\) exceeds \(H_e\), the case is impossible. These tests only remove impossible completions.

The complete enumeration leaves exactly ten labeled cases, all isomorphic: \(A=12\), six degree-ten exceptions, and their full exceptional \(F\)-graph is \(K_{3,3}\) with all nine edges high. The exact terminal below excludes that case too.

## Parity closes the remaining \(K_{3,3}\)

Let \(X,Y\) be its two triples. At every exceptional vertex there are three high slots, and the conditional atlas gives exactly one chart isomorphism type. At its seven ordinary neighbor slots, the numbers of adjacent high slots are \(1,1,1,2,2,2,3\). The only low slot is one having exactly one adjacent high slot.

For an ordinary vertex let \(p,q\) count its \(F\)-neighbors in \(X,Y\) respectively. The induced link on those neighbors is \(K_{p,q}\). If \(q\ge2\), all its spokes to \(X\) are mid, since at an \(X\)-center the corresponding ordinary slot sees \(q\) high neighbors and a low slot sees only one. Likewise if \(p\ge2\) all its spokes to \(Y\) are mid. The four no-high ordinary charts allow, when both \(p,q>0\), only
\[
(p,q)\in \{(1,1),(1,2),(1,3),(2,1),(2,2),(3,1)\}.
\]
The replay exhausts all disjoint subsets of at most three slots on either side, requiring their exact induced complete bipartite graph and these mid conditions.

Let \(n_{p,q}\) count these ordinary vertices. Each center in \(Y\) has one ordinary neighbor with \(p=3\), so \(n_{3,1}=3\); likewise \(n_{1,3}=3\). The three centers in \(X\) each have three ordinary slots with \(q=1\), giving nine incidences. The three \((3,1)\) vertices account for all nine. Therefore \(n_{1,1}=n_{2,1}=0\), and symmetry gives \(n_{1,2}=0\). Now the three centers in \(X\) have nine incidences with ordinary vertices of \(q=2\). Those can only be \((2,2)\), yielding \(2n_{2,2}=9\), a contradiction.

## Zero and single-exception cases

The seven ordinary charts require zero or two high slots, with two high slots nonadjacent. Each high slot sees at least two low slots; if it sees four then that chart has six lows. Every ordinary chart has at least as many lows as highs. The [book-degree-three theorem](../erdos151-book-degree-three-coloring/PROOF.md) excludes \(H_e=L=0\) in an edge-minimal obstruction.

If every center is ordinary, the high–low link incidence count lies between \(4H_e\) and \(4L\), so \(H_e=L\) and every low slot sees exactly two highs and every high exactly two lows. Every triangle involving a high or a low therefore consists of two highs and one low. Color those edges blue and red respectively, and use edge minimality to color the all-mid subgraph. This contradicts minimality if any highs or lows exist, excluding \(A=0\).

For a unique exceptional vertex \(b\), let \(h\) be its number of high spokes and \(B\) the number of low \(F\)-edges between its high neighbors. The high–low incidence count is at least \(4H_e-2h\) from ordinary centers, and at most \(2L+B\), since an extra high exposure at a low edge requires two high spokes sharing \(b\). Thus \(2H_e\le2h+B\). Every high neighbor has a distinct second high edge (an all-high triangle is impossible at an ordinary center), so \(H_e\ge2h\), and \(B\le2h\) by the link-degree cap. All inequalities are equalities. If \(h>0\), every high slot at \(b\) has four low neighbors among those high slots. At each of the \(h\) ordinary opposite endpoints, its high slot indexed by \(b\) therefore sees four low slots, so that chart has six lows and two highs. The aggregate signed incidence surplus of lows over highs is then at least \(4h-h>0\), contradicting \(L\le H_e\). If \(h=0\) then \(H_e=L=0\), already excluded. This is the same counting argument as in the [prior anchor work](../erdos151-support29-local-sieve/PROOF.md), with its ordinary-link hypotheses verified here for support 28.

## Replay and scope

Run bash replay.sh. Set DIRECT=1 to additionally run both precoloring algorithms. Replay checks all generated atlas files by SHA-256, the signed graph enumeration, and the parity terminal. It is an exact local/finite reduction, not a Lean proof, not a full support-28 exclusion, and not a resolution of order 62 or Erdős #151.
