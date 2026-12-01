# Contractible power-of-two cycles at projective edge-width 33

**Theorem.** A finite simple cubic 3-connected graph embedded in the real projective plane with face-width at least three and edge-width at least 33 has a contractible cycle of length 4, 8, 16, 32, 64 or 128. In particular such graphs of edge-width at least 32 have a power-of-two cycle without requiring it to be contractible. There is no upper bound on the sizes of faces. This does not close lower edge-width or the full Erdős–Gyárfás conjecture.

The two dependencies are [Culus, arXiv:2610.26403v1](https://arxiv.org/pdf/2610.26403) (Proposition 2.2 and Lemmas 2.1, 3.3) and [Heckman–Krakovski, EJC 20(2) P7 (2013)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p7/pdf) (hereafter HK). Culus' stated bound is 48 and the article also gives the bound 46 using HK's actual path-length convention. The argument here sharpens the transfer by modifying the last portion of HK's proof, not the published HK Result 1.2 as a black box. It uses HK's original discharging tables and previously computed integer-program bounds in their stated subset of cases. The new finite checks are exact Python (standard library), not a Lean formalization of the graph or transfer theorem.

## 1. Lift and audit of the weakened HK premise

Write G for the projective graph, e for its edge-width, and S for its spherical lift, with antipodal deck involution τ. Culus' results give a cubic simple 3-connected plane graph S with a polyhedral embedding and two disjoint lifts of each projective closed face. A shortest path from x to τx projects to an essential closed walk; it contains an essential simple cycle no longer than the walk. Thus dist_S(x,τx) ≥ e. If S has a cycle of length at most 64, it cannot contain both x and τx when e≥33, since they would be at distance at most 32 along the cycle. Every resulting cycle downstairs is contractible because its lift is closed in the sphere. Hence assume S has none of 4,8,16,32,64. Do **not** assume it has no 128-cycle.

Detailed scope of the use of HK under this weakened premise:

* In §2 their general 2.2(1) is used as a rule ruling out face-tree boundary lengths, and 2.2(2) for the boundary of the three faces around a primal vertex. Restrict both to the powers at most 64. The listed deductions 2.3 and the instances in §2 use only low lengths: 2.3 is immediate from boundaries of size at most 16, and the explicit invocations in HK printed pp. 6–7 involve small faces of sizes 3,5,6,9 and get contradictions from boundaries of size 8 or 16. Rule 2.2(3) is itself independent of a 128-cycle prohibition: in the simple plane dual triangulation, if adjacent a,b have three distinct degree-three common neighbors, use the skeleton edge ab plus the three internally disjoint two-edge ab paths. A middle two-edge path is adjacent to quadrilateral regions, not the edge ab, on both sides in the skeleton. At its degree-three midpoint the two path edges bound a facet in one of those sectors (the third edge is on at most one side); this would require ab in that quadrilateral sector, impossible.
* The geometric definitions of clusters and the partition/disjointness lemma 3.4 remain applicable. In §3, all explicit prohibited cycle lengths are 4, 8, or 16, and the remaining implicit uses of 2.2(1) are on small-face unions, not on a union with the host face of arbitrary size. In particular the invocation in the proof of 3.11(1.i) tests the faces of the cluster plus a face of size 5, 6, or 9 (even the maximal sum of their sizes is below 64, from Fig. 3); the invocations in 3.6–3.7 and 3.11(2.i) likewise compare small faces. The restriction to host size 9,10,17,18 in the short-path intersection cases does not use 128. The charge rules of §5 and proofs of 5.1–5.4 still hold. Their calls to 2.2 testing degrees of faces adjacent to a small face are lower-bound implications and only test small neighbor sizes; e.g. the proof of 5.4(1) tests 3/9/10/11 configurations.
* Use HK 4.5 only for hosts of length at most 63, where the forbidden next power is at most 64. The additivity proofs 4.1–4.3 are not used to derive any global 128 prohibition. In particular when applying the IP in the range 20–63 from HK pp. 35–37, inequality (17) applies only for those hosts. The smaller hosts in 5.6–5.7 use inequalities with next power at most 32 or the displayed small union contradictions. The large-face bound 5.5, for lengths ≥72, only uses the universal charge rate 17/18 from 5.4 and does not invoke 4.5. So 5.1–5.2 handle all faces of sizes 3–7 that occur, 5.6 and its subsequent IP casework handle sizes 9–63, and 5.5 handles sizes ≥72. Together with the initial charge conservation (positive total, p. 23), a face of positive final charge can only have length 64–71. The explicit cycle assumptions in 5.8 and the saved special 17–19 faces are ≤32.

The point of this audit is that the blanket absence of 128 in HK §2 is a convenient original formulation, but (a) all operations producing the charge bounds themselves only use the short exclusions and (b) the only possible dependence on 128 in the original discharging contradiction, the next-power constraints for lengths 64–71, is replaced below.

## 2. Charge packing reduces to eleven six-seat clusters at a 66-face

For a face F of k vertices, a seat is one boundary vertex. The pairwise disjoint paths P(c) of HK 3.4(1) partition their covered seats into blocks; each uncovered seat is a singleton. In each block let r be the total contribution to F divided by the block size s. Use HK 5.3(5), 5.4, and the seat counts in (12)–(13)/Figure 3, with (22) corroborating the charges. The following table is made deliberately weaker where exact values are not needed:
 
| s | upper bound on r | deficit 36s(17/18−r) at least |
|---:|:---:|---:|
|1|1/3|22|
|2|3/4|14|
|3|8/9|6|
|4|5/6|16|
|5|13/15|14|
|6|17/18|0|
|7|8/9|14|
|8|8/9|16|

The only two types of rate exceeding 8/9 are items (29),(30) of HK 5.4, both six seats. Denote them A and B, with respective rates 11/12 and 17/18, deficits 6 and 0. Every other six-seat type has deficit at least 12. For s=4 use 10/3 total for (6,3,6) from (13) and 5.4; for s=5 the maximum 13/15 is item (27). The seven-seat row is safe even if such blocks are allowed. Our counts use the pages with formula (13) and Fig. 3 for seat counts, not isolated inconsistencies in the appendix table.

If total deficit is D, the final face charge from (9) is 4−k/18−D/36. Its positivity requires D<144−2k. For k=64–71 respectively the optimistic minimum values of D are 16,14,0,14,14,6,16,14, from the recurrence d(0)=0, d(n)=min_s(d(n−s)+blockMinimum(s)), and the respective strict upper thresholds are 16,14,12,10,8,6,4,2. Hence k=66. Adding the two separate nonzero six-seat possibilities (deficit 6 for A, ≥12 for others) shows the only partitions of 66 with D<12 are 11 B or 10 B plus one A. These small calculations are independently checked by audit.py.

## 3. Two routes and the exact spherical witness

Both A and B belong to HK's family I_P; they have neither exception to 3.4(3), so all eleven clusters are pairwise vertex disjoint. All eleven 5-edge P(c) paths tile the 66 vertices cyclically, in consecutive blocks offset by multiples of 6. Each of the two figures has the same five chain cells touching F along consecutive bottom edges, and A has one additional triangle while B has two. Every off-chain vertex belongs to a chain cell along one of those edges; by the (spherical) polyhedral pair-intersection property, it cannot also be on F elsewhere. In the Figure 3 panels for A and B (middle row, first and second panels of I_C^9), label the consecutive bottom vertices 0,1,2,3,4,5. The chain facial walks, oriented coherently on the same side of F, are

    0 1 7 10 6
    1 2 7
    2 3 8 14 13 12 11 10 7
    3 4 8
    4 5 9 14 8

The remaining face of A is (9,13,14); B adds (6,10,11). These are the exact edge, corner and cyclic-order descriptions used by the checker. A reduced edge set shared by both types comprises all bottom edges, spokes (0,6),(1,7),(2,7),(3,8),(4,8),(5,9), and two off-chain paths 6–10–7 and 8–14–9.

In ten B blocks replace the length-five bottom segment by the 11-edge simple path
0,6,10,7,1,2,3,4,8,14,9,5. In the remaining block (A if it is present) use the seven-edge simple path 0,1,7,2,3,8,4,5, omitting edge 6–10. Keep all eleven inter-block rim edges. Every replacement path is internal to its block; paths are pairwise vertex disjoint by 3.4(3), and each can meet F only among the seats of its own block. The result is therefore a single simple cycle D of length 66+10·6+2=128 in S. No claim is made that the entire union of all cluster cells projects injectively.

## 4. Exact antipodal-edge transfer

In a cubic graph two simple cycles meeting at a vertex share an edge there, because each uses two of the three incident edges. If D contains an antipodal vertex pair, D and τD meet, so there are two distinct edges of D paired by τ. They are distinct because the deck involution cannot fix any point, including the midpoint of an edge. A rim edge cannot be paired with another rim edge, because F is one lift of a base closed face and F and τF are disjoint.

It remains to consider a first edge in the reduced off-rim edge pool of a single block, and a second edge in the same or any other reduced off-rim block or anywhere on the rim. The disjoint support paths tile F, so rotation of index origin brings the first block to offset zero and the other to offset 6j, j=0,…,10. The search includes both local reflections of each block, both choices A/B (never two distinct A blocks), and both endpoint bijections. It includes **every** rim edge, including the eleven inter-block edges. Purely local rotations are reconstructed from coherently oriented facets. If a block is reflected, all its face orientations reverse with the coordinate reversal, so all face wedges are read with a single consistent orientation of S.

For each test retain only F and the pertinent one or two entire clusters, including cells not used by D. Reject any candidate for which the subgraph distance between paired endpoints is <e. Next, fix the two endpoint pairs, propagate confirmed known-vertex pairs using the reversal of the cyclic order at a cubic vertex under τ, and reject inconsistencies, any known pair on F×F, or a known pair of subgraph distance <e. A known neighbor and its image fix the alignment of the two 3-element cyclic orders: positions after the known neighbor must map to positions before the image neighbor. At a named vertex with just two named neighbors, there is only one missing slot, and its position follows from the oriented face wedge already present. If the image of a matched named neighbor is not in the local neighbor list, it can occupy the missing slot *for this alignment only*. In particular, unlisted neighbors can be other listed vertices or can coincide with unlisted neighbors elsewhere: **the checker neither equates nor differentiates unknown identities**. It discards every forced pair with an unknown position and never uses a placeholder as an actual vertex identity. Thus this is a necessary test only, an overapproximation; every actual ambient τ passes all rejection tests. Extra ambient edges cannot create a false rejection by distance (subgraph paths provide upper bounds).

For e=33, out of 3,264 endpoint-distance candidates, only 114 counted tests survive the reversed rotation constraints. Every one pairs the off-rim edge 6–10 of a type A block to a rim edge. These counts include repeated rim tests with different optional other blocks and are not counts of ambient embeddings. The witness uses no such edge. Hence D and τD are disjoint, and D projects injectively to a contractible 128-cycle. The e≥33 proof also works without assuming finite e. Finally, when e=32 the shortest essential cycle already has a power-of-two length. This completes the stated conclusions.

### Reproduction

Run `bash check.sh | diff -u REPLAY.log -` from this directory (Python 3, standard library). audit.py independently checks the arithmetic and the two explicit routes; rotations.py checks the entire finite edge-pair residual. This checks the new finite lemmas; it does not rerun the original HK integer programs or formalize the topological arguments.
