# Rank obstruction to generalized rooted two-hub good-lift parity

This note concerns detection of an arbitrary nonempty subset of nonplanted Hamilton cycles modulo two, not the parity of the set of all alternates and not Sheehan's conjecture itself. We obtain an explicit simple 4-connected quartic on 24 vertices with 16 known distinct nonplanted cycles whose incidence vectors across ALL common rooted cut/anchor rows sum to zero. There are arbitrarily large 4-connected examples with exponentially large rank defect on a selected family.

## Local four-cycle rectangle

Use tips 0,...,11. Planted red H is the numeric cyclic order. Planted blue F is the Hamilton cycle in order (7,5,1,11,2,8,3,9,0,10,6,4), disjoint from H. Three disjoint exchanges from the blue cycle are:
- A: remove blue (8,2),(9,3), add red (8,9),(2,3).
- B: remove blue (10,0),(11,1), add red (10,11),(0,1).
- C: remove blue (6,4),(7,5), add red (6,7),(4,5).

For the four choices A, AB, AC, ABC the resulting cycles K_i and all their complements F_i' are Hamilton. Literal K_i (start 0) in that order:
1. (0,9,8,3,2,11,1,5,7,4,6,10)
2. (0,9,8,3,2,11,10,6,4,7,5,1)
3. (0,9,8,3,2,11,1,5,4,7,6,10)
4. (0,9,8,3,2,11,10,6,7,4,5,1).
The complements in compatible orientations:
1. (0,1,2,8,7,6,5,4,3,9,10,11)
2. (0,11,1,2,8,7,6,5,4,3,9,10)
3. (0,1,2,8,7,5,6,4,3,9,10,11)
4. (0,11,1,2,8,7,5,6,4,3,9,10).
All K_i and H use both cap edges (8,9) and (2,3). Deleting both caps splits each into exactly two spanning paths with same endpoint pairing (8,3)|(2,9).

In fixed cyclic F orientation, label its edge masks by F order beginning edge 7→5. The common blue edges in each F_i' consist of two sign classes: oriented same way as F, or opposite. Up to reversing the companion orientation they are, respectively, (80,0),(80,260),(1105,0),(1105,260). Write A_0 for mask 80, C_0 for 1025, B_0 for 260, so 1105=A_0∪C_0. These masks are checked from literal cycles and supports, not assumed.

Consider this shore as a remote block (no root) in the broadened two-hub construction. The planted row has only cuts of original F, must cut F at least once, and each b-anchor is the head of its cut in one common F orientation. Indeed to make the planted blue tree each path of F minus cuts receives exactly one anchor, and in the contracted cut cycle this forces a coherent cyclic orientation. A chosen K_i can be good in that remote block iff it uses none of the cut edges D and its blue companion paths each receive one b-anchor. Because F_i' is one Hamilton cycle, this is iff D is contained in ONE of its two sign classes. The two classes are disjoint and D is nonempty, so their indicators add over GF(2). Reversing F's chosen orientation just interchanges classes. Thus the sum of the four column entries for EVERY remote row is
1[D⊆A_0]+1[D⊆∅]+1[D⊆A_0]+1[D⊆B_0]+1[D⊆A_0∪C_0]+1[D⊆∅]+1[D⊆A_0∪C_0]+1[D⊆B_0]=0.
For D empty none is a physical tree, still giving zero. Equivalently the four polynomials are a rectangle in the basis ∏_(e∈S)(1+z_e). The 12-tip remote exact rank on these four columns is 3 (literal subset enumeration).

## A genuine 4-connected global rank obstruction

Take two copies of the local graph with the two cap edges deleted (second copy labels offset 12). Add four red seam edges (8,14),(9,21),(2,20),(3,15). Its degree is four everywhere, no duplicated edges, and the two local endpoint pairings transported by seam matching differ. Hence gluing any of the local two-path covers across seams yields a single Hamilton cycle. In particular gluing H in both copies gives the planted H_glob, and the product of the quartet in each copy gives sixteen distinct nonplanted Hamilton cycles. All seam edges are used by all these cycles and are red; both planted F_glob and each of the sixteen complementary 2-factors are entirely blockwise.

On any rooted row s belongs to one block. If sr crosses the seam, it is forced used by every one of the sixteen; any good state then always uses sw as its unused root cut, which is in s's block (a attaches on blue to w). If sr lies inside s's block, both root edges lie in the block. The good test on the other block is therefore exactly the unrooted predicate above. The a leaf and the sole special blue anchoring at s affect only the rooted block. Every row on the sixteen columns is a tensor product of the rooted block row and the remote block row. Since the sum of the four entries of each remote row is zero, the sum over all sixteen columns vanishes for every root, red direction, blue direction, ordinary and adjacent cut choices, and planted-consistent anchors. This is not just a duplicated-column obstruction. A sample subset of rows realizes rank 15, the universal upper bound on these sixteen columns from their one proven dependency.

Global graph is 4-vertex-connected: exact replay checks all 2,024 triple deletions connected (implies all smaller deletions connected as any disconnect survives deletion extension avoiding one vertex on both sides). It has a nontrivial 4-edge cut along the displayed seam, so no connectivity stronger than vertex-four claimed.

## Arbitrarily many blocks and exponential kernel

For any q≥2 arrange q copies on a cyclic doubled seam ring: each shore has left ports {2,3}, right ports {8,9}. Its common paths pair 2–9 and 3–8. Connect right ports of each module to left ports of next; preserve those two tracks except on one seam where the matching flips tracks. Then every product choice yields one Hamilton cycle (a track swap after one lap), using all seam edges. Local literal checks: all 66 double removals leave intact connected shore; under all 220 triple removals, every surviving component contains a surviving port (only four triples internally disconnect). With at most two removals per block all blocks remain connected; at most three seams can fail because every boundary vertex is in only one seam edge, and the doubled macro cycle has edge connectivity four (q=2 has four parallel macro edges). If all three removals occur in one block, all other modules remain connected along the remaining macro path, and every surviving component of the affected module has a live seam to another block. This proves 4-vertex-connectivity of the entire family.

Fix the product family of 4^q nonplanted Hamiltons. Let U be the three-dimensional GF(2) remote row space on the four local columns. Every global row belongs to a tensor subspace with one rooted factor in GF(2)^4 and all other factors in U, although the rooted factor may depend on which neighbor its seam points to. Sum over all possible rooted factors. Split GF(2)^4=U⊕W, dim W=1. The sum is supported only on the all-U factors and those with exactly one W, so rank is at most 3^q+q·3^(q−1). The subset-parity kernel dimension is at least 4^q−3^q−q·3^(q−1). Any vector in it selects a genuine set of actual Hamilton alternates, not formal fake states.

## Every local XOR-valid root is visible for its alternate, despite the rank obstruction

Previous joint visibility proof (cut-graph forest) also works when K uses sw but not sr. Then the blue companion's distinguished cut is sr at s, while planted F's is sw. Regard original F(s) and new F_K(s) as two already-covered cycle nodes of the shared-blue incidence multigraph. Choose an inclusion-minimal edge set covering all other cycle nodes. It is a forest and cannot connect the two already-covered nodes: on a path joining them, its first edge can be deleted without uncovering any required vertex (the next vertex has its second path edge, or is the other already-covered node). The orientation constraints on the forest now prescribe separate component bits so head(sw)=head(sr)=s. Distinct blue edges selected as shared cuts may meet the distinguished cut, harmless for the oriented head rule (one head per surviving path, including singleton). Generalized rooted graph then sees both H and K in the same row. The case K uses sr is the earlier common distinguished edge proof. If k≥2, every K shares some red edge since F itself is not Hamilton, so shared-blue intersection has no isolated cycle nodes except a possible already-covered one, also harmless.

Thus all column pairs are separated for k≥2. For two noncomplementary cycles, some rooted local XOR differs: if equal at every red×blue incident pair then at each vertex their membership difference is constant among all four incident edges, hence global membership difference is constant on connected G, making cycles equal or complementary. If XOR differs, choose that root; the XOR-valid one can be made good and the other cannot. For complementary cycles, take any jointly visible planted/one-cycle row; some other original blue component must be cut since k≥2, and all such blue cuts unused by one cycle are used by its complement. The complement cannot be good there. This does not imply linear independence; quartet product obstruction specifically shows failure beyond pairwise distinguishability.

Exact replay: `replay-two-hub-rank-obstruction.cjs` verifies 8,190 remote cut subsets and directions with literal trees (rank 3); both orientations of both rooted branches permitted; exact 2,024 global triple deletions; 4,096 sampled literal common lifted rows (714 with sr seam, 200 nonzero on selected columns, rank 15, every sixteen-column parity even). The all-root claim is the tensor proof, not an exhaustive global row census. No Lean or novelty claim. The [fixed-blue-count construction](FIXED-BLUE-COUNT-RANK-OBSTRUCTION.md) shows that the rank defect does not require many blue components.
