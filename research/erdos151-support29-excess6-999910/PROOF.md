# No selected support-29 core has exceptional degrees 9,9,9,9,10

Use the same K4-free order-62 ambient graph, maximum degree twelve, no-free-13, and edge-minimal triangle-Ramsey core setup as the [pinned support-29 local sieve](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md). For a core of support 29, with four degree-nine exceptions and one degree-ten exception, the surplus is six. This packet excludes that entire roster. No other roster or whole order-62 theorem is asserted.

## 1. Stronger degree-nine restriction and projected exceptional statuses

The exact local refinement uses Δ=6−2(f−8) and reproduces 7/4/19/61/86 chart counts at f=8/9/10/11/12, as in the earlier 9,9,12 packet (manifest 6963f15afde5d71bd2f0bc8d04876925d7a5e35e19a70e06c0a9a1e5b8119d76). In all four degree-nine charts the high slots form an independent set; the h/l signatures are (2,1), (2,1), (2,3), (3,0). Call an F-edge high, mid, or low when its F-codegree is four, three, or two.

Each ordinary high-bearing vertex has exactly two highs, and their two common link-neighbors are both low slots, its two sent bridges. A reciprocal bridge would have two witnesses whose high slots include both its ends, adjacent to each other. Both witnesses must therefore have degree at least ten: ordinary and degree-nine high slots are independent. Here only one such exceptional vertex exists, hence ordinary sent bridges are all nonreciprocal. Since a P-group (two exceptional high parents) contains a degree-nine parent, its size is at most three.

Unlike the earlier 9,9,12 runner, initially specify only H[E], the graph of high edges induced on the five exceptions. A zero in that bit word means only “not high,” not “nonadjacent”; mid and low exceptional edges remain possible and are accounted for respectively at chart closure or as ordinary incoming bridges/spare lows. When an actual P-group on a pair of exceptional parents is present, its two parents are forced F-nonadjacent. Every pair of high neighbors of a degree-nine center is also forced F-nonadjacent, exactly as the chart permits. Canonicalize the exceptional high masks only under permuting the four degree-nine labels, leaving the degree-ten exception fixed. The independent status verifier obtains all such orbits by direct enumeration and checks exact equality of the replay words, including empty projected extensions.

## 2. Exhaustive high bounds and all subsequent completions

No triangle can consist of three high edges: any triangle on the exceptions has at least one degree-nine vertex, whose high slots are independent. Thus the runner initially considers only triangle-free masks on the five exceptions. For each high edge in H[E] the high degrees of its two endpoints sum to at most five. Sum over edges to get Σd²≤5x, and use Cauchy–Schwarz (2x)²≤5Σd² to get x≤6. This restriction is only on high edges, not on triangles using mid/low exceptional edges.

Let r be the number of degree-nine exceptions having exactly two high slots. Each such chart has at least one common low neighbor of its two highs. Count one such low as an additional sent bridge for each of these r exceptions. If two designated bridges, now possibly sent from exceptions as well as from ordinary vertices, were the same edge, each end would be a sender and the same two witnesses would be high adjacent to both ends. This would force two distinct centers having adjacent high slots. Only one vertex of degree at least ten exists, so this is impossible. Consequently L≥B+r, even though the grammar still enumerates these exceptionally sent edges as spares rather than fixing their receivers at the high stage.

Let x count high edges internal to the exceptions; classify other high-bearing vertices by P,Q,R as before (two, one, zero exceptional high neighbors). Then
```
H = 2P + 3Q/2 + R + x,
2P + Q + 2x ≤ 22,
B = 2(P+Q+R),           B+r ≤ L ≤ H,
H−L ≡ 0 mod 3,  hence Q/2 + R + r ≤ x.
```
The high capacity is 3+3+3+3+10. The number B counts distinct ordinary sent bridges. Low count and congruence follow as in the pinned theorem and the surplus-six predecessor; crucially B does NOT count any unknown exceptional low unless explicitly realized as a sent ordinary edge, which cannot be internal to the exceptions. With x≤6 there is at most one R-only cycle, as all ordinary high-only cycles have length at least four. Every other high component in the ordinary Q/R graph is a path with Q endpoints and R interiors. Enumerate all path-size lists in nondecreasing order, and all degree-feasible exceptional labels at Q endpoints; sort endpoints and equal-length paths lexicographically, preserving every topological type up to relabeling. Enforce chart-admissible high-degree sets for the exceptions. Same-parent adjacent Q endpoints at a degree-nine center are impossible by high-slot independence. In particular a P-type may share its high pair with another degree-nine center without there being any reciprocal edge; the sealed source does not prune such sharing.

The packet grammar and exact signed typed completion are as in the 9,9,12 source, except that any low not sent by an ordinary vertex counts in the spare graph, including a low wholly inside the exceptions. Unknown mid edges are allowed in the typed completion. Thus the high-only projection does not omit either low or mid statuses. For each L, add all ordinary bridges/forced witnesses and every simple spare graph of specified degrees. For seed-width accounting, put u=P+Q+R; the displayed bound gives u≤11. Then H=u+(sum exceptional high degrees)/2 and the anonymous extra low-bearing vertices number at most L−u≤11 as they each consume at least two low incidences. The total seed width is at most 27. The exact completion limit is 29.

Before running the global completion, use an additional necessary test specific to the four degree-nine rows. At an h2 degree-nine vertex, the l1 row sends its lone low bridge, and the l3 row sends exactly two of its three lows to the common neighbors of its high pair. These own bridge edges cannot occur as incoming ordinary bridges, by the same no-double-send argument used for counting. Thus its packet must reserve at least one or two incident spare edges, respectively. For each marked spare neighbor we also test whether it could be such an outgoing low: it may have no already forced nonedge to either prescribed witness and no other already forced common neighbor. If two outgoing lows are needed, they must be nonadjacent to one another (in the triangle-free link they share a high neighbor). This filter is only necessary; an allowed candidate cannot cause an exclusion by itself.

Degree-preserving exact signed isomorphism may permute the four degree-nine labels and fixes the degree-ten label. Exact pairwise signs and chart degree domains must agree (color refinement is only a bucket). The first eleven masks use the original typed completion. The remaining masks use the same completion enhanced with an exact local feasibility test on the known neighbors at each still-open exception having at least five known neighbors. Every known edge not marked high or low must be mid, since the seed exhaustively marks every high and every low. An injection into the degree/h/l-compatible chart must respect the known neighbor types and signed adjacencies. This test may reject a partial branch only when no such local injection exists. Memoization is indexed by the center degree and h/l counts, the ordered exact neighbor types, and the full ordered signed adjacency matrix among the known neighbors, so an equal key has the same injection problem and chart domain. Mode 0 also propagates any forced positive common neighbor when an endpoint is saturated and the allowable witness set attains the required bound; mode 1 omits that positive rule. Both reconstruct the 21-vertex Fano flag graph from its induced 19-vertex restriction as a positive exact completion control.

## 3. Exact receipt

Independent `roster.js` enumerates all 1024 exceptional high masks, finds 388 triangle-free labelled masks, and canonicalizes them under all 24 degree-preserving permutations. It verifies the exact set of 35 canonical masks in each packet mode and each completion mode (not just counts), that the packet digests and counts agree between the two orders, and the complete terminal summary below. In the main runner the complete lists of signed words, not just their digests, also agree between packet orders.

```
mode 0 high skeletons 34719 signed words 2355889 nodes 22172587 width 24 cap prunes 0 closed smaller 0
mode 1 high skeletons 34719 signed words 2355889 nodes 31877821 width 24 cap prunes 0 closed smaller 0
signed isomorphism representatives 670862
PASS independently matched 388 labelled triangle-free high masks and all 35 degree-preserving projected orbits
```

Node v24.22.3:
```sh
set -euo pipefail
sha256sum -c SOURCE.sha256
unset MODES NOCOMPLETE STATUS SKIP
node control.js | diff -u REPLAY.log -
node roster.js < REPLAY.log | diff -u ROSTER.log -
```

This excludes only the exact support-29 roster (9^4,10,8^24) under the stated ambient conditions. The graph reduction and finite computations are not end-to-end Lean. Other surplus-six profiles and order 62 remain outside this result.
