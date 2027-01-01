# No dense exceptional graph remains in the four-degree-nine support-29 roster

Let G be a K4-free graph of order 62 and maximum degree at most 12, with no free set of size 13 (a set containing neither an ambient triangle nor an ambient-lone edge). Let F be the selected edge-minimal core whose edges cannot be red/blue-colored without a monochromatic triangle on 29 active vertices, exactly four of F-degree nine and the rest of F-degree eight. The codegree of an F-edge is its number of F-triangles. The argument is relative to the pinned [support-29 local atlas](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), the protected-wing refinement (exclude an F-degree-nine chart if two of its high slots share four link neighbors), and [Seymour](https://doi.org/10.1093/qmath/25.1.303) in their stated triangle-core uses. This source regenerates the seven ordinary and 46 protected exceptional charts; it never assumes the withdrawn Wagner-cone uniqueness. Low, mid and high mean codegree 2,3,4. Denote the four exceptional vertices by E.

The packet reduction below is valid for every exact labelled exceptional subgraph F[E], together with the codegree of each of its edges. Running a finite case is required; merely providing that graph in the source is not a result. The exact result is that F[E] cannot have three or more edges. The previous completed cases with at most two edges then exclude the entire stated four-degree-nine degree roster. Any additional ambient edges on E do not affect the reduction, which prescribes only F[E].

## 1. All possible high skeletons and total low budgets

Every ordinary vertex incident with a high edge has exactly two high neighbors. They are independent, and their two common neighbors in its link are low slots. Call these two low edges its sent bridges; the two high neighbors are exactly the two F-triangle witnesses of each bridge. Let P,Q,R be the counts of high-bearing ordinary vertices with respectively two, one and zero exceptional high neighbors. The P types are indexed by unordered nonedges in F[E]. There can be up to three vertices in each P type in our enumeration: each uses a high incidence at each of two degree-nine parents, whose high caps are three. We do not require a prior exclusion of groups of size three.

A bridge sent in both directions is called reciprocal. The two witnesses of a reciprocal see adjacent high slots, which is impossible at an ordinary witness. Thus both witnesses are exceptional, and the endpoints are P vertices of the same type. Conversely an edge between P vertices of the same type has both common high parents as witnesses, and so is reciprocal. Since three high slots at an exception induce at most one edge, there is at most one reciprocal per P type; if one is selected, its first two vertices are its endpoints up to relabelling. Two reciprocal types are disjoint pairs of parents, since overlapping types would together use at least four high incidences at their shared parent. Let d count marked reciprocal pairs.

Write x,k for the numbers of high and low edges internal to E. Set H,L for the total high and low F-edge counts. The number of distinct sent bridges is Bs=2(P+Q+R)−d, disjoint from the k internal exceptional lows. The following hold:
```
H=2P+3Q/2+R+x,   2P+Q+2x≤12,
Q even,   Bs+k≤L≤H,   H−L≡0 mod 3,
Q/2+R≤x+d−k.
```
The first line counts high incidences, distinguishing ordinary and exceptional ends. The bound L≤H follows from the pinned Seymour argument. The congruence follows from 2L+3(#mid)+4H=3(#triangles). In the high graph induced by Q and R, degree is one at Q and two at R. That graph is a union of paths and cycles; each path has a pair of Q endpoints and only R interiors, and every cycle comprises R vertices and has length at least four by ordinary high-slot independence. There can be at most one cycle: x≤5 (K4-free on four), d≤2, hence R≤7. The bound also gives P+Q+R≤6+d−k≤8 and H≤12+d−k≤14.

Enumerate P sizes 0–3 on every nonedge of E, and any exact disjoint selection of size-at-least-two P types as reciprocal. Enumerate Q and every distribution of the bounded R budget among its Q/2 paths and its possible cycle. Give each Q endpoint any exceptional parent, with path endpoints ordered by parent label (path reversal); group paths by length and then ordered pair of endpoint labels (path-component permutation). A cycle is anonymous except for its length. Trying every number of high/low exceptional edges and their positions is accomplished by looping over 2/3/4 assignments to internal exceptional edges and skipping a word only if one of the automorphisms of the exact untyped F[E] makes it lexicographically smaller. Those automorphisms are enumerated by explicit four-vertex adjacency-preserving permutations. These relabellings preserve degree, the applicable local charts, and all codegrees.

This creates every necessary marked H skeleton; all unlisted H edges are prohibited. Mark the prescribed E-internal low and mid edges and the selected reciprocals. Prescribe the other within-group P pairs as nonedges, and the two high neighbors of an ordinary vertex as nonadjacent. At a degree-nine exception with exactly three marked high slots, reject two prescribed internal adjacencies in that slot triple. If exactly one is prescribed, the others must be nonedges. These are direct consequences of the literal ordinary/exceptional atlases. Finally choose every exact spare count s=L−Bs−k≥0 with L=H,H−3,H−6,etc. In particular s≤7.

## 2. Necessary local receiver packets

A packet for a named vertex is a subset of the ordinary high-bearing sources sending it an additional nonreciprocal bridge, and an incident spare-low count t between 0 and s. An ordinary source has residual total two, or one if its reciprocal is already marked. A packet cannot include its target as source, a source already edge-typed to the target, or a source with either a known nonedge to the target or a witness known not adjacent to the target. At a fresh ordinary target there are no fixed signs. For an exception the number of low slots is the count of incident exceptional low edges plus incoming packet size plus t. For a named ordinary source it is two sent bridges plus incoming packet size plus t. At a fresh vertex it is just the packet count plus t. The latter is even and at most four by the no-high atlas.

Collect all already known neighbors, incoming sources, and both witnesses per incoming bridge. A named neighbor in H must occupy a high slot, and nobody else can. A named neighbor in L (including an internal exceptional low) or an incoming source must occupy a low slot. A known mid neighbor must occupy a mid slot. Honor every known sign among the collected labels. For a reciprocal or incoming source, its low slot has edges exactly to its two high witnesses among the collected labels. In particular, an internal exceptional low edge is typed low but is not given the artificial witness constraint for ordinary bridge sources. At a named ordinary source, incoming packet slots cannot be its own outgoing bridge slots (the common neighbors of the two high slots), because an actual reciprocal has already been explicitly marked. Test exact injections of this partial signed link into each literal chart of the required h/l type. Both modes enumerate all such injections: one places highs first and enforces the own-bridge condition during injection, the other reverses label order and tests it at the end. Thus every actual packet passes both; they must produce the very same eventual signed words.

## 3. Enumerating all marked low traces

Choose any passing packet at each fixed vertex, decrementing source capacities. Repeat with anonymous additional ordinary targets until all remaining capacities are consumed. Always use a packet containing the least active source. Packets containing that source can be taken in nondecreasing table order until its residual capacity vanishes; this simply relabels anonymous receivers, without forbidding repeats. When all bridge capacities are depleted, add further anonymous ordinary vertices of spare degree two or four, trying all partitions of the residual spare-degree sum into those numbers. They have no other lows or highs. All other unnamed vertices are Wagner (all mid). There are at most 12 fixed vertices and at most 14 additional vertices in a seed: at most eight ordinary high-bearing vertices were fixed, and each additional marked vertex has at least two low incidences out of the total at most 28. Hence these masks fit below 29 bits without truncation.

For every packet insert its bridge and its two witness adjacencies. Reject inconsistent signs or a bridge already typed low, mid or high. The two targets of a source are distinct and nonadjacent by link triangle-freeness. Then enumerate every simple spare graph with the selected incidence degrees, choosing the least unfinished vertex and its missing neighbors in increasing order. Only known typed edges or known nonedges are forbidden as spare edges. A pair known positively just by a different witness assignment remains a legal spare candidate. Now all high and low edges are prescribed, all known exceptional mid edges prescribed, all local chart domains determined, and every surviving real core extends one of the emitted signed words.

The source compares the full sorted signed words from the two packet modes, rather than trusting a hash comparison. For efficiency it groups emitted words by exact isomorphism fixing each of the four exceptional labels. A multicolor refinement (five bit masks: positive, negative, high, low, mid) is used only to select candidates for comparison; exact backtracking tests every permissible one-to-one labelling and all pair signs. No hash-only deduplication. The fixed chart domains depend only on the retained high/low counts and the fixed exceptional roles, so a signed isomorphism preserves their domains and existence of completion.

## 4. Typed completion and controls

The typed chart engine is the one from the high/high adjacent two-edge packet, with the initially fixed exceptional mid signs now passed into it as well. At an open center, enumerate compatible charts and neighbor placements; each new unnamed vertex can take the next label. Known edges, nonedges, and exact types must agree. An automorphism of the chosen chart can be used to reduce the known-slot list to its least orbit representative. Finishing a chart closes the center and fixes every incident adjacency (including nonadjacency to any future vertex) and every adjacency inside its fully known neighbor set. The routine enforces edge-codegree upper bounds, independence of common neighbors, saturated endpoint coverage, and safe negative propagation; completion mode 0 also forces positive common neighbors when the admissible set meets the exact bound, while mode 1 omits that rule. At a terminal state require all centers closed, the target order and the exact degrees/codegrees and total lows. Connectivity of the active core follows by edge minimality: otherwise a noncolorable component alone would still be an obstruction after deleting edges of a different active component. Thus smaller closed states do not hide conforming order-29 completions.

The same full-width completion, in both modes, recovers the 21-vertex Fano flag graph from an induced 19-vertex seed, up to permuting the last two labels. Flags (p,A),(q,B) are adjacent iff q is outside A and p outside B; their links are ordinary all-mid charts. This is an exact positive test of the terminal search and does not imply any cone uniqueness.

This is a written reduction plus exact finite code, not end-to-end Lean. It does not by itself cover any other degree roster, order 62, or Erdős #151 overall.

## 5. All dense exceptional graphs and exact replay

A graph on four vertices with three edges is either a triangle and isolated vertex or a tree, hence a star or a four-vertex path. A graph with four edges is the complement of a two-edge graph, hence a paw or square. A graph with five edges is a diamond; six edges would be K4, forbidden. These are precisely the six tested graph types.

Replay using Node v24.22.3 and Bash:
```sh
set -euo pipefail
unset MODES NOCOMPLETE STATUS
for f in star triangle p4 c4 paw diamond; do
  FAMILY=$f node control.js | diff -u "$f.log" -
done
cat star.log triangle.log p4.log c4.log paw.log diamond.log |
  CHECK_REPLAY=1 node roster.js | diff -u ROSTER.log -
```

The separate small roster verifier exhausts all 4^6 assignments to the labelled K4 edges, with symbols absent/low/mid/high and reject all-present rows. It independently canonicalizes each assignment by explicitly comparing all 24 permutations, yielding 10 untyped K4-free graph types and 210 typed orbits, of which 194 are dense. It compares the actual replay's canonical dense status words to that entire independent set, checks no duplicate, and checks the counts of both packet and completion mode records. The row counts below are totaled across edge-code orbits; no counts are inferred from an interrupted run. All completion modes have zero cap prunes and zero all-centers-closed branches. Both packet orders agree on the full signed words, not just their digests and counts.

| Family | Status orbits | Skeleton rows per order | Signed words | Fixed-E isomorphism reps | Mode 0 visits | Mode 1 visits | Max vertices |
|---|---:|---:|---:|---:|---:|---:|---:|
| star | 10 | 6496 | 531 | 269 | 818885 | 827941 | 23 |
| triangle | 10 | 6496 | 657 | 381 | 18762 | 19548 | 21 |
| p4 | 18 | 11876 | 2436 | 1674 | 569514 | 592232 | 23 |
| c4 | 21 | 6174 | 3942 | 2839 | 1062826 | 1073315 | 23 |
| paw | 54 | 14695 | 1647 | 915 | 232127 | 238138 | 23 |
| diamond | 81 | 9175 | 993 | 824 | 31352 | 32108 | 21 |

The previous disjoint and adjacent two-edge graph exclusions, along with one-edge and independent exceptions, now combine with these six cases. For example, the final disjoint all-high D0 packet was sealed with manifest 1b2c5fadca3d1f719a39609520ef84a35722b4e2fe864fc553a03d2901e15e73 and the adjacent all-high packet with 582ead0af9139318aa2c4a0a4d0f883d5e144fdd41ee5996becf551975efb591, each pointing to the other status packets in that scope. This joining step rules out the exact (9,9,9,9,8^25) core degree roster under the ambient premises. No other support-29 roster, other ambient order, or general Erdős #151 conclusion is asserted here, and the graph argument and search are not formalized end to end in Lean.
