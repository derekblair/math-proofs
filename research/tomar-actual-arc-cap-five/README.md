# At most five subplanes in an actual order-12 arc core

The antecedent bound of six uses Tomar's necessary conditions for a hypothetical projective plane of order 12 containing a subplane of order three. This packet excludes the six-subplane case. Thus the 40-point maximal arc then contains **at most five** order-three subplanes. This is an upper bound conditional on that plane-and-subplane hypothesis; it does not decide existence, or strengthen the abstract sharp-eight bound without any auxiliary orthogonality condition.

## Profiles and label charts

A point's depth is the number of selected subplanes containing it. Its membership label is their subset of the six plane names. Labels of size at least three are unique because no line is shared by three planes. For every ambient line the six membership counts are each one or four. Hence a line's depth sum is six plus three times its number of containing planes. Two selected planes share one line; in each there are five distinct matched lines and eight unmatched. A point of depth r in a selected plane is on 5−r of its unmatched lines.

weights.py examines all 1,287 eight-line subsets of PG(2,3). The point-depth and matched-line profiles identify three local shapes:

| Shape | Point counts at depths 1 through 5 | Matched lines, by their point depths |
| --- | --- | --- |
| A | (1,6,4,2,0) | 2244 once, 2334 four times |
| B | (2,3,7,1,0) | 2334 three times, 3333 twice |
| X | (0,8,4,0,1) | 2235 four times, 3333 once |

Each weighted membership count at depth r must be divisible by r, every matched line depth multiset pairs up, and local counts cannot exceed global counts. The test also bounds zero pairs: any line through two zeros has other depths (1,5), (2,4), or (3,3); it cannot have three zeros. A (1,5) or (2,4) partner point pair cannot be reused, and for (3,3) each depth-three label has at most one complementary label. Thus C(n₀,2) ≤ n₁n₅+n₂n₄+floor(n₃/2) where nᵢ counts global points of depth i. After these tests, only A^6 and A²B⁴ are possible.

Every matched 2244 line contains two points with membership precisely its selected plane pair. A 2334 line contains one such point; a 3333 line contains none. The singleton labels follow directly from the corresponding local shapes. Depth-three labels are exactly the triples of plane names not used by depth-four labels, since no such triple can repeat and in both cases n₃ + 4n₄ = 20.

- **A^6.** The 2244 pairs form a perfect matching of the six A-members. There are three depth-four labels and each plane name appears in exactly two. The complements of those labels form a perfect matching. A 2244 pair is wholly included in two depth-four labels, so its endpoints must lie in one complementary matching pair. Thus the complementary matching is exactly the 2244 matching. The depth-four labels are the unions of two of its parts, and the eight depth-three labels are its transversals. The depth vector is (5,6,18,8,3,0). Up to plane relabelling this yields one chart.
- **A²B⁴.** The two A-members are joined by the unique 2244 line. Only the four B-members have 3333 lines, two each; the 3333 graph is a 4-cycle on the B-members. Both depth-four labels contain both A-members, and the remaining two points of each partition the B-members into two pairs. Those pairs cannot be 3333 edges, so are uniquely the two diagonals of the B-cycle. The remaining plane-label triples determine the twelve depth-three labels. The depth vector is (4,10,12,12,2,0), again giving a unique chart.

chart.py independently reconstructs the two label multisets and verifies their literal solver input files.

## Zero-pair normalization

The ambient candidates are exact covers of the 780 point pairs by 4-sets. A 4-set's six label-incidence counts must each be one or four, with at most two four-counts. This is equivalently that the point membership union contains all six labels, and all six pairwise intersections of point labels are identical with size at most two. Conversely any exact cover using such 4-sets is a Steiner 2-(40,4,1) design with all six prescribed subplanes.

In **A²B⁴**, six pairs of zero points must use all six available complementary partner pairs: two (2,4) pairs, one for each depth-four point whose complementary depth-two label occurs only once, and all four (3,3) reciprocal pairs. Of the twelve depth-three labels, the four pure B triples have complements containing both A-members and one B, hence used by a depth-four atom. The other eight pair up. Thus preplace all six zero-pair lines. The six partners are distinct, and S4 on the four zeros acts freely on assignments, giving 30 possible representatives. The first engine tests all 30 separately. To further reduce duplicates, for each repeated nonzero membership group, fix all uniquely labelled anchor points and sort the group by its vector of line profiles to those anchors. Profiles are sorted point membership labels of the lines, not point identities; hence the vectors do not change when other duplicate groups permute. At partial cover states we reject an out-of-order comparison only after all its earlier coordinates are assigned and equal. An unpartitioned second enumeration uses a single best discriminating anchor for each group, including zeros, instead of preplacing the six lines, and gives the same cover and failure-count totals.

In **A^6**, there are ten zero pairs. The available partners consist of six (2,4) pairs (three depth-four atoms each with two repeated complementary depth-two atoms) and four (3,3) reciprocal pairs of transversal memberships. Thus all ten must be used. A given depth-four point's two zero pairs must be disjoint because their lines already share that point. Fix one distinguished depth-four atom and assign its two partners to zero pairs {0,1} and {2,3}. This is safe by permuting the five zeros. Sort the two twins in each other group by their respective zero-pair indices, and quotient by the residual swaps within the two distinguished zero pairs. This gives 348 cases, checked independently in eight shards.

A stronger quotient additionally exchanges the distinguished two zero edges, with their two interchangeable depth-two atoms reordered, and acts using the 16 chart automorphisms that stabilize the distinguished complementary matching part. These are independent flips inside the three matching parts and optional exchange of the other two parts. Combined with the eight zero actions preserving the unordered two edges, the exact marker assignment comparison leaves 27 possibilities, all checked. Such relabelling can change the chosen base subplane, but a genuine plane must pass the necessary test at *every* base subplane, so rejecting a normalized chart using a fixed single base remains valid.

## Necessary gates and exact results

For each ambient cover, first test the thirteen individually orthogonal auxiliary resolutions of one fixed selected subplane; a completion needs every one of these by Tomar Corollary 3.2(i). This enumerates each eligible 9-colored point-disjoint transversal of triples on the 27 exterior points and solves a complete exact cover of the retained 81 triples. If all thirteen pass, span each possible subplane from a line and a point off it, with pair closure; reject when a line belongs to three distinct subplanes. Every actual order-12 arc under consideration obeys that global cap by Tomar Theorem A. These tests are weaker than testing all subplanes or all simultaneous compatible auxiliary resolutions.

| Chart and normalization | Exact nodes | Ambient covers | Pass all 13 single-line tests | Of those, violate global cap |
| --- | ---: | ---: | ---: | ---: |
| A^6, 27-pattern quotient | 2,341,699 | 166,656 | 1 | 1 |
| A^6, 348-pattern quotient | 13,336,552 | 1,017,856 | 2 | 2 |
| A²B⁴, 30 zero patterns | 5,359,696 | 404,224 | 1 | 1 |
| A²B⁴, one-anchor sorting | 12,327,319 | 404,224 | 1 | 1 |

The two literal near-miss controls independently pass the thirteen first-point orthogonality checks yet exhibit a single actual line in three distinct fully checked subplanes. Run controls.py to verify them without the C++ enumerator.
Integer statuses 0 through 12 denote the first failed support in the chosen traversal; 13 denotes passing all orthogonality checks but violating the global cap; 14 would mean passing both gates and never occurs. Cover counts are for the specific normalization, not asserted to classify nonisomorphic designs.

## Replay and sources

Run weights.py and chart.py with Python 3.10+, then replay.sh with GNU g++ C++20 and POSIX xargs. It uses no external math software, time or node limit. All proof layers above the finite enumeration are written combinatorial arguments, not claimed fully formalized in Lean. The companion sharp abstract bound includes separate ordinary Lean arithmetic and sharp selected-family kernel checks.

T. S. Tomar, [*Subplanes of order 3 and maximal arcs in projective planes of order 12*, v1](https://hexagonmath.org/2611.00389v1), Theorem A, Corollary 3.2(i), and Section 7. The order-12 implications of orthogonality and the global cap are imported. No absolute priority claim is made.
