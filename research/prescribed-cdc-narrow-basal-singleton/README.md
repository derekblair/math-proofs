# Every narrow six-mark basal profile has a clean singleton

Let a rooted trivalent marked tree have all six labels, an exact normalized load profile of width at most 256, and no pure pair period. If **both child supports at the root are proper**, at least one label has a label-closed singleton clade (a physical away subtree containing only that label and all of its occurrences).

This theorem covers all possible overlaps of two proper child supports. The no-period hypothesis is local and refers to the actual normalized set, not a filtered approximation. No ambient robustness is used in the proof. The word *basal* is essential: a full-support child plus a proper off-arm is not covered. We do not claim that the clade survives an arbitrary later unary suffix, or that all narrow combs have been eliminated.

The combination with the previously proved narrow-comb necessity is structural: in any six-mark noflow with at least two common-core branch sites, its narrow full-support comb arm has width at most 256. Following its unique full child down to the first full-support fork cannot increase width, and no descendant can have a pure pair period. The theorem therefore gives a clean singleton in that physical **basal seed**. Contract its actual mono clade to one leaf, preserving both exact colour profiles and all original paired cuts. A complete narrow-comb search may insist on this genuine unique token in a basal seed, but not on any fixed label remaining clean during its suffix.

## Why these are all cases

Call a mark dirty if it is not clean. A mark occurring in both child supports is automatically dirty at the parent. An exclusive mark is clean in the parent exactly when it is clean in that child. Thus if the parent is completely dirty, every exclusive mark in either child is dirty in its own profile. Dirtiness is detected exactly by a scalar zero in the singleton load projection, as proved by the exact cap-two recovery theorem. A pure pair period persists through either palette rotation, addition, and union, so every descendant of a K-free arm is K-free. These observations concern actual states; no dominance replacement or global robustness assumption is used.

Two proper supports whose union has size six have these possibilities:

    overlap 0: 1+5, 2+4, 3+3;
    overlap 1: 2+5, 3+4;
    overlap 2: 3+5, 4+4;
    overlap 3: 4+5;
    overlap 4: 5+5.

The first three split classes at overlap zero are elementary or verified with exact support-three data. The overlap-one computation is included, with closed pointed support-five data up to width 64. We then re-use that small exact catalogue in all higher-overlap cases.

## Exact pointed fibre spectra

The normalized stem has load A. A fork's two orientation products recode its child profiles by (L,R) and (R,L), with L=(A B), R=(A C B). With disjoint child supports they are disjoint Cartesian sets, because the two support totals are (B,C) and (C,B). The parent width is 2 n_X n_Y.

If the shared support has size r≥1, omit one shared coordinate. The omitted value is forced by the sum of all other loads, both in each recoded child and in the parent. For each child, group its loads by the colour tuple on its exclusive markers. For each tuple a keep two exact occupancy sets L_X(a), R_X(a) of colours on the other r−1 shared coordinates, under its L and R recodings respectively. These occupancy sets lie inside a fixed additive Klein-group power of size 4^(r−1). For a pair of exclusive tuples a,b, the exact parent retained-shared occupancy is

    [L_X(a)+R_Y(b)] union [R_X(a)+L_Y(b)].

Distinct exclusive tuple pairs are disjoint; sum the occupancy cardinalities. It is enough to record the multiplicity of each paired occupancy type, independently for each child, because matching uses only the full exclusive tuple index of that child's own two orientations. This *pointed fibre spectrum* retains all correlations within one orientation fibre. It does not multiply incompatible coordinate marginals. With r=1 it specializes to 2 n_X n_Y minus the product of the two exclusive-orientation intersection sizes.

For absolute versus relative permutations: in 4+4 both operands are from the complete **labelled** support-four set, so we can fix the exclusive and shared frames. In 3+5 and 4+5 the left label frames are already complete. On the support-five right choose all possible exclusive labels among the dirty ones and each permutation of the shared labels; the order of exclusive labels only relabels tuple bins. In 5+5 we can choose one order of the shared labels on the left, since arbitrary simultaneous relabeling preserves width, but must enumerate the full relative shared permutations on the right. Both choices of exclusive label are independent and complete.

## The fourfold gate for small support-five data

If X has just one exclusive marker and it is dirty, its supported scalar colours at that coordinate are either {0,B,C} or all four. The two recodings therefore give {0,A,C} versus {0,A,B}, or both all four. For a fixed Y exclusive tuple b, let s,t be the sizes of its two orientation fibres. If both are nonempty, at each common exclusive scalar value of X the union has at least max(s,t) points: fixing any one X entry yields an injective translate of the corresponding entire Y fibre. At the two unique scalar values there are at least s and t respectively. Hence in the three-colour case the count is at least s+t+2 max(s,t) ≥2(s+t), and with four scalar values it is at least 4 max(s,t) ≥2(s+t). If one orientation fibre is empty, the other has at least three scalar classes and gives the same lower bound. Summing over b gives total parent width at least 4 n_Y. This argument works at **any** positive overlap size. Ordinary Lean verifies these arithmetic inequalities.

Consequently if a completely dirty width≤256 fork has a support-five child, it is sufficient to consider support-five widths≤64: the other child has exactly one exclusive mark, which is dirty. At 5+5 this holds on both sides. The fully exact support-five cutoff catalogue closes with 1,042 S5 orbits, 85,110 literal profiles, 503 full-support orbits, and no full-support state with four dirty markers. The independent rowwise proof checks 40,984,517 actual relative fork transitions. K pruning here is sound inheritance on exact states only. The proof checker uses no size-growth optimization besides monotone truncation.

## Exhaustive cases and controls

Disjoint 1+5 has a clean singleton, and disjoint 2+4 has one in the K-free support-two branch. Completely dirty disjoint 3+3 has width at least 288 (each K-free support-three child then has width≥12); a literal K-free disjoint fixture attains 288. Overlap-one 2+5 is impossible because the width64 support-five side would have four dirty exclusives. Overlap-one 3+4 has minimum 384 among its pointed coefficient pairs, Lean-checked.

The higher overlaps give the exact minima below within the exhaustive required cutoff domains. They are lower bounds on the actual completely dirty fork cases; no claim is made that every minimum has a K-free parent witness.

| Child support sizes | Overlap | Left/right pointed spectra | Exact minimum width |
|---|---:|---:|---:|
| 3+5 | 2 | 33 / 61 | 420 |
| 4+4 | 2 | 2390 / 2390 | 500 |
| 4+5 | 3 | 6918 / 2070 | 550 |
| 5+5 | 4 | 901 / 15085 | 572 |

Independent Python reconstructs each complete spectrum family from the actual loaded point sets and cross-checks 32 literal full-profile products in each case. An alternate C++ byte-scatter XOR implementation reproduces the four rectangle minima with respectively 2,013, 5,712,100, 14,320,260, and 13,591,585 comparisons. All comparisons are exact integer products of attainable occupancy sets. The separate general theorem remains unresolved beyond this basal restriction.

Run ./replay.sh with Bash, Python 3, a C++20 compiler, and Lean 4.27. It regenerates all data from local source, including the independently closed support-five width64 catalogue. Lean checks the marker-size arithmetic and threshold gates; full graph geometry and spectrum coverage use the written proof and independently executable checks, not an end-to-end kernel proof.
