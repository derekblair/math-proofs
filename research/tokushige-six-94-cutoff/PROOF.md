# Tokushige's first six row constraints reduce to 94 columns

This is a computer-assisted reduction, not a proof of the six constraints. In the length class 1 modulo 3 it replaces the earlier [106-column cutoff](../tokushige-six-overlapping-fibers/PROOF.md), removing the four residual lengths 97, 100, 103 and 106. The bounded solving problem is still open.

For a mark in Z/3, its hue in a row is the mark minus the row's color. A neutral block of 3d columns has a marking with exactly d occurrences of each hue in every row. Adding its marking back to a shorter solution increases every histogram count and its center by d, preserving all the bands and the anchored first histogram. The [Lean deletion and reinsertion bridge](../tokushige-six-semantic-lift/LEAN.md) already handles any nonempty neutral block, so sizes 9 and 12 need no change to the theorem. The absence of larger irreducible instances, proved below by analytic steps and an exact finite checker, is still an explicit premise in Lean, as is solvability at the new bound.

## Four rows: a block in every 12 columns

Subtract the first representative row columnwise. Its color becomes zero and the relative columns have 27 types (three ternary coordinates). Three equal types give a neutral triple using each mark once. If exactly two types in a triple are the same, then in any coordinate where the third differs, shifting only the exceptional column changes one of the three initially distinct hues; a neutral triple of this form is impossible.

The checker regenerates all 63 balanced triples on distinct types and all 6,858 balanced six-sets without a balanced triple. It exhausts the remaining distinct supports: translate the three relative coordinates to anchor any chosen type to zero, and enumerate all extensions avoiding the forbidden subsets. Each support uses its minimum numeric mask under translation, and all weight assignments one or two on each retained support are tested, so ties in canonical support do not omit any labeled multiplicity pattern. No support of size 10 survives. The literal matcher checks repeated-position 6-blocks, all 9-blocks, and (when appropriate) the whole 12-block. It explores all marks subject to hue counts in four rows, fixing the first mark to zero by common translation; a complete placement with no count above d has all counts exactly d.

Of 657,164 remaining weighted representatives at length 12, 656,754 have a repeated-position 6-block, 404 have a 9-block afterward, and 6 have a 12-block afterward. Thus every 12 columns contain a neutral 3-, 6-, 9- or 12-block, including any larger instance by restriction. The analogous 11-column run has 727,980 remaining weighted representatives and 72 without any of those blocks. These are canonical-support profiles, not orbits under all permutations.

## Five rows: no irreducible instance of length 33

In a slice where two rows differ by a constant, collapse them to one representative: a marking neutral for the representative is neutral for both, because one hue histogram is a cyclic shift of the other. Thus in an irreducible 33-column five-row instance, the three buckets of every pair difference must have exactly 11 columns each.

Name two rows A and B and slice by t=B−A. For a third row C, the 3-by-3 table in t and u=C−A has row, column, and fixed u−t diagonal sums all equal to 11. If the first row of the table is a, the forced rows are T(t,u)=a(u+t). To see uniqueness, subtract that candidate. The first residual row is zero, and column sums force the two others to be b and −b. The diagonal sums then require b(u+1)=b(u+2) for every u; the second row sum is zero, so all b values vanish. The checker also directly verifies all 78 possible tables.

Normalize the relative C, D and E row translation constants globally so that the t=0 four-row slice, keeping A, is one of the 72 profiles from the four-row reduction. For t=1 and t=2, enumerate the other slice profiles and all 27 translations independently. Match the three differences C−A, D−A and E−A to the two required rotations of their t=0 histograms. The resulting 3,840 triples, with labeling, all fail to sum to (11,11,11) on at least one of the remaining three differences D−C, E−C and E−D. The direct finite checker uses all six unordered row pairs with orientation i<j. Because its terminal conditions are necessary for a 33-column irreducible instance, zero triples suffice; no sufficiency assumption is made. Any instance with at least 33 columns has a neutral block by first selecting 33.

## Six rows and verification

Slice again by the difference of any pair of rows. Each slice is a five-row instance, so without a neutral block every slice has at most 32 columns. The total is at most 96, hence at most 94 in length class 1 modulo 3. Repeated removal strictly decreases the size. Therefore a proof of bounded solvability through 94, combined with the arbitrary-block Lean bridge and this computer-assisted combinatorial result, would give all lengths. We have not solved bounded solvability, formalized the finite census in Lean, or established publication priority.

Replay: `node control.js` (no dependencies or external solver). The checker fails unless all reported row, support, census, and compatibility counts match. Verify exact packet contents with `sha256sum -c SHA256SUMS`.
