# Tokushige length 30: exclude the 3+2 row-sum split

Exact bounded replay plus analytic coverage. This excludes only the two-class 3+2 partition at length 30. It does not speak to the all-equal or any three-class split. No Lean claim.

Dependencies: the four-row classification (size 12 impossible for a multiset without a neutral 3/6/9 block, 72 translation-normalized weighted templates at size 11) and the two-eleven obstruction (two size-11 fibers for one pair are impossible even without ambient pair-margin assumptions). A neutral block is one whose marked hue histogram is flat in every row.

## Three phase orbits

Choose the row-sum classes A={0,1} and B={2,3,4}. Distinct row sums differ in F3; negate all labels if needed so B-A=1. Each cross edge is oriented A to B. As in the 4+1 checkpoint, every cross difference margin is a permutation of (11,10,9), every same-class difference margin is flat (10,10,10). If h is the heavy residue on a cross edge, the light residue is h-1: the F3 sum of the margin is heavy minus light, and equals the row-sum difference +1. The remaining residue h+1 has count 10.

Independent constant row translations can set h_0j=0 on all three neighbors j and h_12=0. These translations do not alter the row sums since length 30 is zero in F3. The residual heavy phase vector on row 1 is H=(0,h_13,h_14). Leaf permutations permute its entries; rechoosing the pivot leaf in the gauge permits translating all entries by a common residue. Swapping the two A rows negates H (regauge the first heavy star to zero by subtracting the old H_j from each leaf). Thus the only orbit representatives are (0,0,0), (0,0,1), (0,1,2), according to multiplicity pattern of the entries. All three are explicitly searched. There are 1+6+2 raw gauged possibilities in those orbits.

Normalize columnwise by row 0, giving types (0,x1,x2,x3,x4). Each heavy fiber is one affine equality x_j-x_i=h_ij. There are precisely 27 types per fiber. In any given heavy fiber, the two endpoint rows differ by a constant, so a neutral block for the four remaining representative rows is neutral in the full five rows. Accordingly the fiber domain is the 72 weighted templates times 27 translations, expanded by copying the dropped row with its phase. There are exactly 1,944 distinct states for each of the six fibers.

## Two compatibility checks and exact search

For distinct cross edges e and f, their affine forms are linearly independent: coefficient vectors have two-point supports and those supports are different. Hence the intersection contains nine raw normalized types, whether the edges meet or not. Both heavy-fiber count vectors must agree in all nine coordinates, with zeros included.

When e and f share an endpoint, their recentered differences U,V both have ordered margin (11,10,9). V-U is a same-class difference plus a constant or the negative of one, hence its margin is flat. Their joint 3-by-3 count table must be symmetric: the antisymmetric part has zero row sums, so all three oriented offdiagonal differences are a common integer t; equality of the two cyclic offdiagonal totals makes 3t=0. Thus each chosen fiber's ordered projected marginal at the other edge must match; this is imposed as a separate check.

The pilot starts at one selected A=0 edge. If two other leaves have equal residual phase values they may be swapped, and actual weighted states are canonically reduced by this exact involution; otherwise there is no search symmetry reduction. For each choice and after every later assignment, filter all unassigned domains by the two compatibility tests. The next assigned fiber is one of minimum remaining domain size. A partial union has well-defined type counts by agreement. If the current union exceeds any of the mandated final margin bins, extension is impossible. If the union has an explicit neutral 3/6 block, every extension is reducible. The dual-signature oracle from the length-31 packet certifies its position-level block and re-evaluates the returned marking literally in all five rows. Empty future domains cannot extend under any global assignment.

The controls have a 6,000-node cap per phase, plus a 1,000-node cap for any leftover completion search (never invoked). Results:

| phase H | first-state reps | visited by depth 1,2,3 | exceeded margin | literal six found | empty future-domain proposals | remainders |
|---|---:|---|---:|---:|---:|---:|
| 000 | 1,044 | 618,76,10 | 17 | 61 | 1,812 | 0 |
| 001 | 1,044 | 618,14,0 | 2 | 12 | 1,942 | 0 |
| 012 | 1,944 | 1,122,8,0 | 2 | 6 | 3,556 | 0 |

No cap was hit in any orbit and no candidate reached four selected fibers (out of six). Thus the 3+2 split is incompatible with neutral-block irreducibility.

## Structural size of untouched universe

For potential future variants, any type not covered by a heavy fiber has x_j in {1,2} for each B coordinate (no equality to center 0), and x_j differs from x1+H_j (no equality on the second star). For fixed x1=t, a leaf has two possibilities precisely when t+H_j=0 and one otherwise. The total uncovered sizes are therefore sum_t 2^(number of j with H_j=-t), respectively 10, 7, and 6. The exact pilot verifies these counts but never needs to search any uncovered profile.

## Replay

Run Node with tokushige-30-two-class-control.js and the frozen atlas tokushige-91-four-row-length11-profiles.json (SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77) as sole argument. Source SHA 6f8db34de76e73f0da062ee9ea97ab1ec03365c6afb847b1c57a9a956e110131; exact V8 log SHA 558f26a1f7998b157ee82b817726e2b5917fd90e52f9bb805e0219154510e36e. This checkpoint covers all three phase orbits for this single partition, not any other partition.
