# Both high correction ranks reduce to two ten-site shapes

For the remaining thirteen-correction endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), at original correction rank eight or nine there are at least **five** ten-site directions with at most one correction pair and no coloops. Their unsigned affine relation profile is either **(4,8,8)** or **(6,6,8)**. The coloop-free type (4,6,10) is impossible whenever there are at most seven nine-site directions. These are exact necessary refinements, not an endpoint exclusion or end-to-end Lean result.

## Correction geometry at rank eight

Let c9,c10 count the nine- and ten-site normals. Every nine-site direction belongs to the set of correction differences of multiplicity at least three by the [two-pair exclusion](RANK-EIGHT-D160-W13-NINE-THREE-PAIRS.md). Enumerate the dimension-four even affine relation spaces for thirteen corrections by systematic columns, as in the earlier overlap census. This yields 53,899 legal sorted presentations; no equivalence-class count is asserted. Over each relation space enumerate every nonempty subset of the directions having at least three pairs. Reject any five normals of span at most three (the spectral weight sum forbids them) and reject any two additive lines sharing a point (a deficient side has a unique deficient plane). The exact resulting 51,921 subset occurrences give:

- c9≤6. If c9=5 there is one deficient line; if c9=6 there are two.
- If c9=4 and there is no line, the number h of all repeated correction directions is at most 15.
- For c9=1,2,3, h is at most 21,17,15, respectively. For c9=5,6, h is at most 15.

To turn this into a ten-site count, let ell be the number of deficient lines. Each full-rank nine normal labels at most five ten-ten graph edges. A deficient nine normal labels at most three, by the [coloop graph proof](RANK-EIGHT-D160-W13-TEN-COLOOP-GRAPH.md). Therefore at most 10c9−12ell ten normals have any coloop, and at most h−c9 ten normals have two or more correction pairs. The number of coloop-free low-pair ten normals is at least
`c9+c10−h−10c9+12ell`.

Use c9+c10≥52 generally and ≥60 when a deficient line occurs. This gives respectively at least 21, 15 and 7 for c9=1,2,3, at least 17 for c9=4 with a line, and at least 7 and 9 for c9=5 and 6. For c9=4 with no line, the exact even spectral census requires c10≥56 except for profile (4,48,111,80,12). The coupled residual census rejects that single profile at the ten-site cut. Consequently even this branch has at least 56−15−36=5 qualifying ten-site directions. Rank nine already has the same lower bound from the previous correction-census result.

## Eliminate one coloop-free shape

A full-rank coloop-free ten-site side has a two-dimensional even affine relation space with support on all ten sites. The three nonzero relation words have weights (4,6,10), (4,8,8), or (6,6,8). Direct character enumeration gives their five folded-weight bins at 1,…,5:
`(0,21,0,106,0)`, `(0,17,24,46,40)`, and `(0,13,32,50,32)`.

For each even nonpunctured global profile, couple this histogram and an opposite seventeen-site residual histogram via the exact extension-pair equations. The calculation considers all 342 opposite affine profiles, enumerates the free integral columns using rational row reduction, and checks nonnegative integral odd-side linear MacWilliams coefficients using the anchor at the spectral XOR. Even without the anchor test, the (4,6,10) type has no witness at c9≤4. With anchoring, its least surviving c9 in the entire c9≤15 range is eight. Hence it is absent for both ranks considered here.

In the signed local scalar shelf, these two remaining unsigned types correspond to extra-site pairs (3,125) and (15,113). This removes sixteen signed rows from the previous coloop-free shelf of 45. The remaining local replays are not yet complete.

## Replay

The bundle includes the systematic correction relation census and the exact anchored spectral scripts. Compile the C++ census in C++20 mode and run with relation dimension 4 for rank eight, or dimension 3 for rank nine. Run both Python anchored scripts with no external solver or data, compare the resulting profiles and exact zero for the exceptional line-free profile. The candidate counts are normal-form occurrences, not counts of realizable or inequivalent spectra.
