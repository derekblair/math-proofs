# The two largest short spectra force at most 18 occupied two-plane fibres

For each of short Fourier weights 104 and 107 in the rank-seven 31-point minimum-ten branch, the opposite 21 sites occupy at most 18 of the 32 spatial fibres over the two-plane of the short cell. This removes the zero-, one-, and two-excess projection regimes in both of the two highest-weight short orbits. It is not an exclusion of either entire orbit.

## A common signed-phase representation

Project a four-site spatial fibre onto its four signed Walsh coordinates. A fibre of weight one makes all four projections nonzero, with sign product +1; a fibre of weight two makes exactly two nonzero; a fibre of weight three makes exactly three nonzero. For a proposed opposite cell, the four signed inverse profiles therefore have common sign parity on the physical singleton fibres. For each remaining projection, the support weight of its signed Fourier transform over the five coordinates is congruent modulo three to twice its inverse support weight, by Walsh orthogonality in dimension five. Defect cost (one for an extra desired-zero frequency and two for a missing desired-nonzero frequency) is congruent to its Fourier weight minus the desired weight. These are necessary conditions applied before exact phase checks.

## Short weight 104

The short cell has the same unsigned sites as the [weight-107 template](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-PERIPHERAL.md), but signs are negative at sites 62 and 65 in the catalogue coordinates. Its desired projected frequency supports are three copies of the affine basis J = {0,1,2,4,8,16}, and one copy of J shifted by omega = 31. Modulating the sign vector by the omega character converts the shifted target back to J; the one shift is then charged in the singleton sign-parity test. Shift, translation and overall sign preserve projected support sizes.

A clean slice has 21 inverse sites, independent of its six nonzero Fourier signs: translation and scale normalize the signs, and direct Walsh inversion yields weight 21. So all occupied fibres would be singletons and all four projections would have the same support. For each of the two possibilities for the clean target (J or its translate), the [clean replay](rank7-weight104-clean.cpp) normalizes that projection, enumerates every signing of the common support for the other slices, and uses the fact that the two cheapest remaining defect costs are at most six. Their signs fix the last through the product identity. Both have zero matches.

More generally if the full projection occupies 21 spatial fibres, all four inverse supports agree on those 21 sites. With no clean slice, each defect cost is a positive multiple of three, so all four costs equal three. The [size-21 replay](rank7-weight104-four-size21.cpp) groups all 288,960 sign-normalized phases of cost three by their 278,880 actual spatial supports. Within a support, it checks if two pairwise sign XORs differ by the omega-modulation mask, allowing global sign negation. There is no match.

If the projection occupies 20 fibres, exactly one fibre is double. Two inverse supports have size 20, the other two size 19; both size-19 supports are the common singleton core. The smallest defect costs are 1,1,2,2, and every possible increase is a multiple of three. The [size-20 replay](rank7-weight104-projection20.cpp) takes three projections at their bounded enumerated costs, derives the required fourth phase on the core, and tests both choices at the extra site if necessary. It covers the case with no cost-one projection by the forced vector (4,4,2,2). The 38,080 joins give no signed completion.

If there are 19 occupied fibres, their two excess sites have four possible patterns:
- one triple fibre: inverse sizes (19,19,19,18);
- two doubles with one common active channel: (19,18,18,17);
- two doubles with the same active channels: (19,19,17,17);
- two doubles with disjoint active channels: (18,18,18,18).

The [first three pattern checks](rank7-weight104-q19.cpp) generate the possible supports from the cheap slices, which must occur because only zero, three or six can be added above the minimum defect profile. In the first two patterns three projection costs must be at their minima, so only one is derived. In the third, all but at most one cost is at most three above its minimum; those lists are exhausted. Each step computes the last signs on the singleton core from parity and tries every sign outside that core. The [disjoint pattern check](rank7-q19-disjoint.cpp) uses that all four costs must equal three. It matches two pairs of normalized sign XORs on the 17 singleton fibres. No pattern has a signed completion.

## Short weight 107

We already [excluded all clean peripheral slices](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-NO-CLEAN-PERIPHERAL.md). Projection size 21 forces all four inverse supports equal of size 21. In each peripheral slice the defect cost is 1 modulo 3 and cannot be one, hence is at least four. The budget forces all three to cost four and the main slice to cost zero. The [exact support check](rank7-weight107-four-size21.cpp) finds no common spatial support between the 8,672 main shapes and any of the 430,080 peripheral sign rows.

Projection size 20 would again require inverse sizes (20,20,19,19). A peripheral inverse of size 19 has defect cost divisible by three, and the low-cost check excludes zero and three, so its cost is at least six. If the main inverse has size 20, this already exceeds the total budget. If it has size 19, the budget forces two size-20 peripheral slices at cost two, which was [excluded separately](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-NO-CLEAN-PERIPHERAL.md).

At projection size 19, the congruences and per-slice minima exclude the first three patterns above. In particular size 17 in a peripheral slice costs at least five, size 18 at least four, and size 19 at least six. In the disjoint case all four sizes are 18, so the main cost is zero and all peripheral costs are four. The [exact check](rank7-q19-disjoint.cpp) finds no size-18 main support available to a cost-four peripheral, as required by one of the double fibres.

Run `EXTRA_CXXFLAGS=-march=native bash replay-rank7-projection.sh` for complete output comparisons. The results are exact external computation with written algebraic reductions. The cases with at most 18 occupied fibres and the other rank-seven orbits remain open; there is no end-to-end Lean proof or resolution of the conjecture.
