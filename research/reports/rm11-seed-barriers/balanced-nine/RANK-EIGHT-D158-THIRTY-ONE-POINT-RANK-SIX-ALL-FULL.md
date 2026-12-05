# The rank-six ten-cut cannot have three rank-six spatial cells

Consider the 31-point minimum-ten branch in the weight-136, half-distance-158 reduction. If the short ten-site cell spans affine rank six, the opposite side splits into one ten-site and one eleven-site cell. Both have rank at least five, by the [higher-rank bounds](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-HIGHER-RANK-BUDGET.md). The [two-weight-28 replays](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SIX-TWO-WEIGHT-TWENTY-EIGHT.md) exclude two of the four signed-support profiles for three rank-six cells. This replay eliminates the remaining two.

## The weight-31 case

The only remaining profiles have ten-site signed spectral weights 28 and 31 and eleven-site weight 29. At total weight 88 every direction has odd support multiplicity. In particular, if A is the support of weight 28 and C the support of weight 29, the weight-31 support B is exactly the complement of their symmetric difference. This requires intersection size 12 between A and C. The unsigned bound on the three spatial transforms, evaluated in the same tangent coordinates at every nonzero direction, is that their three absolute Walsh values sum to at most 11.

The necessary compatibility problem is symmetric between the ten-site cells. Fix the unique [size-ten signed weight-28 spatial orbit](rank6-low-affine-orbits.log) in canonical coordinates, retaining its signed support and one actual unsigned profile. The eleven-site weight-29 cell has two signed spatial templates. For each template, the [replay](rank6-weight31-symmetry.cpp) assigns images to an ordered basis, extending through all newly determined XOR combinations and imposing the unsigned two-cell bound. It then tries every signed frequency shift for the completed linear map. These shifts do not alter the unsigned profile. For each forced B of weight 31, first apply its exact translate-overlap profile filter, then try every affine transport to either of the two weight-31 templates, imposing the full unsigned budget.

The basis search is quotiented by the target template's linear automorphisms preserving its unsigned profile and preserving its signed support up to a shift. Applying such an automorphism does not change the set of allowed shifted supports and preserves every unsigned test. Choose the smallest representative for each possible image under the subgroup fixing the assigned images; recurse with its point stabilizer. Every viable linear map has a representative on this search. The first and second eleven-site templates have groups of sizes 288 and 576 respectively.

| Eleven-site template | Linear-map representatives | Shift choices with the required intersection | Third masks passing translate-overlap signatures | Full matches |
|---|---:|---:|---:|---:|
| 1 | 26,468,672 | 325,784,928 | 576 | 0 |
| 2 | 12,920,320 | 157,244,448 | 15,072 | 0 |

The [first output](rank6-weight31-symmetry-1.log) and [second output](rank6-weight31-symmetry-2.log) record terminal counts. The [fresh replay](replay-rank6-weight31.sh) recomputes the spatial-template list, the two searches, and a second basis order with different pruning depths. Both orders give identical terminal matrix, shift, profile and final-match counts.

## Remaining configurations

In the rank-six short case there is not a remaining rank-five *ten-site* opposite cell. Let t be the original cut coordinate, and choose the quotient bit r so the three quotient labels are (t,r)=(0,0),(1,0),(1,1), with sizes 10,10,11. The coordinate t+r isolates the other ten-site cell. If its affine rank were five, it would itself be a rank-five minimum-ten side, already [excluded by the completed rank-five replay](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-DISTINCT-ODD-SPATIAL.md).

Hence only the rank pattern (6,6,5) remains in the rank-six short case. The rank-seven ten-cut, other cut sizes and the [original problem](https://arxiv.org/html/2610.17897v2#S4) are also open. This is exact external replay and written geometry, not end-to-end Lean formalization.
