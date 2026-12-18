# A 43-point spectrum needs at least thirteen minimum cuts

In the 43-point, distance-158, weight-136, rank-eight branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), the minimum cut of a surviving spectrum is seventeen. This note proves a constraint on that remaining case: there are **at least thirteen** cuts of size seventeen if the XOR of the spectrum belongs to it, and **at least twenty-one** if it does not. The same constraint holds for any set of 43 distinct binary points of affine rank eight with minimum affine cut seventeen. This is a written proof, not a Lean verification or a solution of the original problem.

Let E be the even subcode of the affine evaluation code, and let z be the indicator that the XOR point belongs to the set. The nonzero weights of E lie in {18,20,22,24,26}. Put A for the number of weight-26 words (minimum cuts), Q for the number of words with the second weight bit q equal to one, and T for the number of weight-22 words. The third bit p counts weights 20 and 22. The [moment and weight-digit restrictions](RANK-EIGHT-D158-QUARTIC-WEIGHT-DIGIT-RANK.md) give

`wt(p) = 16z−10+2A.`

They rule out weight zero here and show that the only possible positive weight below 32 is sixteen. We exclude sixteen.

If wt(p)=16, then the support of p is an affine four-flat and q has polar rank four. The direction of this flat is the radical of q. Indeed, the quartic leading form of the indicator of an affine four-flat is the wedge of the four defining linear forms. Its contraction kernel is the direction of the flat. By the divided-square identity in the linked proof, that leading form is the divided square of the rank-four polar form of q; in symplectic coordinates it is the product of the two active coordinate pairs, so its contraction kernel is the radical.

If q varies on this radical, its support has size 128, and exactly eight of the sixteen points of the flat satisfy q=1. If q is constant on radical cosets, the four-dimensional nondegenerate quadratic quotient has weight six or ten, and thus Q=96 or 160. In all cases T=|supp(p)∩supp(q)| is between 0 and 16; when Q=128 it is exactly eight.

On the other hand, taking wt(p)=16 gives A=13−8z. The counts at weights 18,20,22,24,26 are respectively Q−A−T, 16−T, T, 239−Q+T, A. Their weighted sum must be 128(43−z), because exactly z of the 43 coordinate forms vanish on E. Substitution gives

`8T = 6Q−656−64z.`

For Q=96 the right side makes T negative. For Q=160 it makes T at least 30. For Q=128 it gives T=14 or 6, not eight. Thus wt(p)≥32, which gives A≥13 when z=1 and A≥21 when z=0. This neither uses a sign assumption nor eliminates the 43-point case by itself.
