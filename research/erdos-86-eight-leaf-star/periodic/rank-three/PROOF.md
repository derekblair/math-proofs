# Eight leaf translations in the eight-leaf star

For the prescribed even-axis eight-leaf star class in Q9, the exact maximum among signings invariant under a subgroup of eight leaf translations is **1368** positive edges. If the subgroup is all-even, the exact maximum is **1360** in each of its two coordinate-permutation types. A subgroup containing a coordinate unit also gives at most 1360. A 1368 signing with eight periods therefore has an odd period of weight five and has no coordinate unit. The witness given here has exactly eight periods, since sixteen periods would give at most 1344 by the earlier result.

For unit-free groups, the 1368 upper bound follows already from the 1371 upper bound in this prescribed-star class and orbit divisibility. The unit-containing case uses the separate 1360 upper bound below. The new steps are attainment at eight periods and the exact all-even bounds.

## Score and quotients

For a signing with positive central positions W, let U be the complement and E the signed sum of lower-layer edges internal to U. The total positive edge count is 1024+Q, with Q=E−e(W)+|W| and every lower edge inside W negative. The lower layer is fully frustrated, so it is a vertex switching of the canonical signing with direction-j edge sign (-1)^(sum of bits before j).

For a genuine period v, a switching f satisfies f(x+v)=λ_v g_v(x)f(x), where g_v(x)=(-1)^(sum over i of x_i times the sum of v_j for j<i), and λ_v is constant. Applying this twice forces q(v)=binom(|v|,2)=0 modulo two. The period space is totally singular for q and its polar form B(a,v)=|a||v|+a·v modulo two. The latter is nondegenerate in dimension eight. Translating a signing by a changes each generator phase λ_v by (-1)^B(a,v), so one may take all three generator phases equal to +1. A coordinate permutation may likewise be followed by choosing those phases.

If T has no coordinate unit, the leaf vertex and edge orbits all have size eight, so Q is a multiple of eight. The quotient has 32 vertices. Each canonical direction still gives a distinct neighbor and no loop, because q rules out weight two and we have excluded weight one. The replay verifies symmetry of the signed quotient and the signed adjacency identity A²=8I.

For a quotient optimum, minimize the number of holes W among maximizing signings. If a hole has a hole neighbor, turn that hole and its entire lift into occupied vertices. Choose the better of keeping or switching their incident lower signs. In the quotient this gains at least d_W(y)−1, where d_W(y) counts the other holes adjacent to y. This operation preserves the period and all star conditions, because the remaining lower edges in W retain their negative signs and the upper layer is recomputed from the central signs. The gain contradicts the minimal number of holes. Thus the quotient optimum can use independent holes. Conversely a ternary vector with independent zeros lifts to a feasible signing after the zero switching representatives are filled with arbitrary signs and transported using the same phases. The objective in the quotient is the sum of its signed spin products plus one per zero.

## Classification up to coordinate permutation

If T is all-even and omits the all-ones vector, its seven nonzero words all have weight four. Each nontrivial character on the three basis bits sums to zero over the eight axis columns. Fourier inversion on the eight column types shows each occurs once. A representative basis, encoding displacements in binary, is (15,51,85).

If T is all-even and contains the all-ones vector, take it as the first basis word. The remaining two basis words and their sum have weight four, so each of their four two-bit column types occurs twice. A representative basis is (15,51,195).

If T has odd words and no unit, its even subspace has dimension two. It does not contain the all-ones word, since this word pairs under B with every odd word to give 1. The two basis bits for the even subspace have each of their four column types twice. At any odd basis word r, each of r and its shifts by the even subspace has weight five. Consequently r has two ones on the support of each nonzero even word. The counts of its ones in the three nonzero column types are therefore all one, leaving two ones in the zero column type. This is one coordinate-permutation type, represented by (15,51,213).

If T has a coordinate unit e_i, invariance under e_i makes the lower i-edge signs alternate on the remaining seven coordinates. Those i-edge contributions sum to zero, including their contribution through −e(W) where appropriate. Thus Q is twice the analogous Q7 score Q'. The other two independent periods project to even words, because B(e_i,v)=0 forces v_i=|v| modulo two. Their projection has order four and no units. Therefore Q' is divisible by four. The ambient spectral bound is Q'≤(√7/2)(128−|W'|)+|W'|≤64√7<170, by the signed adjacency norm √7 and the nonpositive term −e(W'). Thus Q'≤168 and 1024+Q≤1360. No attainment for the unit-containing class is asserted.

## Exact replay

The all-even quotients split by leaf parity into two sides of 16 vertices. For an assignment of the ternary spins on one side, the optimum on the other side is obtained vertex by vertex. An occupied vertex contributes its absolute incident field. It can instead take contribution 1 as a hole if no neighbor on the first side is a hole. The replay enumerates 21,523,361 left-side assignments per type, identifying a vector with its global negative, for quotient maximum 42 in both cases.

In the odd type the character with bit mask 252 crosses six directions and leaves two directions internal to each side. Each side is a union of four 4-cycles. For each left assignment with independent zeros, the replay completes the right side independently on each 4-cycle. Its table evaluates the signed internal edge score, the four incident fields from the left side and the allowed hole mask. For clarity, every table entry is computed by enumerating the ternary assignments of its four vertices and allowing only independent hole sets. The allowed hole mask is passed through a subset-maximum update. The first nonzero left spin is fixed to +1 by global sign reversal. Each left 4-cycle has 56 allowed assignments, so the exact left-side count is 56^4/2=4,917,248. The quotient maximum is 43.

The standalone Node replay is [`replay.js`](replay.js). The flag --witness-only immediately verifies the three stored lower witnesses and checks every one of the 4608 square parities, no all-positive square, and all three generator periods. The default invocation repeats the exhaustive quotient search, checks all three expected scores and state counts, and verifies its own returned witnesses independently in Q9. Score 42 means 1360, and 43 means 1368.

This does not change the 1369–1371 interval without a period hypothesis in the prescribed-star class. It does determine how far symmetry can be enforced at 1368. An order-eight period group at that score must have three nonzero periods of weight four and four of weight five, and no further period.

[Wang’s signed-cube convention and spectral identity](https://arxiv.org/html/2611.14906v1). [Erdős #86](https://www.erdosproblems.com/latex/86). [Existing cube proof PR #143](https://github.com/derekblair/math-proofs/pull/143).

The independent Python control enumerates all totally singular rank-three spaces, verifies the three unit-free permutation orbits, and checks the complete period groups of the three stored signings over all 256 leaf displacements. It does not duplicate the exhaustive quotient optimization. The proof is written mathematics with exact computational replays, not a Lean formalization.
