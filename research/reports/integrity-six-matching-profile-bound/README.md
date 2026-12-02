# An exponential counterexample bound for matching residuals

**Structural result.** Delete k fixed anchors from the undirected Hasse graph of a finite poset, and suppose the remaining components have at most two vertices. After isolated outsiders are removed, any counterexample to the 1/3–2/3 conjecture has at most k + 2^(k+2) − 2 vertices. In particular, four anchors reduce the arbitrary-order matching-residual problem to order at most 66. This is a finite bound, not a verification of the finite remainder or a claim that the conjecture is solved.

## Sharp count of signed profiles

An outside vertex's signed profile (D,U) records its strict predecessor and successor anchors. Here D is a downset in the anchor order, U is an upset, and every element of D is below every element of U. These are exactly the allowed one-vertex extensions of the fixed anchor order.

If a is maximal among k anchors, remove it from every signed profile. Each projected profile may lift as one of three statuses of a: predecessor, successor, or incomparable. Both comparable lifts can exist only for a single projected profile: (D(a), empty). Indeed, being above a forces the new vertex to have no successor anchor and to contain D(a) in its predecessors. Being below a forces its predecessors to be contained in D(a). Therefore the number of profiles satisfies S_k ≤ 2 S_(k−1) + 1, with S_0=1. An antichain attains the resulting bound 2^(k+1)−1: choose a subset on either the predecessor side or the successor side, counting the doubly empty profile once.

[SignedProfileBound.lean](SignedProfileBound.lean) proves this bound for an arbitrary finite induced anchor order, not just the small exact cases. It constructs an injection into two copies of the deleted-anchor profiles plus one exceptional value. It also checks the final role-slot cardinal arithmetic.

## One copy per endpoint role

Sample uniformly from the order polytope, then order all coordinates; this gives a uniform linear extension, since every extension chamber has the same coordinate volume. Conditional on the coordinates of the anchors, the coordinates of distinct residual components are independent. Indeed every intercomponent relation factors through anchors, and each component's allowable coordinates are its own intervals, with x<y when it is a pair.

A singleton in interval I=[a,b] is uniform on I. In a pair x<y, if x has interval I and y has interval [c,d], then a≤c and b≤d. The lower endpoint's density on I is proportional to the nonincreasing weight d−max(c,x). Thus it is stochastically no larger than a uniform variable on I. Its density divided by the minimum-of-two-uniform-variables density on I is, up to a positive normalization, (d−max(c,x))/(b−x). This is nondecreasing on x<b: it is the minimum of (d−c)/(b−x) and 1+(d−b)/(b−x), both nondecreasing. A nondecreasing density ratio implies stochastic domination: the two normalized densities have at most one crossing from below to above, and their total integrals are equal. Therefore x is stochastically between the minimum-of-two distribution and the uniform distribution. The argument allows c≥b, when the lower endpoint is uniform. The upper endpoint obeys the dual sandwich.

Two lower endpoints with the same signed profile, or a lower endpoint and a singleton with that profile, have the same I. Independence conditional on the anchors and the above sandwiches bound each orientation between 1/3 and 2/3. In the extremal comparison the chance that an independent uniform point precedes the minimum of two other uniform points is exactly 1/3. The same bound holds for upper endpoints by duality. Averaging over the anchor coordinates preserves the bounds. Two singletons with the same profile are also a half pair.

It follows that in a counterexample each profile has at most one lower-endpoint slot and at most one upper-endpoint slot. A singleton occupies both, and a pair component occupies one of each, potentially with different profiles. If there are s singletons and p pair components, then s+p≤2^(k+1)−1, hence total order k+s+2p≤k+2^(k+2)−2. Removing isolated singletons is harmless: uniform interleaving preserves orientations in the retained poset. If only a chain remains, an isolated singleton has a balanced pair with a suitable middle vertex of the chain, or two isolated vertices already give a half pair.

## Verification

[RoleDensity.lean](RoleDensity.lean) verifies the ordinary and ratio monotonicities over rational coordinates. The probability bridge and order-polytope argument above are mathematical proofs, not formalized in Lean in this bundle. The independent Python audit exhausts signed profiles for all forward transitive anchor encodings through five anchors and checks the sharper injection. It also computes 6,412 exact rational role-comparison integrals, including disjoint and overlapping intervals; both extremes 1/3 and 2/3 are attained in that grid. Run [verify-profile.sh](verify-profile.sh) from the pinned Lean project.

The bound is a structural reduction only. The unconditional conjecture and the full four-anchor split remain open here. The profile-count bound is sharp, not necessarily the bound on the order of a counterexample. No publication-priority claim is made.
