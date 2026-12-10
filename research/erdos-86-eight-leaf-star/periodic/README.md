# Exact eight-leaf star bound with four leaf translations

The exact maximum in the prescribed eight-leaf even-axis star class in Q9, subject to invariance under a group of at least four translations of the Q8 leaf coordinates, is 1368 positive edges. The existing unrestricted prescribed-star interval is 1369–1371, so the additional invariance requirement is substantive.

Use the standard two-layer setup. Let W be the positive central positions, k=|W|, and U the complement. In the lower fully frustrated Q8, write E for the signed sum of edges internal to U and e(W) for the unsigned internal edge count of W. Every lower edge internal to W must be negative, otherwise its vertical square is all positive. The total positive edge count is 1024+Q with Q=E−e(W)+k.

## Upper bound

Let T be the leaf translation subgroup. If it contains no coordinate unit, every orbit of an undirected leaf edge has size |T|. Indeed a nonidentity translation stabilizes such an edge only when it swaps its endpoints, which differ in one coordinate. Therefore |T| divides E and e(W), because membership in U or W and edge signs are invariant. It also divides k. Since |T| is a power of two of size at least four, Q is a multiple of four. The previously verified bound 1024+Q≤1371 now gives 1024+Q≤1368.

Suppose instead there is a unit period e_i. Identify each i-edge with its vertex in a 7-dimensional quotient. Signs on edges of the other directions and membership in W do not depend on bit i. For any remaining leaf direction j, the square in i and j has odd parity. Its two j-signs agree by i-periodicity, so its two i-signs are opposite. Hence the sum of the i-edge signs over the quotient vertices is zero. If an i-edge is internal to W its sign is negative, so its contribution to −e(W) is the same as its signed contribution. Thus all i-edges together contribute zero to E−e(W).

Every other leaf edge occurs twice over its quotient, and k also doubles. The restricted 7-leaf prescribed star therefore has score Q' with Q=2Q'. For a 7-leaf star, the fully frustrated adjacency on 128 vertices has norm √7, so the retained signed sum satisfies 2E≤√7·|U|. Thus Q'≤64√7+(1−√7/2)k≤64√7<170 by e(W)≥0. Since Q' is integral, the original positive count is at most 1024+2·169=1362. This handles the unit-period case without assuming W is independent.

## Exact lower witnesses

four-translation-witnesses.js contains two explicit signings at 1368. Each full Q9 edge table is reconstructed from a 256-entry ternary vector. The replay counts the positive edges, checks the sign at both endpoints, verifies both translation generators, and checks all 4,608 square parities and absence of an all-positive square. The first uses generators 15 and 240, whose supports are disjoint weight-four sets. The second uses 15 and 51, whose weight-four supports meet in two positions. Each generates a four-element group.

For the general symmetry search, a signed translation with displacement v acts on the switching spin by transport factor
  g_v(x) = (−1) raised to Σ_i x_i Σ_(j<i) v_j.
Its square multiplies by (−1) raised to binom(|v|,2). Hence a genuine leaf translation period of a fully frustrated signing must have Hamming weight 0 or 1 modulo 4. This follows by expressing the signing as a gauge of the canonical signing: transport changes the gauge by a global sign, since their ratio has no edge discrepancy. The unit-period bound above leaves only weights 4, 5 and 8 in a candidate of at least 1370. A 1371 candidate cannot have any nonzero period, since even orbit sizes force even Q and units give the much smaller bound.

The upper argument is written and uses the previously verified 1371 upper endpoint. The checked lower witnesses are exact JavaScript replays. There is no new Lean or unrestricted result. [Wang's fully frustrated framework](https://arxiv.org/html/2611.14906v1). [Erdős #86](https://www.erdosproblems.com/latex/86).


The adjacent script near-optimal-profiles.js enumerates necessary integer-moment profiles only. For an independent zero-field hole set of size k and a candidate score g=P−1024, parity i has exact slack 1792−3k+2k_i−5g. This gives eight candidate parity splits at 1371. The five even-period profiles at 1370 are conditional on the periodic signing already having independent zero-field holes; no claim is made that normalization preserves a specified period. At even displacement of weight 4 or 8, undirected edge orbits have size two and preserve vertex parity. In this normal form the retained-edge count is 1024−8k, so its signed sum is a multiple of four after grouping two-edge orbits. The count of distance-two hole pairs is even because none is fixed by the period; since two common midpoints represent each such pair and floor(q/2) ≡ binom(q,2) mod 2, the collision pressure on either parity is divisible by four. The table leaves the unrestricted interval unchanged.
