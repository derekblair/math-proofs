# Explicit hard family for exact common-order threshold aggregation

The associated referee report proves a tight Θ(2^k/√k) worst individual interval-list variation for signed unit-weight thresholds, uniformly on all k-dimensional restrictions, and an existential O(n²)-gate witness family. Here is a deterministic polynomial-time explicit family, with O(n^{5/2}) gates and the same sharp bound. It does not yield a circuit size or SAT lower bound.

## Four-wise signs

Choose q=2^ell with n≤q≤2n (take q≥2), and n distinct coordinates x in GF(q). Regard v_x=(1,x,x³) as a binary column of length 1+2ell, and use every binary linear functional on these columns as a sign vector. This is a standard [distance-five BCH construction](https://cs.nyu.edu/~dodis/ps/vrf.pdf), included for reproducibility.

Any ≤4 distinct columns have nonzero XOR: odd cardinalities have a 1 in the first slot; two unequal field elements have distinct middle slots; if four have vanishing middle sum, eliminate the fourth as w=x+y+z. The last slot is then (x+y)(y+z)(z+x), which is nonzero because x,y,z are distinct. Uniform dot products give exactly 4-wise independent Rademacher signs. The 2q² seeds are power-of-two enumerations, allowing repetitions; find an irreducible degree-ell polynomial by exhaustive polynomial division over all possible small factors in time polynomial in n. For each seed include all integer thresholds in [−⌈8√n⌉−1,⌈8√n⌉+1].

## Separation on any restricted face

Fix a k-face, order its vertices arbitrarily, and take any distinct neighboring points in that order. Write their live signed sums as A and B, their common outside shift as W, and (A−B)/2=T. On d≥1 differing live coordinates, four-wise independence gives E[T²]=d and E[T⁴]=3d²−2d. By Cauchy–Schwarz, Pr(T≠0)≥1/3. Chebyshev bounds each of |A|>4√k, |B|>4√k and |W|>4√n by 1/16. A union bound therefore leaves at least 7/48 of seeds with distinct bounded live scores and bounded outside shift. No independence between these four events needed.

For each seed on this face, consider just its integer thresholds within distance ⌈4√k⌉+1 of W, retaining only thresholds in the global family. The list contains O(√k) thresholds, and every good seed has at least one threshold separating the pair. Summing across the 2^k−1 consecutive pairs in the arbitrary order gives at least (7/48)(2^k−1)·2q² flips among these O(q²√k) selected lists, so some one gate changes Ω(2^k/√k) times. A gate found before seed deduplication remains after deduplication. Reflected Gray order meets this bound up to constants on every face (see the referee proof). No first-discovery claim.

## Checks and limits

The attached replay verified 44,035 four-wise column subset checks at n=4,6,16,32 and 43,600 full ordered split-pair patterns at n=4,6. The formula above, not the finite sampling, proves the unbounded witness property. This rules out sparse exact interval representations with a single shared assignment order, even after every coordinate restriction. It does not rule out algorithms that average over orders, avoid enumerating the gate interface, compute scalar top output directly, use noninterval representations, or approximate. In particular it is neither NEXP vs TC0 nor P vs NP.
