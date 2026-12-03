# The pure connector cases of the three-lift doubled-square theorem

Take a doubled square: two disjoint cycles of length 2m, joined at opposite marked vertices by two disjoint connector paths of lengths ℓ and 2m−ℓ. Assume m is a power of two at least 4 and both connector lengths are positive. In the compact model there are two parallel length-m arc pairs and two connector edges. Normalize the local cyclic-three-cover voltage as the two parallel-arc differences and the net connector return.

**Theorem.** If the first local lift has voltage (0,0,z) with z nonzero, then every two subsequent cyclic three-covers contain a simple dyadic cycle. This covers the pure connector cases omitted by the earlier atlases. In particular, for a scale-8 doubled square with connector lengths 3 and 13, all first local voltage cases are now covered when combined with the [non-pure scale-8 packet](../erdos-gyarfas-scale8-split3-three-lifts/PROOF.md).

## Why the first lift is a ring

Negating all voltages relabels the sheets, so use z=1. The two original parallel pairs each give three parallel pairs, and the single nonzero connector transport links these six pairs around a ring. It has twelve compact vertices, six length-m parallel pairs (called bubbles here), and six connectors alternating lengths ℓ and 2m−ℓ. The verifier reconstructs this ring from the literal compact first lift at reference weights.

For the next cyclic lift, choose one forward arc in each parallel pair and cut the resulting ring at its final connector to obtain a spanning tree. Swapping the two edges of any pair negates its arc difference, changes the ring return if necessary, and preserves the weighted graph. Thus each of the six arc differences can be taken in {0,1}. The independent ring return is arbitrary in the three-element field. This is a sufficient list of 192 cases, without requiring them to be inequivalent.

## The three-consecutive-zero shortcut

Any chain of three bubbles with its two intervening connectors of complementary lengths has a dyadic cycle after **one** cyclic three-cover. If any bubble has zero local arc difference it lifts to a cycle of length 2m. Otherwise its local lift is a single six-cycle with alternating endpoint ports, all arc lengths m. On the middle six-cycle, use disjoint arcs of lengths m and 3m joining distinct left ports to distinct right ports: with circular order A0 B0 A1 B1 A2 B2, use A0–B0 and A1–B1–A2–B2. The two resulting left ports are connected through the first bubble by its long 4m arc, and the two right ports similarly through the third bubble. The two lifted connectors on each side total 4m together. All pieces are simple and internally disjoint, so this is a cycle of length m+3m+4m+4m+4m=16m, a power of two.

If the second local voltage is zero, the lifted graph includes a copy of the ring; use this chain argument for the final step. For any nonzero second voltage with three consecutive zero arc differences, the restriction over that chain gives isomorphic copies (its three cycle voltages vanish), and the same argument applies to any one copy.

## Exact check of the other states

There are 191 nonzero normalized second states. Of these, 74 are handled by the three-zero shortcut. The 117 remaining states have a literal 36-vertex compact graph, of voltage rank 19. The checker validates 3,240 selected simple compact circuits in these graphs at reference scale m=4, split 1/7. Every selected circuit traverses the two connector types equally often. Thus it has the same length after changing the positive connector split, and its length scales by m/4 when all half-loop arcs have length m. The certified reference lengths are 8 and 64.

For every graph, take a basis of the selected signed circuit forms over the three-element field. An avoiding last-stage voltage must have every basis value nonzero, hence each coordinate is 1 or 2; fix the first to 1 up to overall sign. The replay forms exact binary masks for the zero loci of every selected row and checks their union covers all these choices. Thus at least one literal simple dyadic circuit has zero return and lifts to a simple dyadic cycle. No claim about an ambient voltage dimension or additional edges of the parent graph is needed.

Run `python verify.py` for the independent literal replay, which reconstructs all states and equations from the small data rather than trusting the search. This is exact computational verification, not Lean.
