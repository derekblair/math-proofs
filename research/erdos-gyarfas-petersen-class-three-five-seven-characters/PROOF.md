# Small-prime class-three nonregular theta models

Consider the faithful transitive component action of a two-generator class-three p-group on a T(2,3,3) cover. Use L for the stabilizer's Frattini image (zero or a line), and F=(A,B) for a nonzero projective functional on the cubic commutators, as in the [class-three Lie sieve](../erdos-gyarfas-petersen-class-three-primes-eleven-plus/PROOF.md). At p=5 the same exact checks supply a literal word whenever L=0 or F is nonzero on L. At p=7 they supply a word except for the three ordered pairs
`((1,0),(0,1)), ((1,−1),(1,1)), ((0,1),(1,0))`.
The entries are (direction of L, functional F); all three have F zero on L. All hypotheses concern the actual action, not an exponent-p quotient.

## A rank-two global reduction at seven

For a connected Petersen cover with faithful monodromy a two-generator class-three 7-group, fix the tree and six normalized chord directions in the replay. When its stabilizer has nonzero Frattini line L₀, let β be the projective form on the six chord coordinates induced by a nonzero linear functional on P/Φ(P) vanishing on L₀. List the 30 literal T(2,3,3) cores and their exponent pairs u,v, taking both long arms with the same orientation relative to the short reference arm.

Keep a pair if a=β(u) and b=β(v) are distinct and nonzero. Then, provided the two returns are Frattini-independent, none of their three lines u,v,u−v equals L₀. For a second form α independent of β, the Frattini-independence test is precisely α(bu−av)≠0. So if the selected vectors bu−av span ker β, at least one pair works for every such α. That pair generates P by Burnside's basis theorem. In its local coordinate system L₀ is not one of the three excluded lines. For L₀=0 use the earlier exterior-span localization to choose an independent theta pair.

The exact computation gives full span for 19,473 of the 19,608 projective β vectors; ranks four, three and zero occur on 60, 30 and 45 vectors respectively. This is a sufficient condition on the Frattini character, not a probability claim about actual covers. Higher rank and failing rank-two cases are not both eliminated. The [separate exponent-p theorem](../erdos-gyarfas-petersen-class-three-small-exponent/PROOF.md) closes the remaining local directional cases when the group has exponent p.

Run `python verify.py`. It checks 36 of 42 exact local directional models at five, 69 of 72 at seven, and recomputes all ranks of the 30-core localization. No end-to-end Lean or unrestricted conjecture claim is made.
