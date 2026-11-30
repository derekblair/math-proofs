# Limits of a two-event balance certificate

Let P be a finite poset and choose a linear extension uniformly. Let A and B be minority orientations of two incomparable pairs, of masses p ≤ q ≤ 1/2, and overlap r. Consider the sufficient test

    P(A ∪ B) + max(P(A), P(B)) ≥ 1,

equivalently p + 2q − r ≥ 1. It implies q ≥ 1/3, but does not assert such a certificate exists. This is a screen for a proof method, not the 1/3–2/3 conjecture. The related [Fathi Gold preprint record](https://aixiv.online/abs/2611.00391) was indexed, but its primary PDF was not available during this check; no claim of priority or of reproducing that paper is made.

## Same direction at a shared endpoint

If A and B have the same source, or the same target, classical [Fishburn–Shepp](https://link.springer.com/article/10.1007/BF00565648) gives r ≥ pq, by duality for a common target. Comparable other endpoints give nested events, for which r=p and the test directly forces q=1/2. Otherwise the three endpoints are pairwise incomparable and the primary strict inequality gives r > pq. From (q−p)(1−q) ≥ 0 and the test,

    1 ≤ p + 2q − r ≤ 3q − q².

Thus the larger minority mass exceeds 0.381966, and is at least (3−√5)/2, with strict inequality in the incomparable case.

There is a stronger finite-size screen when the three endpoints are pairwise incomparable. For n=|P|, Fishburn bounds the discordant-to-concordant odds ratio by c_n = ((n−1)/(n+1))² for odd n and c_n=(n−2)/(n+2) for even n. In atom probabilities this is

    (p−r)(q−r) ≤ c_n r(1−p−q+r).

Each factor on the left is at least 1−2q. On the right r ≤ 3q−1 and 1−p−q+r ≤ q. Therefore

    (1−2q)² ≤ c_n q(3q−1).

This excludes an additional range of weakly balanced shared-endpoint certificates at every finite n. The inequality is conditional on that particular test, not a new universal balance bound.

## Equality forces an induced small pattern

If q ≤ 1/3, passing the test forces p=q=1/3 and r=0. Write the events as y<x and w<z, for incomparable pairs (x,y) and (z,w). Their overlap is empty if and only if x≤w and z≤y in P, allowing equality at crossed endpoints. In one direction the imposed comparisons form a directed cycle with the two connecting old paths. Conversely adding either individual comparison is acyclic. Thus any simple cycle created by adding both must use both new edges, with the two indicated original reachability relations between them. If there is no cycle, a topological ordering extends P and realizes both events.

With four distinct endpoints the induced suborder is exactly 2+2: any other comparison would make at least one of the pairs comparable by transitivity. With one crossed endpoint shared it is the three-element order consisting of a 2-chain and an element incomparable with the chain. These are necessary at test equality, not sufficient on their own. Two opposed orientations of the very same pair have masses adding to 1 and cannot occur at equality.

## Verification

`lean GoldCommonEndpoint.lean` with Mathlib checks the three exact scalar consequences in the kernel (Lean 4.34.1, standard axioms only, no native computation). The generic poset overlap classification above is a written argument. `node replay.js` checks it independently on 357 naturally labeled posets of size five: 48,448 ordered orientation pairs, 7,220 with zero overlap. All linear extensions are enumerated by literal permutation checking.
