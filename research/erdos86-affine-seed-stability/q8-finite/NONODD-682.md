# A 682-edge example outside the odd-square subclass

An explicit square-free graph on Q8 with **682 edges and minimum
degree 5** is in NONODD-682.json. Exactly 172 vertices have degree
five and 84 have degree six. Its 1,792 coordinate squares meet it
in one, two and three edges respectively 295, 12 and 1,485 times.
Thus this matching lower-bound example is not odd-square.

The current unrestricted upper bound remains 683 (Zhou et al.,
[arXiv:2611.27284v2](https://arxiv.org/abs/2611.27284v2)); there
is no claim of a higher edge count or an unrestricted solution.
Minamoto's [odd-square results](https://arxiv.org/abs/2603.29127v5)
give the previously known 682-edge lower bound by a different
subclass. We make no absolute priority claim.

## Construction and literal verification

Enumerate the 49 gauge states using the four previously attributed
inputs and gauge_components.py. As ordered by alternate_max.py,
use state 29 and split Q8 along bit 1 (bits are zero-based). Its
original connector is a maximum independent set in the intersection
of the two parallel Q7 facets. The two extreme minimum vertex covers
given by alternating reachability from opposite sides need not have
identical complements. This time the extremal choice changes just
one connector: delete (145,147) and add (17,19), with both facets
unchanged. As the facets themselves are odd-square, an odd-square
connector must satisfy a prescribed XOR on every adjacent pair
of vertices of the connected Q7. There are at most two such
connectors and they are complements; since the size here exceeds
64 the alternate cannot be odd-square.

Run the independent dependency-free verifier:

    python verify_nonodd_682.py

It checks edge legality, distinctness, the degree and square
histograms, and C4-freeness again by counting common neighbors
of every unordered vertex pair (separate from the literal squares).
The JSON SHA-256 is
02e5acdb2bb5793f8cc8dd2e3d306d4e2bbdb60464e87b84c02fb59894eb4b48.

To regenerate from the previously pinned Minamoto inputs:

    python gauge_components.py
    python alternate_max.py

The [Lean 4.35 kernel verification](https://github.com/derekblair/math-proofs/actions/runs/47264806042) compiled the certificate and its square-free and minimum-degree theorems. The certificate only depends on `propext`; derived statements also use `Quot.sound`. This checks the displayed witness, not the unrestricted maximum.
