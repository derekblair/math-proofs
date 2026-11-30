# Streaming canonical roster and local witnesses

This Lean checkpoint connects a strictly increasing stream of successful
row checks to complete semantic coverage of finite oriented trees. It
does not have to execute the combinatorial rooted enumeration to judge
global coverage. The executable scan stores only an optional previous
key and the count; chunk boundaries make no difference. The proof
alone interprets the flattened stream as a finite set. Accepted rows
cannot duplicate an isomorphism/reversal class once they are verified
as canonical mathematical leaf-peeling keys. If the count reaches an
independent upper bound for the number of such classes, the certified
rows exhaust the classes.

The canonical-row obligation also has a local certificate interface:
decode the packed tree and certify its set of mathematical peeled
centers. For each of at most four possible (mode, center) pairs,
supply an exact normalized packed rooted syntax with a directed
root-preserving relabeling. Compare those keys and exhibit an attaining
pair. Lean proves these local receipts exactly certify their rooted
keys, and the minimum certifies membership of the global semantic orbit.
This proof does not certify any external code finding the centers or
generating the rooted relabeling.

At order 14, any successful prefix has its previous key below 2^41,
and its count below 2^23 provided the independent class ceiling of
5,300,255 is available. These are mathematical bounds for the retained
registers, not a checked memory bound for external code or the row
checker. The order-14-to-26 theorem then needs a successful stream with
at least that many canonical rows and independent universal embedding
proofs for each successful row. An accepted row can use any certified
host order at most 26.

The previous order-three executable controls are retained unchanged.
We do not claim the order-14 production stream was verified, that the
independent bound on the graph quotient has been formalized, or that
production row embeddings have been verified. The earlier checked
arithmetic for the bound does not by itself prove that graph-quotient
statement. The reference streaming checker also does not deserialize
any external format.

Pinned environment: Lean 4.27 Mathlib toolchain used with the earlier
signed roster certificate. With the pinned object search path and
LEAN executable set, run ./replay.sh. It checks source hashes, compiles
fresh, compares exact Lean stdout and rejects nonstandard proof axioms.
