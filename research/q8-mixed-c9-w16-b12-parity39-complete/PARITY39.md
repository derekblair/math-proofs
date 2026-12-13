# The full 3/9 parity branch is excluded
 
Under the mixed (8,16), E=41 Q8 hypotheses, a focal nine-crossing axis
with projected shift weight 16 and a 12-point odd boundary cannot have
boundary parity classes of sizes 3 and 9. The earlier
[high-degree proof](https://github.com/derekblair/math-proofs/blob/812b05e207da8d4321dbfafe630d67affeba6bf5/research/q8-mixed-c9-w16-b12-first-exclusions/NEXT.md)
eliminates degrees above five. At split 3/9 all remaining exceptional
centers are on the smaller side, giving a complete search of disjoint
star placements and cube-adjacency matchings.
 
The disjoint marker audit covers all 565 marked boundaries, including
the zero-stem slots. The replay enumerates 15,409 literal crossing
graphs, rejects 14,931 by coface cap and 404 by axis counts, and sends
74 overlap-two cases to the exact affine decoder. All 74 have zero
compatible facet states. There are no unsupported overlaps or timeouts.
 
SHA-256 of q8-mixed-c9-w16-b12-parity39-full.tar.gz:
84b68ceccb11e3936f2f5e6daa7a7772ff42d24fd904f73056119c6fd3ae7aef.
Extract and run sh replay.sh for the counts and literal controls.
 
A remaining weight-16 focal nine-crossing case must have boundary size
12 split 5/7 by parity. That branch, other projected weights, the full
nine-crossing case, and unrestricted Q8 remain open. This is not Lean.
