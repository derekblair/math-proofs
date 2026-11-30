# Complete disjoint J/J subclass: selected isolated A has size 31

The surrounding reduction and exact pinned lower profiles are the
same as in the separate selected-size-at-least-48 result. Each old
five-support arm omits 0,1,2,3 respectively; the two hard neighbors C
and D of isolated role A arise from nondominance and affine isolation.
Normalize A by exchanging marks and roles 2/3 and independently
exchanging common marks 4/5, giving 76 representatives of size 31.
No graph cuts or upper caps are used. This does not settle the
remaining size-16 and size-30 branches, much less the entire conjecture.

For each of the 256,808,312 hard A,C,D triples, compute all available
B loads in the usual 256-point inverse chart. The exact full right
profile is Q = (C xor sigma D) union (sigma C xor D) after applying
L-inverse. The left is A xor sigma B. For each a translate the full
marker-1 slice equal to a[1] to get its admissible sigma-B codes,
then union these slices, recording all possible matchable B loads.

At 256,695,951 triples all 256 loads are matchable. Another 111,824
have at least 241 matchable loads directly, making the complement
smaller than the minimum B-profile size 16. At the 537 remaining
triples, bring the set back to the old B palette and take its tau
closure, because each old B profile is stable under tau. After
this legitimate enlargement, the same complement argument works
in every instance. The checker verifies tau stability and cardinality
of all lower B profiles, and compares all 256 B-code decisions
to the direct 1024-bit physical-fork oracle on all 537 deepest
triples plus the first triple in each A row, 156,928 comparisons.
No weaker support test or restriction on the partners of B is needed.

The previous graph-projected row proof yields exactly 256,217,928,665
ordered quartets in this two-swap normalization, or 507,931,423,256
with only the common-label swap. The optional Python row census
independently checks the normalization and projected count.

Replay: `./replay.sh ROOTED_PROFILE_CATALOGUE [HASHED_CACHE]`.
Use C++20 and Lean 4.27. The optional cache is hash-checked; omitting
it regenerates the reduced role graph exactly from the pinned input.
This is a finite C++ calculation with ordinary Lean inverse controls,
including `DenseInverse.lean`'s cardinality proof, not a single kernel
theorem about all graph instances.
