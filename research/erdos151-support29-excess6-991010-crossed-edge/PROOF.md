# Two more status words by the forced crossed-endpoint edge

Scope: the order-62 surplus-six support-29 profile `(9,9,10,10,8^25)` in Erdős #151. The two exceptional status words `200020` and `200230` have no completion under the prior certified local-core restrictions. This is a finite computation, not a Lean proof or a claim about the other status words.

Use the existing signed packet enumeration and the previous forced-spare/Q-path shape restrictions. The copied whitelist is restricted to precisely the two replayed status words; entries for any other word are unused. The new local implication is a forced edge, derived as follows.

An ordinary source `u` sends a low bridge to an ordinary high-bearing receiver `v`. After the distinct-parent ordinary receiver restrictions, write their respective high-neighbor pairs as `{x,y}` and `{x,z}`. The two high-neighbor pairs are independent. Both `x` and `y` are neighbors of `v`, since they are the two common neighbors of the sending bridge. In the eight-vertex link of `v`, the two high slots `x,z` have degree four each and exactly two common slots. After deleting the high slots and their two common slots, four slots remain; each is adjacent to at most one high slot, and there are four incidences to account for. Therefore every remaining slot attaches to exactly one high slot. The neighbor `y` is distinct from both high slots and does not attach to `x`, since `x,y` are independent; hence it attaches to `z`. Thus `yz` is a required edge. The replay discards a send if that edge is already signed absent, and otherwise requires it during packet assembly. Previously enumerated reciprocal bridges are unaffected.

For both words the two packet modes exhaust their options without producing a single seed. The signed completion positive control is the 21-vertex Fano flag graph in both modes; it does not serve as an exhaustiveness check for this new local implication.

## Five other exact completions

The independent five-word packet (`000020,003320,200000,202030,302200`) uses the prior solver without the new forced-edge constraint, so the new implication is not necessary for these five decisions. Both complete modes produce identical signed seed sets, and both signed-completion modes exhaust the canonical representatives with zero caps and zero completed realizations. The exact receipts for both sets are pinned by their manifests; no cases with partial logs are counted.

The two packets are disjoint and were all live after the earlier 940 exclusions. The ledger audit reconstructs the earlier survivors as the 112-word input minus all independent chart/ledger and 75-word packet exclusions, without double-counting their intersections. The resulting count is 947 of 973 words ruled out, 26 unresolved. This does not resolve the profile or the original problem.
