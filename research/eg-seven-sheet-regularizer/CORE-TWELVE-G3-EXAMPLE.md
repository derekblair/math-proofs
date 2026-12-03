# The gain-(1,1,3) partial core bound is sharp, but this core cannot be completed

For the weighted K4 lift of CORE-THIRTEEN.md, the twelve full orbits in
`g3-k12-core.txt` are position-disjoint and give a simple partial cubic
completion with no C4, C8, C16 or C32. The thirteen-orbit upper bound
therefore gives the exact maximum of **12 for partial cores** of this
starter. This does not construct a target-free cubic graph.

The twelve full orbits pair 168 of the 210 degree-two vertices. For each
of the 861 unordered pairs among the 42 remaining deficient vertices,
the certificate gives a simple path in the existing partial graph of
length 3, 7, 15 or 31 between them. Adding the corresponding edge would
close a target cycle before any other matching additions are made.
Consequently **this particular core cannot be extended even by one
legal first matching edge**, let alone to a cubic graph. Neither this
nonextension certificate nor the sharp partial-core count establishes
nonextendibility of every other target-free twelve-orbit core.

Run `bash replay_g3_k12_example.sh` alongside the published
`shape_replay.py`. The C++ checker enumerates simple half-paths and
tests internally disjoint pairs with the same endpoints. For absent
cycles it is exhaustive: every simple even cycle splits into two
such paths; any cycle can be translated so that one vertex in its
least quotient position lies on sheet zero. The independent Python
checker then checks the exact deficient vertices and every literal
path obstructing a matching edge.
