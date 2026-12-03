# Exact one- and two-edge filters without deck symmetry

These filters apply to arbitrary matching edges of the 210 degree-two vertices of the 238-vertex lift, not just invariant orbits. They do not decide the existence of a full matching that avoids all target cycles.

Enumerate the simple immutable paths between degree-two vertices to length 31. A proposed edge duplicates the base or creates a target cycle by itself exactly when the corresponding pair already has an immutable path of length 1, 3, 7, 15, or 31. For two proposed edges with disjoint ends, a simple cycle using both consists exactly of two vertex-disjoint immutable paths linking their opposite endpoints, whose lengths sum to 2, 6, 14, or 30. Conversely any such paths, with either valid way of joining endpoints across the paths, produce a literal simple target cycle. The code groups immutable paths by length and tests vertex-mask disjointness, allowing it to compute all exact unary exclusions and all binary incompatibilities among surviving edges without enumerating new 238-vertex graphs for each pair.

For the normalized (1,1,3) starting lift, 13,783 of the 21,945 candidate edges survive the unary filter. Exactly 16,039,415 unordered pairs among those survivors conflict by the two-edge rule. These are valid pruning constraints for noninvariant completion searches. They are not a claim that pairwise-compatible perfect matchings exist or that the pairwise constraints capture every longer-support cycle. No Lean.

~~~sh
g++ -O3 -std=c++17 asymmetric.cc -o asymmetric && ./asymmetric
~~~
