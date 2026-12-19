# Two-edge common core with a three-support middle twig

In a robust six-mark no-flow tree, consider a common intersection I
of the six mark Steiner subtrees consisting of a path with two
edges. Each leaf has two exterior arms with disjoint support
partitioning the labels into (2,4) or (3,3). The one exterior twig
at the middle vertex has support size three. We exclude this scope,
complementing the support-one and support-two packet. We do not
assume the two exterior partitions must differ: equal end
partitions now also occur in the exact geometry loops.

The proof uses the exact rooted four-mark input (covers all outer
and middle twig types after removing pure pair periods) and
the robust unconstrained-relative five-mark theorem, which
eliminates pure pair periods in a putative obstruction by merging
and restoring that pair. No assumption that any profile itself
is a globally robust tree is necessary.

As in the previous two-edge proof, normalize the right stem
to physical 1. First compile the literal profile on the left
end edge; to pass through the middle vertex, rotate that
left profile to stem 2 and the middle twig to stem 3, add
their physical loads by XOR, take both relative choices via
the global swap 2↔3, and combine their paired clipped
cuts with the same min-plus rule. The sixth coordinate is
forced by conservation. The independent Python test checks
1,435 literal middle combiner outputs, including every paired cut,
using full six-coordinate loads and no packed C++ rotations.

Fix a left partition and enumerate all right partitions and
middle three-label sets up to simultaneous relabeling. Endpoint
types are unordered; fix (2,4) first in the asymmetric case.
The exact counts are 18,11,7=36 relative role orbits. An
independent Python test classifies the same orbits by 2×2×2
tables of label membership in the selected parts of the two end
partitions and the middle support, rather than relying on the
stabilizer implementation.

Only the middle-arm color profile is compressed in the first
pass. There are 58 exact oriented three-support profiles.
For each, choose a same-support contained inclusion-minimal
profile from the six minima, and keep the pointwise Pareto
union of the paired upper cut caps of every profile assigned
to that stencil. This is independently regenerated and checked
for all members and all six paired envelopes. A matching
lower profile or an impossible cut upper envelope eliminates the
entire cohort safely. Otherwise restore every exact color/cut
profile from that middle cohort before deciding compatibility.

The coarse pass covers 85,401,841,236 implicit pairs across
all orbits, of which 8,757,414,024 satisfy the necessary
singleton cut upper envelopes. 4,480 lower color pairs
do not intersect; 814 of those survive all relaxed cuts.
Restoring all 22,776 exact twig cohort choices leaves zero
candidates after their exact physical intersection and full
paired-cut tests. No solver cutoff or unverified SAT result
is used. This is an exact C++ case analysis with independent
Python controls and prior Lean input, not an end-to-end Lean
proof.

Run the source-only replay from adjacent prior four-mark
certificate shards, or supply their exact joined file.
