# Route each signed orbit to only one correction shard

The current left-prefix symmetry check does not make mean replay
globally unique across shards. A full-support rule can, without
changing the shard partition: among the chart stabilizer images
of a correction support, retain only the lexicographically least
sorted support. Keep the existing signed-orbit deduplication within
its shard.

Why this retains a representative: If a prefix of the least sorted
support had a strictly smaller stabilizer image, the prefix of the
transformed full support would be at most that image. The full
transformed support would then be strictly smaller, a contradiction.
Thus a least-support representative already survives the existing
left-prefix symmetry check. The normal, coset, palette, quota, and
sign metadata are still expected to travel with each stabilizer
image, as required by the existing signed-orbit reduction.

Why it avoids cross-shard repeats: The least sorted support is unique
as a set. Its left half, and therefore its left-half XOR residue,
depend only on support, not signs. Every orbit representative with
that support goes to the same residue. The existing signed-orbit
deduplication can then distinguish different sign orbits there.
Do not compare interleaved (point, sign) keys to choose the globally
least support: early signs could choose a larger support whose prefix
was pruned.

A complete small differential with the coordinate-permutation subgroup
on a three-dimensional binary cube checked 5,264 signed supports.
Both routes retained all 1,156 exact signed orbits. The left-prefix
only route kept 1,562 residue-orbit entries; the least-support route
kept 1,156. No claims about the full problem, actual search timing, or
working production integration follow from this control. To integrate,
apply the support test before per-residue orbit deduplication, and
compare the complete canonical key union with the established run
before using it in production.

## Complete real-chart control

On chart 59, 12 corrections and all eight residues, the C++
variant and baseline produced byte-identical unions of 110 signed
canonical keys. The baseline emitted 212 residue-orbit entries;
the variant emitted 110, exactly one per key. This removes 102
redundant entries (48.1%) on this control. With a single possible
quota at k=12, these are also 102 avoidable mean calls in that
particular zero-survivor replay. No separate end-to-end timing or
worst-case improvement was measured. No production setting changed.

Reproduce with the attached isolated patch, compiled with C++20,
-O3 and -mpopcnt, then run
`bash compare-full-support-union.sh EXPERIMENT_BINARY 59 12 76 8`.
The capacity counter intentionally counts only emitted representatives
when enabled; compare exact key unions rather than nominal prefilter
counters. Dense signed stabilizers and both correction split sizes
still need separate controls.
