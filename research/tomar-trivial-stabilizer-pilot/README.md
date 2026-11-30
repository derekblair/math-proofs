# Tomar pencil: exact trivial-zero-stabilizer pilot

This is a bounded deterministic experiment, **not** a resolution of the
trivial-stabilizer stratum or of the plane question. It applies within the
nonconcentrated, four-subplane pencil profile and its normalized grids.
Primary problem: https://hexagonmath.org/pdf/2611.00389v1 .
Technical background: https://github.com/derekblair/math-proofs/pull/165 .

## Scope and stable IDs

`master.js` repeats the established complete zero-group census, emitting the
223,510 packets of trivial zero stabilizer in deterministic traversal order.
Their 3,095,136 chart orbits (12,380,544 raw assignments at those packet
representatives) form a rank interval. For sample size 4,096 use the chart
with rank floor((2*i+1)*3095136/(2*4096)), for i=0,...,4095. This gives one
fixed midpoint per chart-rank stratum, not an iid sample of packets. Each
hash is SHA256 of exactly the ASCII bytes
`tomar-trivial-v1:<three comma-separated masks>:<literal grid ordinal>\n`.
The master order and masks are part of this versioned convention. No ranking
or statuses are inferred from hashes; explicit arrays retain actual IDs.

At trivial zero stabilizer, the compatible plane action is the Klein four
group, acting by the even subsets of the three grid transpositions. Any
grid differs from its transpose: equality would force each row to be one of
three columns, violating transverse singleton intersection. Each grid pair
has a unique min and max ordinal. The two least representatives of the eight
orientation patterns are (min,min,min) and (min,min,max), classified by flip
parity. The independent full relabel loop checks sampled packet grids against
these representative ordinals.

## Fast exact grid ordering

Independently generate both unordered partitions of each nine-edge packet
into three matchings, keeping transverse pairs (all intersections singleton).
Recover the original exhaustive DFS first-occurrence order: each grid
occurs first at its lexicographically least row-major array over all row and
column permutations (DFS visits lexicographically). The least edge fixes
its row and column first; this row's other edges order the other columns;
the first column's other edges order the remaining rows. Sort on that key.
The full 4,096-chart manifest is byte-identical with and without this
replacement. Per-packet sampling indexes exact ordinals, not unordered
grid counts.

## Tests and limitations

Use six unordered shared lines (reversal preserves the partition of the same
points off the shared line). The projected chart gate stops at full support;
on any negative, compare exact projected rows with the independent
first-missing-zero recursion. For each other chart enumerate the eight
gauge-fixed one-zero signs and independently count with literal Latin
tables; verify pair coverage of each emitted exterior. For each such
exterior compare concrete support with independent geometric exact-cover
rows, then inside tangent states and exact pair-cover as needed. If every
unordered line admitted a pair, that would *not* establish a common choice
of the four interiors, much less an ambient plane. The PG(3,3) positive
control checks 1296 matching rows and three admitted interior pairs along
the chosen line. A projected rejection legitimately bypasses the affine
emitter; no claim is made about whether their one-zero transversals exist.

This finite sample uses exact JS and written reductions, not a Lean
formalization of the entire census or incidence geometry. No population
zero-survivor inference is licensed.

## Replay and future shards

Use Node.js, Python 3, and Bash with `./replay.sh`; optional
`TOMAR_FULL_REFERENCE=1` cold-checks the original manifest generator as well.
The default two concurrent workers can be reduced with `TOMAR_WORKERS=1`.
`node shard-ranks.js 4096` prints disjoint exhaustive intervals; a later
authorized run can make each manifest via
`TOMAR_FAST_GRIDS=1 node manifest.js --range START STOP` and use
`TOMAR_MANIFEST=that-file.log TOMAR_FAST_GRIDS=1 node run.js`.
No exhaustive shards launched. New pilot or global shards must retain
actual identities and independently audit every negative; decide ordering
of the two necessary gates only after comparing measured performance.

## Observed pilot results

Of 4,096 chart representatives (4,047 packets), 49 failed projection, 4,023
had no affine one-zero exterior, and 24 emitted 52 exteriors. The concrete
gate rejected 51 for missing exterior tangent support and one for lack of
an interior state; all 52 rejections occurred at the first line (0,1).
There were no survivors and no pair-cover fallback was needed. These are
sample counts, not estimates of population prevalence.

The two literal option builders enumerate the same Latin tables, slopes,
and gauge options. The compact builder first forms each twin's six-point
bitset using cached singleton bits, then combines the three twin masks
only when disjoint. Since a twin's three zeros are distinct and each
contributes one slot in each of two different colors, it has no internal
duplicates. Pairwise disjointness of masks is exactly the old per-bit
no-duplicate test. The same `(108-bit mask, sign)` multiplicities feed the
unchanged exact-cover count. All four optimized shard outputs match the
baseline byte for byte. The optimized run recorded ~93.13 user CPU seconds
and ~5.16 system CPU seconds total, largest peak RSS 370,136 KiB. A linear
planning extrapolation gives ~19.5 user CPU hours for the s=1 full scope,
not a runtime bound; wall time depends on available sustained throughput.
A separate 64-chart timing is in STAGE.log (legacy literal, fast grids).

## Receipt-based production interface

`node worker.js START STOP RECEIPT_DIRECTORY` runs one half-open interval
in both tested optimized modes, checking its exact ordered status IDs and
coverage conservation. Recommended initial range size: 512–1024 (record
RSS and exact chart counts before making ranges larger). `worker.js`
creates an exclusive attempt-specific start receipt, verifies the complete
status vector and records a SHA256 over its exact stdout bytes plus the
manifest digest. It retains concrete survivors if any, then commits an
exclusive done receipt atomically. A manually interrupted run with only
a start receipt (or stale temporary manifest) does not cover any range.
A valid existing done receipt with the same source signature is skipped
on rerun; use a new directory after changing source. No giant status logs
are written in a production sweep. Rerun an interval in a fresh directory
to verify digests independently, not just the resume shortcut.

`python3 combine-receipts.py RECEIPT_DIRECTORY START STOP` rejects overlap,
checks source fingerprints, start/done pairing, counts and candidate
conservation, and lists all gaps rather than inferring coverage from
file counts. The aggregate scope digest binds the exact sorted ranges
and both per-range digests. A production status digest is a reproducibility
commitment, not a proof by itself. Use no more than four heavy workers,
with separate receipt directory per code version. No full run was started.
