# Blockwise moment checks for inactive-phase enumeration

The [affine orbit tables](RANK-EIGHT-D158-M25-INACTIVE-AFFINE-PHASE-TABLES.md)
speed up orbit handling. A second change accelerates the independent
moment filters. For each block of eight phase bits and each of its
256 sign patterns, cache the lower and upper moment sums, base sums,
greatest common divisors of increments, and count of free positions.
These quantities combine exactly across blocks by addition and gcd.
If an interval check fails, the gcd checks can be skipped.

All 17 reference fixtures still match byte for byte, including
3,667,222 emitted phase records and all terminal counts. On one paired
run, the already optimized phase checker took 13.43 seconds across
the fixtures; adding the moment blocks took 2.16 seconds. The measured
speedup is for this phase stage, not the full search or an asymptotic
result. The remaining eight-active cases use the new checker; reference
replay remains available.

[Reproduction archive, base64](m25-r7-inactive-moments-1442-part-00).
Gzip SHA-256:
`840a204442d5bbcd6cba5127289ba0b4a29e0131cbe1715f665cfeaa70dd1904`.
Decode, extract and run `bash replay.sh` with a C++20 compiler.
The comparison was run on the live fixtures; a fresh archive replay
is pending.
