# Rank-six class-zero count twelve excluded

The 25-point minimum-cut-eight chart at half-distance 158 and weight
136 cannot have a rank-six class-zero short-side correction of
count twelve. This closes the count-twelve chart by exact computation.
It does not settle the rank-six counts fourteen or sixteen,
other signed classes, or Lou–Xu–Wang Open Problem 1. The chart
reduction and computations have not been certified end-to-end in Lean.

The admissible zero-site quota is at most 18−12=6, so the seven
disjoint cases in the table cover this chart. This note supplies
the final quota-four case.

| Zero-site quota | Signed orbit bank size | Opposite quota tests | Scope |
|---|---:|---:|---|
| 0 | 1,674 | 5,022 | [Exact independent replay](RANK-EIGHT-D158-M25-R6-J0-K12-Q0-EXCLUDED.md) |
| 1 | 8,493 | 16,772 | [All XOR residues](RANK-EIGHT-D158-M25-R6-J0-K12-Q1-Q2-EXCLUDED.md) |
| 2 | 13,228 | 16,920 | [All signed zero pairs](RANK-EIGHT-D158-M25-R6-J0-K12-Q1-Q2-EXCLUDED.md) |
| 3 | 7,596 | 9,600 | [All signed zero triples](RANK-EIGHT-D158-M25-R6-J0-K12-Q3-EXCLUDED.md) |
| 4 | 1,943 | 3,476 | This report |
| 5 | 286 | 286 | [Exact empty-menu replay](RANK-EIGHT-D158-M25-R6-J0-K12-Q5-EXCLUDED.md) |
| 6 | 0 | 0 | [Exact no-pin exclusion](RANK-EIGHT-D158-M25-R6-J0-K12-Q6-EXCLUDED.md) |
| Total | 33,220 | 52,076 | Zero survivors |

### Final quota-four case

The signed atlas has 3,056 representatives, independently expanded
to all 2,610,960 labelled signed four-site zero supports. After
fixing those four sites the other eight corrections have fixed
base signs. The first 768 atlas representatives use the existing
packed conditional join. The remaining 2,288 use the reusable
four-plus-four static bank. Either method retains representatives
of the necessary conditional symmetries; the static bank actually
retains all body supports for the fixed zero pattern.

In the static posting index only 11 parity-homogeneous masks of
left disagreement counts are possible. Indeed, at a fixed
frequency each admissible residual palette value is 2 mod 4,
so the right disagreement count fixes the parity of the left
count. Store precisely these masks and enforce strict ordered
splits. This reduces the reusable index size and does not add
a new exclusion criterion. On the first 128 conditional cases,
the static bank retained all 1,536 raw pins in exactly the same
two signed orbits as the legacy join.

The complete mixed run emits 98,161 signed pins. An independent
integer-character replay checks every pin, and independent full
signed group re-expansion covers all of them by 1,943 distinct
representatives. Both optimized and plain versions reject all
3,476 opposite quota tests. The independent ordinary-menu
builder yields 4,697 menus, of which only 20 meet the
frequency-by-frequency scalar test. A standalone exact subset
check explores 97,562 search nodes and rejects all 20 menus:
none has a simultaneous scalar-feasible subset. This last
comparison does not call either optimized opposite solver.

### Replay

Use the higher-quota atlas and audited rank table. Strip source
prefixes and compile the attached batch solver and the independent
static bank with C++20. Compile the existing orbit and opposite
executables as described for quota five. Use the baseline runner
with argument 768 for its first 12 shards, then
`bash run-k12-q4-mixed.sh`. The mixed driver checks every shard
and invokes the final signed-orbit and opposite checkers.

To independently replay the ordinary stage, use
`previous-k10/audit-m25-scalar-means.py` on the supplied signed
orbit bank, then use `AuditK12OrdinaryOccupancy.cpp` from the
quota-zero report to enumerate the ordinary subset choices.
The base64 xz orbit bank is included. Compressed SHA-256:
`0d51ecda0b9b757050b02a5630e599f5012321255c08d14665a1c348e0557e59`.
Decoded text SHA-256:
`490a30856e6813fdd973b8dbe48e4dfa6ba76bd13e8e97bae2f16b8f0da9c9a0`.
