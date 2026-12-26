# Twenty-one more short-side count-15 cases ruled out

Exact external computation now excludes 73 of 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
These results are neither Lean certificates nor a solution of the full
problem.

The twelve new six-active cases close that class. Fixing the active
half leaves 1,825 rooted row orbits, giving 220,090 canonical phases
and 440,180 exact lift branches. The audit extracted 106,650 local
pins. Both opposite-side checkers rejected all 125,836 calls.

The nine new eleven-active cases are the six zero-quota cases and
the three tuples `(1,11,0,1,0)`, `(1,11,0,31,0)`, and
`(1,11,0,64,0)`. Fixing the inactive half leaves 35 row orbits.
The audit checked 9,178 shards and 9,380,086 lift-branch indexes
and extracted 2,534 local pins. Both opposite-side checkers rejected
all 4,194 calls. Eleven other cases in this class remain open.

For each nonempty pin bank, a separate audit recounted the quotas
and checked up to 256 direct Walsh transforms.

Concatenate [part 0](m25-r7-k15-p6-p11-part-00),
[part 1](m25-r7-k15-p6-p11-part-01),
[part 2](m25-r7-k15-p6-p11-part-02), and
[part 3](m25-r7-k15-p6-p11-part-03), then base64-decode.
Gzip SHA-256:
`6026b52c0634f6f19c579b22b20eff6475d1bc29782a20b07445981dd2f48bd5`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live stages and separate audits finished. A whole replay of this
combined extracted archive is still unverified.
