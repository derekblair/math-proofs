# The first 26 short-side count-15 cases are excluded

Exact computation excludes 26 of the 128 normalized rank-seven
short-side count-15 cases in the 25-point minimum-cut-eight, affine
rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
These are restricted external computations, not Lean certificates or
a solution of the published problem.

The ordinary conditional search finished 22 cases: 18 output no
pins, and four output 96, 96, 98, and 312 pins. Both opposite-side
checkers rejected all 602 quota-zero calls. A separate Walsh checker
recounted their quotas and directly checked every pin except that
it sampled 256 of the largest 312-pin bank. Twenty time-limited
attempts were not counted as exclusions by the ordinary search.

A rooted fixed-bank and modular join replay finished four of those
timed-out cases, closing the fourteen-active class at count 15.
Each fixed inactive bank has exactly one attained row and one
orbit, with a stabilizer of size 144.

| Normalized case `(q,p,a,z,h)` | Lift branches | Local pins | Opposite quota |
|---|---:|---:|---:|
| `(1,14,0,7,1)` | 4,964 | 0 | none |
| `(1,14,0,67,1)` | 5,062 | 0 | none |
| `(2,14,1,7,1)` | 9,759 | 6 | 2 |
| `(2,14,1,67,1)` | 9,979 | 8 | 2 |

The exact audit checked every index across 30 shards. Both
opposite-side implementations rejected all 14 quota-two calls;
all 14 also passed direct Walsh controls. The archive contains
the 22 ordinary terminal receipts, full modular seal summaries,
and the independently checked outcomes and pin hashes.

Concatenate [part 0](m25-r7-k15-first-block-part-00),
[part 1](m25-r7-k15-first-block-part-01), and
[part 2](m25-r7-k15-first-block-part-02), then base64-decode.
The gzip SHA-256 is
`3413401d6725a64355b2324438c17ce6cf3a32f99dc23bf3340528decf2b820d`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The individual live computations and audits finished; the fresh
combined archive replay has not yet been confirmed.
