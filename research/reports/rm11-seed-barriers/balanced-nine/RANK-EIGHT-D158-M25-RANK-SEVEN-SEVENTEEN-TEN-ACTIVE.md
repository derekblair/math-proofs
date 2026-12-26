# All ten-active slots ruled out in count 17

Three further normalized slots of the 25-point, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
have no extension. This is exact external computation, not a Lean
certificate. It does not settle the open problem.

| Slot `(q,p,a,z,h)` | Inactive row orbits | Lift branches | Local pins | Opposite-side quota calls |
|---|---:|---:|---:|---:|
| `(0,10,0,127,1)` | 2 | 334,626 | 3,526 | 7,052 |
| `(1,10,1,127,1)` | 2 | 630,881 | 8,896 | 8,896 |
| `(1,10,0,127,1)` | 8 | 1,861,189 | 51,480 | 51,480 |

The first two slots have the same inactive zero quota `q-a=0`.
Independent rooted runs gave byte-identical banks of 720 attained
rows and two orbits. Their active phase and lift campaigns ran
separately. The last slot had 450 attained rows and eight orbits.
The audits checked every branch index in 328, 617, and 1,824
shards, respectively.

Both opposite-side implementations returned zero live calls in
all three slots. The independent checker verified 256 direct
Walsh controls per slot and recounted all quotas. In particular,
the first slot requires **both** quota zero and quota one, not
just a single call per local pin; the other two require quota one
only.

The count-17 ledger is now 37 of 40 scopes excluded. Open scopes
are `(0,9,0,31,0)`, `(0,9,0,79,0)`, and `(0,11,0,79,0)`.

Concatenate [part 0](m25-r7-k17-ten-active-part-00) and
[part 1](m25-r7-k17-ten-active-part-01), then base64-decode.
Gzip SHA-256:
`606753dd595cd88f1bb06bd3e60d7eb7f6ed3c316aa3814ab3285c66b43b1d02`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
A fresh run from the extracted archive also passed. The
[recorded replay](m25-r7-k17-ten-active-replay.log) has SHA-256
`08d7169a296ad9453f1c2c3a4c14803572c1ec1c8cad59c9472d563b75bfe155`.
It repeats the finite exact computation, not a Lean proof.
