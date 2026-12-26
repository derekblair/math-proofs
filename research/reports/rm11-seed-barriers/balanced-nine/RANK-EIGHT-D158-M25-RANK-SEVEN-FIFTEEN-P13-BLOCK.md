# Eight more count-15 cases are ruled out

Exact external computation now rules out 34 of the 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
This is not a Lean certificate or a solution of the published problem.

These eight thirteen-active cases had timed out in the ordinary search.
The inactive bank has one orbit per case. The audit validated every
branch index across 175 shards. Independent quota and Walsh checks
matched both opposite-side checkers, which found zero survivors.

| Slot `(q,p,a,z,h)` | Lift branches | Local pins | Opposite calls per mode |
|---|---:|---:|---:|
| `(0,13,0,31,0)` | 13,858 | 0 | 0 |
| `(0,13,0,79,0)` | 40,409 | 0 | 0 |
| `(1,13,1,31,0)` | 14,026 | 12 | 24 |
| `(1,13,1,79,0)` | 41,013 | 36 | 72 |
| `(2,13,0,1,0)` | 8,831 | 3 | 3 |
| `(2,13,0,64,0)` | 1,719 | 1 | 1 |
| `(2,13,2,31,0)` | 14,069 | 190 | 190 |
| `(2,13,2,79,0)` | 41,042 | 562 | 562 |

A positive zero quota can be rooted at the first orbit containing a
chosen zero. This does not require the zero to be unique: the stabilizer
cannot change that orbit, and its transitivity sends some chosen zero
there to the orbit representative. The enumeration keeps every choice
of the other zeros and both signs. The full-key reduction then removes
duplicate rows. The generalized rooted and unrooted implementations
agreed on the fixed representative rows of the two quota-two controls,
a separate empty quota-three control, and the quota-zero control.

The [first block](RANK-EIGHT-D158-M25-RANK-SEVEN-FIFTEEN-FIRST-BLOCK.md)
also passed a fresh run from its published archive. The
[recorded replay](m25-r7-k15-first-block-replay.log) has SHA-256
`20e692456c9f13e425bdbb6a85f4071013625744977a11df38556527117f5110`.

For these eight cases concatenate [part 0](m25-r7-k15-p13-part-00),
[part 1](m25-r7-k15-p13-part-01), and [part 2](m25-r7-k15-p13-part-02),
then base64-decode. Gzip SHA-256:
`b79501aacb81355ca10f1304f2baa1f18930f6afa67122695dac60f23ee99dfe`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
Live audits completed; a fresh whole replay of these eight cases
from the extracted archive has not yet been confirmed.
