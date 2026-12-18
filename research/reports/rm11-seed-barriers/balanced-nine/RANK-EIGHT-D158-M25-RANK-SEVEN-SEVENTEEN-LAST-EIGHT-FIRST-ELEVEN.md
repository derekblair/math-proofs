# All eight-active slots ruled out in count 17

Two further normalized slots of the 25-point, affine-rank-eight,
weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
have no extension. This is exact external computation, not a Lean
certificate. It does not settle the open problem.

| Slot `(q,p,a,z,h)` | Side fixed | Row orbits | Lift branches | Local pins |
|---|---|---:|---:|---:|
| `(1,8,1,127,1)` | Active | 3,555 | 50,304 | 2,568 |
| `(0,11,0,31,0)` | Inactive | 17 | 7,628,845 | 7,134 |

The rooted enumeration visited 462,655,850 nodes for the first
slot and retained 3,515,340 attained rows before orbit reduction.
Its 3,555 representative logs contain 25,152 canonical phases.
This completes the eight-active class in count 17.

For the second slot, 1,014 attained rooted rows reduce to 17
orbits. The audit checked all 7,459 shard seals and branch indexes.
Both opposite-side implementations rejected all pins in both
slots. A separate audit recounted their respective 2,568 quota-one
and 7,134 quota-zero calls and checked 256 direct Walsh controls in
each slot.

The count-17 ledger is now 34 of 40 scopes excluded. Open scopes
are `(0,9,0,31,0)`, `(0,9,0,79,0)`, `(0,10,0,127,1)`,
`(1,10,0,127,1)`, `(1,10,1,127,1)`, and `(0,11,0,79,0)`.

Concatenate [part 0](m25-r7-k17-last-eight-first-eleven-part-00),
[part 1](m25-r7-k17-last-eight-first-eleven-part-01),
[part 2](m25-r7-k17-last-eight-first-eleven-part-02), and
[part 3](m25-r7-k17-last-eight-first-eleven-part-03), then base64-decode.
The gzip SHA-256 is
`166ce4e561b7724bee3ed5e931ea485da2f8998f9be7240e1e26e2fde1d7da13`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live campaigns and independent checks completed as above; the
full archived replay has not been repeated.
