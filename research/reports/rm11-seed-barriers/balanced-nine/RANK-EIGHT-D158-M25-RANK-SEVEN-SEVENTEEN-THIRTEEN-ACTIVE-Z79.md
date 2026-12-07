# Two thirteen-active slots excluded at radical 79

In the count-17, 25-point, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the normalized slots `(q,p,a,z,h)=(0,13,0,79,0)` and
`(1,13,1,79,0)` have no extensions. This is an external exact
computation under the existing reduction, not a Lean proof.
Other count-17 slots and the full conjecture remain open.

The two inactive banks each have 180 attained rows and three fixed
orbit representatives, in contrast to
[radical 31](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-THIRTEEN-ACTIVE-Z31.md).
Separate stabilizers transport each bank and its signed scalar menus.
All 1,344 shard seals cover 1,373,354 branches of the affine parity join.

| q | Fixed row orbits | Lift branches | Local pins |
|---:|---:|---:|---:|
| 0 | 3 | 686,985 | 1,442 |
| 1 | 3 | 686,369 | 10,116 |

Both opposite-side checkers reject all 13,000 quota calls on the
11,558 local pins. The separate audit recounts both quotas and
validates 256 direct Walsh controls.

Concatenate [part 0](m25-r7-k17-p13-z79-part-00) and
[part 1](m25-r7-k17-p13-z79-part-01), then base64-decode.
Gzip SHA-256: `6b1295b79487a4f22de9193638e99eaddca15b6f71c89c9eca58e671ec3c7d16`.
Run `bash replay.sh` after extraction. The live stages completed;
the full extracted replay has not been repeated.
