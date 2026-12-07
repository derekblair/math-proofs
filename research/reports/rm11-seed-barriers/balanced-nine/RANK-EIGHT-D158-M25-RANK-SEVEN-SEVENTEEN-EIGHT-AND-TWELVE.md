# Two more count-17 slots excluded

Two normalized slots in the 25-point, affine-rank-eight, weight-136,
half-distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
have no extension. These are exact external computations, not
Lean certificates. The full conjecture remains open.

| Slot `(q,p,a,z,h)` | Fixed side | Fixed row orbits | Lift branches | Local pins |
|---|---|---:|---:|---:|
| `(1,8,0,127,1)` | Active | 1,574 | 47,406 | 22,841 |
| `(0,12,0,67,1)` | Inactive | 34 | 11,534,608 | 7,022 |

The eight-active slot shares the fixed active bank with the
[zero-quota slot](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-EIGHT-ACTIVE-Q0.md).
The inactive quota changes; the reverse-conditioning replay separately
enumerates 23,703 canonical phases. All 1,574 representative logs
were validated.

The twelve-active slot has 2,754 attained inactive rows and 34 orbits,
not the 33 from [radical 7](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-TWELVE-ACTIVE-Z7.md).
All 11,280 shard seals and branch indexes were validated. This closes
the twelve-active count class within count 17.

Both final checkers rejected every opposite-side call: 22,841 at quota
one for the first slot, and 7,022 at quota zero for the second.
The separate Walsh checker recounts both totals and verifies 256
direct controls per slot.

Concatenate [part 0](m25-r7-k17-twelve-eight-next-part-00),
[part 1](m25-r7-k17-twelve-eight-next-part-01),
[part 2](m25-r7-k17-twelve-eight-next-part-02), and
[part 3](m25-r7-k17-twelve-eight-next-part-03), then base64-decode.
Gzip SHA-256: `a5c797f07a28f7a6b35942c76f922359bd2305f6f40dcbf6ffa4ec899df85bc8`.
Run `bash replay.sh` after extraction. Both live campaigns completed;
the full extracted replay has not been repeated.
