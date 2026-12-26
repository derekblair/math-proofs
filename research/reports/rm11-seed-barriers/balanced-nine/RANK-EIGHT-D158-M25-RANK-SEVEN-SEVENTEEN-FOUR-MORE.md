# Four more count-17 slots excluded

In the 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
four additional normalized count-17 slots have no extensions.
These are exact external computations under the existing reduction,
not Lean certificates. The count-17 case is not fully excluded.

| Slot `(q,p,a,z,h)` | Fixed side | Fixed row orbits | Branches | Local pins |
|---|---|---:|---:|---:|
| `(0,13,0,1,0)` | Inactive | 4 | 1,011,125 | 586 |
| `(0,13,0,64,0)` | Inactive | 3 | 343,204 | 204 |
| `(1,13,0,31,0)` | Inactive | 3 | 1,060,581 | 1,750 |
| `(0,6,0,127,1)` | Active | 65 | 2,824 | 8 |

The thirteen-active cases use the fixed-inactive affine parity
census. Its 2,364 shard seals and every branch number were validated.
The six-active case uses the
[reversed conditioning](RANK-EIGHT-D158-M25-RANK-SEVEN-SEVENTEEN-FOUR-ACTIVE-Z127.md):
166,992 attained active rows reduce to 65 representatives, and the
unknown inactive lift is enumerated separately for each. All 65
terminal logs and exact branch counts were validated.

Both final checkers reject all 2,556 eligible opposite-side quota
calls. The independent audit recounts all quotas and checks 256
direct Walsh controls in the thirteen-active bank and every one of
the eight six-active pins.

Concatenate [part 0](m25-r7-k17-four-more-part-00) and
[part 1](m25-r7-k17-four-more-part-01), then base64-decode.
Gzip SHA-256: `91804c431ffa52b7fcda84566d7bdd4b9caa6e05ebc0ab71285a64f3d1efef23`.
Run `bash replay.sh` after extraction. All live stages completed;
a full extracted replay has not separately completed.
