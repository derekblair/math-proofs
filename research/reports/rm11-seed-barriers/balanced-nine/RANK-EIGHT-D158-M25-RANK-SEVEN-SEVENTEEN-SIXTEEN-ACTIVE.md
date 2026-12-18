# Rank-seven count 17: the sixteen-active slots are excluded

Both normalized slots with sixteen active corrections are excluded in
the count-17, 25-point, affine-rank-eight, weight-136, half-distance-158
branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The slots have `(q,p,a,z,h)=(1,16,0,7,1)` and `(1,16,0,67,1)`.
This is an exact external exclusion under the existing reduction, not a
Lean proof. The full count-17 case and the conjecture remain open.

Each inactive bank contains one signed pin, and its stabilizer has 144
actions. For its fixed spectrum, every active phase menu has one entry or
two entries a distance eight apart. The phase orbit census covers all
4,194,304 quadratic patterns in each slot, preserving bentness, scalar
menus, and the fixed pin. The [modular lift method](RANK-EIGHT-D158-M25-RANK-SEVEN-ELEVEN-MODULAR-SLOTS.md)
now uses the three exact active targets 1,024 (energy), 2,048 (alignment)
and 128 (signed mass). With zero active corrections at centered zero
sites, an occupied spatial origin is allowed only if its centered value
equals the bent phase sign. Direct inverse checks enforce all signs and
both support counts.

| Radical character | Sealed shards | Lift branches | Exact local pins | Extensible pins |
|---|---:|---:|---:|---:|
| 7 | 153 | 4,886 | 8 | 0 |
| 67 | 157 | 5,000 | 16 | 0 |

Every branch and shard terminal was checked. The independent direct Walsh
audit validates all 24 pins; both opposite-side implementations reject all
24 at the sole remaining quota `p=1`.

Concatenate [part 0](m25-r7-k17-p16-part-00) and
[part 1](m25-r7-k17-p16-part-01) and base64-decode.
Gzip SHA-256: `a8225553bcbd8bdff2f680af698de268162d1fee5103fd9180bf25d8bd69b85e`.
Run `bash replay.sh` after extraction. All live stages completed; a
separate complete replay from the archive has not been performed.
