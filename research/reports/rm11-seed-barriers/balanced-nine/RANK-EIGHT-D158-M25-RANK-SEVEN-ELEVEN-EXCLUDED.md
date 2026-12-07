# Rank-seven count 11 is excluded in the 25-point branch

For affine rank eight, weight 136 and half-distance 158, the 25-point
minimum-cut-eight branch has no rank-seven signed chart with short-side
count 11. This is an exact external exclusion under the written
reduction for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is not a Lean certificate or a solution of the full conjecture.
The count-13, 15 and 17 rank-seven cases are not excluded by this result.

The capacity and paired-moment screen gives 7,903 slots, which reduce to
403 representatives under the 5,040 chart actions. A fresh replay of the
screen from the pinned chart and moment ledger reproduced the exact
normalized job set. Of these jobs, 120 have raw fibre seals and 277 have
conditional seals. The remaining six consist of:

* Three exact fixed-bank enumerations, totaling fourteen disjoint shards
  and 1,248 local pins.
* The [two active modular slots](RANK-EIGHT-D158-M25-RANK-SEVEN-ELEVEN-MODULAR-SLOTS.md),
  totaling 16,024 exact lift branches and five local pins.
* The [zero-active slot](RANK-EIGHT-D158-M25-RANK-SEVEN-ELEVEN-ZERO-ACTIVE-EXCLUDED.md),
  already excluded by its own opposite-side computation; it does not
  enter this union.

The combined stream contains 4,199,630 local pins. The exact refined
global quotient keeps 64,096 representatives. The optimized opposite-side
checker makes 93,342 calls and finds no survivor. The independent audit
recounts every quota and verifies 256 direct Walsh controls from the
representative stream. The [plain checker](m25-r7-k11-plain.log)
independently completed the same 93,342 calls with zero survivors. To
repeat it after the archive replay, run:

```sh
W14_TOTAL=18 ./oppPlain 11 85 7 0 1 stage-1852/m25-moments/case-7-0.base 8 <global.pins
```

Concatenate [part 0](m25-r7-k11-final-part-00),
[part 1](m25-r7-k11-final-part-01), and
[part 2](m25-r7-k11-final-part-02), then base64-decode.
Gzip SHA-256: `eb9bcb27472563cc0b8b89ad2eb43e996a7dd3bffd34d991dd2c41936b1fa77a`.
After extraction, `bash replay-k11.sh` regenerates the local bank and
global stream from compact inputs. The archive contains local file hashes,
not the multi-million-row raw bank. The live stages and independent
quota audit ran to completion; the whole regeneration script has not
been rerun end to end from the extracted archive.
