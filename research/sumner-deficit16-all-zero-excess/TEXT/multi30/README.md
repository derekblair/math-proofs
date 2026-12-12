# Order-30 descent of the full multi-branch residual

This proof gives the same disjoint increment of 2,019,975
zero-incoming-excess cases for n=30 as already certified for n>=31.
It raises the order-30 stable-family lower bound to 5,536,263,506
of 5,536,584,066 in every tournament of order 57.
320,560 sole-order-14 raw residuals remain unproved.

Most proofs are descended by the directed-spine and adaptive median
queue lemmas in DESCENT.md, not by inferring a smaller-host theorem
from an existence claim at a larger host. The remaining literal
cases all pass a separate actual host-57 exact replay.
Its 63,911 model/tree comparisons are over 1,730 literal trees;
widths 3, 4, 5, 6, 7 appear 72, 1,131, 83, 436, and 8 times.
No unresolved literal remains.

## Inputs and verification

The compact input contains the exact high-width fail-only lists
already hash-pinned in both order-31 replay packets and the full
1+13 adaptive roster. In order:
* 413 pooled 4+10 width≤5 misses (hard6.ndjson from Seven-Shapes);
* 3 small-shape width≤5 misses. After regenerating small6.ndjson
  from Seven-Shapes, run `OPEN=small6hard.ndjson node adaptive.js
  small6.ndjson 5 > SMALL5.json` (one line) and compare the exact
  archived SMALL5.json and PIECES.sha256 digest;
* 24 5+9 and four 6+8 width≤5 misses, and no 7+7 misses
  (big/59/hard.ndjson, big/68/hard.ndjson, big/77/hard.ndjson,
  from Last-Four-Multi);
* all 1,286 1+13 literals (1+13.ndjson from Last-Four-Multi).
The independent Python input checker reconstructs the exact signed
canonical forests, matches every piece hash, and rejects duplicates.
For data regeneration, the prerequisite replay scripts use temporary
directories; omit their EXIT cleanup traps in a scratch copy to keep
the named, hash-checked intermediate files.

Run `bash replay.sh` to verify every byte, literal, and actual
median pattern/embedding witness. No network is required.
