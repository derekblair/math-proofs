# Chart 15 excluded at ten and twelve signed corrections

Both weight-82 scopes at chart 15 are terminal, each over its eight
left-XOR residues. At ten corrections, 39,653,489,282 ordered pairs
passed the size and budget bookkeeping; 2,220 physical mean tests
found no survivors. At twelve corrections, the corresponding counts
were 24,973,842,292 ordered pairs and 2,048 mean tests, again zero
survivors. Physical orbit checks can repeat across shards.

The aggregate is now 19 of 167 exact external exclusions in the
rank-eight, 31-point, minimum-eleven branch. These do not certify the
search or the original Lou–Xu–Wang problem in Lean.

## Restartable physical blocks

The driver seals the quotient's full pin stream and divides it into
disjoint consecutive blocks. It records SHA-256 for those files, the
representative and the three executables. A completed mean block is
saved atomically. Restarting checks provenance and reuses intact blocks
without running their searches again; final counters are assembled
only when every block is present. The independent audit also verifies
that concatenating all blocks reconstructs the exact pin stream.

The nonempty control (chart 1 at eleven corrections) reproduced the
previous terminal output byte-for-byte in five seven-pin blocks (30
pins; 31 tests). The empty control (chart 2 at eleven corrections)
matched its prior terminal output with zero blocks. The 16 new
chart-15 residue checkpoints all passed original-input hash and block audits.

In the existing replay workspace:

```sh
bash run-sharded-durable.sh 15 10 82 8
bash run-sharded-durable.sh 15 12 82 8
python3 audit-shards.py 15 10 8 m31-orbit-mask
python3 audit-shards.py 15 12 8 m31-orbit-mask
python3 audit-coverage.py
```
