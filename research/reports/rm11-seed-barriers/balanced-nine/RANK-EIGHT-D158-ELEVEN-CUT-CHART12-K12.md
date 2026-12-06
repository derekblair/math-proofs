# Chart 12 excluded at twelve signed corrections

Chart 12, weight 88, now has sealed exact terminal records for all eight
left-XOR residues. This same numeric-order search used the bit-mask
stabilizer comparator validated in the preceding controls. The ordered
pair count is 787,715,427,504 across eight residues. The quotient stages
ran 25,148 mean tests and found no survivors. Tests can repeat orbits
across residues and do not count distinct solutions.

The aggregate now records 17 of 167 exact external exclusions for the
rank-eight, 31-point, minimum-eleven branch. This is not an end-to-end
Lean result and does not settle Lou–Xu–Wang Open Problem 1. Replay using
the earlier format, inputs and binaries:

```sh
bash run-sharded.sh 12 12 88 8 m31-orbit-mask
python3 audit-shards.py 12 12 8 m31-orbit-mask
python3 audit-coverage.py
```
