# Chart 19 excluded at ten and twelve signed corrections

Both weight-88 scopes of chart 19 now have complete eight-residue
partitions. At ten corrections the exact search counted 226,542,751,626
ordered budget-compatible pairs and ran 9,241 physical mean checks.
At twelve corrections the corresponding counts were 232,287,430,054
and 663. Both live counts are zero. The check counts can include
repeated orbits across residues or budgets.

The 16 sealed residue inputs and block output partitions passed the
independent audit. The aggregate now records 25 of 167 external exact
exclusions in the rank-eight, 31-point, minimum-eleven branch. This
does not establish an end-to-end Lean proof or solve the published
Lou–Xu–Wang problem.

```sh
bash run-sharded-durable.sh 19 10 88 8
bash run-sharded-durable.sh 19 12 88 8
python3 audit-shards.py 19 10 8 m31-orbit-mask
python3 audit-shards.py 19 12 8 m31-orbit-mask
```
