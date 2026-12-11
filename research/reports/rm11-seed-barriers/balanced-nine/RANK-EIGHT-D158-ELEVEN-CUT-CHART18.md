# Chart 18 excluded at ten and twelve signed corrections

Both weight-82 scopes on chart 18 have complete eight-residue partitions.
At ten signed corrections the search counted 38,912,721,062 ordered
budget-compatible pairs and ran 234,432 exact physical mean checks.
At twelve corrections it counted 28,362,947,872 pairs and ran 100,328
mean checks. Neither scope produced a survivor. The sum of physical
checks can repeat orbits between residues or tested budgets.

All 16 sealed inputs and block reconstructions passed the independent
audit. This brings coverage to 23 of 167 exact external exclusions
in the rank-eight, 31-point, minimum-eleven branch. This is not an
end-to-end Lean result or a solution to the original published problem.

```sh
bash run-sharded-durable.sh 18 10 82 8
bash run-sharded-durable.sh 18 12 82 8
python3 audit-shards.py 18 10 8 m31-orbit-mask
python3 audit-shards.py 18 12 8 m31-orbit-mask
```
