# Third width-22 pilot: 24 more selected keys

Regenerated 68,046,621 retained prefix pairs over 24 selected keys, disjoint from both earlier pilots. There were 4,930 raw residual prefix rows. Literal and bitset hidden-fiber checks agree on 3,611,503 combinations and 309,143,968 classified records (259,138,230 triples and 50,005,738 sixes), with none unresolved. Counts are search records, not distinct admissible arrays. The sole selected two-column hidden key, 10x10/317, has zero raw residual prefix rows; this is not a general two-column exclusion.

Together the three pilots cover 80 selected keys. Width 22 is not settled, the established first-six cutoff remains 64, and this packet is not Lean-verified.

Archive SHA-256: `08fc4608b092820cb278bc576e15c713e1adaaac112872c9a6d9a0d737a525d4`. Extract alongside the earlier frozen atlases and the first width-22 pilot source. Run `sha256sum -c THIRD22.sha256` and `python3 toku22-third-three/audit-third.py | cmp - toku22-third-three/REPLAY-THIRD.log`; root cold-audited this snapshot. With the same sources, `VERIFY_RECORDED=1 bash toku22-third-three/replay-third.sh` independently rebuilds both completion evaluators and compares their logs.
