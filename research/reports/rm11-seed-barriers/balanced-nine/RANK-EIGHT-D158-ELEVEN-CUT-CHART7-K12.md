# Chart 7 excluded at twelve signed corrections

All eight left-XOR residues of chart 7, weight 82, at twelve local
corrections have complete terminal records. The ordered, budget-compatible
pair counter is 92,366,628,338 in total. Across the eight independent
physical quotient passes, 384,455 exact mean checks produced zero survivors.
A physical orbit can be repeated across shards, so this is a count of
executed checks, not of distinct orbits.

This is the twelfth exact exclusion among 167 signed chart/correction
scopes in the rank-eight, 31-point, minimum-eleven branch. The twelve
exclusions comprise two ten-correction, five eleven-correction, and five
twelve-correction scopes. This neither resolves the branch nor
establishes a solution to Lou–Xu–Wang Open Problem 1.

Replay with the previously published suffix-XOR workspace, then audit:

```sh
bash run-sharded.sh 7 12 82 8
python3 audit-shards.py 7 12 8
python3 audit-coverage.py
```

The terminal-record file includes the exact records and hashes. The earlier
interrupted unsharded attempts are not results. This is external exact
computation, not a Lean certificate for the exclusion.
