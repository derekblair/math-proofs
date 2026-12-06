# Chart 47 excluded at eleven corrections

Walsh weight 91. All eight residues of the three-plane right-count
executable completed and passed independent provenance and block
audits. This is the first complete scope using that variant. The
signed-pivot optimization is separate and was not enabled.

The replay counted 1,704,015,639,934 nominal ordered budget pairs,
zero physical mean tests and zero survivors. These are workload
counters, not distinct candidates. The result brings external exact
coverage to 65 of 167 excluded chart/budget pairs. It is not a Lean
certificate for the scope or a solution to the published problem.

```sh
bash run-sharded-durable.sh 47 11 91 8 m31-right-three-planes
python3 audit-shards.py 47 11 8 m31-right-three-planes
```

## Signed pivot: exact dense control, no speed win

In a separate test on chart 31 k10 residue 0/8, one binary with
the pivot off and then on produced identical ordered streams of
28,319 pins and the same semantic counters. The gate rejected 623
prefixes, reducing nominal leaves from 12,726,025 to 12,721,943
and nominal pairs from 3,331,426,683 to 3,331,425,146. Wall time
was 12.420 seconds off and 12.987 on. Leave this gate off by default;
the result does not negate the independently tested three-plane
count representation used in chart 47.
