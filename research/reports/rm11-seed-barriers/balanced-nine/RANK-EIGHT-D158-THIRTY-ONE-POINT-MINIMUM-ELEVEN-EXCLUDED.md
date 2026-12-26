# Exact exclusion of the rank-eight 31-point minimum-eleven branch

Consider the weight-136, half-distance-158, rank-eight reduction of
[Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
Under the existing reduction, a 31-point configuration cannot have
minimum cut eleven. With the [previous upper bound on the minimum
cut](RANK-EIGHT-D158-THIRTY-ONE-POINT-TWELVE-CUT-EXCLUSION.md), this
leaves only minimum cuts at most ten in that geometry. It does not
exclude those smaller cuts or resolve balanced nonlinearity 242.

The [earlier replay through nine local
corrections](RANK-EIGHT-D158-THIRTY-ONE-POINT-ELEVEN-CUT-AT-LEAST-TEN-LOCAL-CORRECTIONS.md)
leaves 10, 11, and 12. A fresh signed intake regenerated all 24
relation-code shapes, 111 syndrome representatives before chart
filtering, and the same 109 retained representative files byte for
byte. Intersecting the signed intake with correction counts 10--12
gives exactly the 167 rows in the job manifest.

| Corrections | Cases completed | Nominal ordered pairs | Physical mean tests | Survivors |
| --- | --- | --- | --- | --- |
| 10 | 58 | 7,475,805,648,236 | 26,560,381 | 0 |
| 11 | 49 | 10,171,000,485,443 | 41,894,162 | 0 |
| 12 | 60 | 6,559,930,681,124 | 9,617,492 | 0 |

Each row of the underlying manifest has an unsharded replay or one
complete homogeneous residue partition. The two ledger implementations
agree. Physical mean counts are not counts of distinct orbits.
Nominal pairs are counters before filtering, not mean-solver calls.
The last five completed cases were both correction counts in charts
106 and 107, plus chart 108 at 11 corrections. All 40 of their residues
passed provenance and block checks; the separate quota count matched
the physical mean-call counts. A zero-pin chart was closed by the
preceding necessary gates, not by treating an empty mean replay as a
standalone certificate.

## Reproduce the census and selected runs

Concatenate [part 0](min11-complete-terminal-census-part-00), [part 1](min11-complete-terminal-census-part-01), [part 2](min11-complete-terminal-census-part-02), [part 3](min11-complete-terminal-census-part-03), [part 4](min11-complete-terminal-census-part-04), [part 5](min11-complete-terminal-census-part-05) in order and decode with `base64 -d`.
The compressed SHA-256 is `76c03144eb3710aa4550d3a86d53bf77d873c050ff654e443041fdc0a58c9388`. Unpack into an empty directory.

Starting from the extracted directory, run:

```sh
python3 audit-coverage.py
python3 audit-terminal-census.py k10-12 | cmp - manifest.json
```

The archive combines terminal records, chart inputs and replay source.
It does not contain all historical intermediate pins or executable
images. For a fresh run, use an extracted copy and move its included
`k10-12/results` directory aside before the commands below, since
`run-sharded-durable.sh` skips an existing terminal file.

```sh
mkdir -p bin k10-12/results k10-12/diagnostics k10-12/checkpoints
for name in orbits12wide mean31-quotient; do
    g++ -std=c++20 -O3 -mpopcnt "original/$name.cpp" -o "bin/$name"
done
g++ -std=c++20 -O3 -mpopcnt m31-right-three-planes.cpp -o bin/m31-right-three-planes
bash run-sharded-durable.sh 108 11 91 8 m31-right-three-planes
python3 audit-shards.py 108 11 8 m31-right-three-planes
```

This is a computer-assisted, exact-integer exclusion, with the
reduction and implementation soundness outside the Lean kernel. It
is not a Lean certificate for the branch or for the full conjecture.
