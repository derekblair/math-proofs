# Rank eight, 31 points, minimum eleven: first checks at 10–12 signed corrections

This continues the weight-136, half-distance-158 branch in the reduction for
Lou–Xu–Wang Open Problem 1. The earlier report excludes local correction
counts at most nine. Nothing here settles the remaining branch or the
published problem. The checks are exact C++/Python, not Lean certification.

## Scope and results

All 167 correction/chart scopes generated for counts 10–12 have a nonempty
moment test, so moment feasibility by itself excludes none. There are 58
scopes at 10, 49 at 11, and 60 at 12. The first completed physical pipelines
were:

| Chart | Corrections | Weight | Ordered pairs within budget | Palette / phase | Compatible pins | Mean tests | Live |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 10 | 88 | 99,984,525,757 | 0 / 0 | 0 | 0 | 0 |
| 0 | 12 | 88 | 673,568,051 | 384 / 384 | 0 | 0 | 0 |
| 3 | 12 | 82 | 31,725,949,515 | 1,445,603 / 1,445,603 | 3,926 | 310 | 0 |

The chart-3 pins reduce to 310 orbits in the physical quotient. These are
tested, not an extrapolation to other charts. The pair counts are
meet-in-the-middle counters before the palette filter, not counts of
physical candidates and not a claim of distinct mathematical orbits.
The pinned representative files and raw terminal records are included.

## Replay

Decode the attached `min11-signed-10-12-first.tar.gz.b64-part-00` using
`base64 -d`, and verify compressed SHA-256
`e419fb861cbe80b3ecce057b13099df7888f48b686e75a13757ede5b7c4f213b`.
Unpack it into an empty directory. The earlier k9 exact source bundle
has compressed SHA-256
`b6f2c28008e20299f39d68e1bcf0bec1d9ec4ace98d27a58439ffa8168e262c5`;
unpack it into `original/` in the same directory. Build the reused
drivers with a C++20 compiler (e.g. GCC, with assertions enabled):

```sh
mkdir -p bin
for s in m31-packed-cache m31-packed orbits12wide mean31-quotient; do
  g++ -O3 -std=c++20 "original/$s.cpp" -o "bin/$s"
done
python3 audit-local.py
VALIDATE_CACHE=1 bash run-local.sh 38 9 91
bash run-local.sh 4 10 88
bash run-local.sh 0 12 88
bash run-local.sh 3 12 82
python3 audit-local.py
```

The k9 check replays the prior chart-38 terminal record, including
205 palette/phase rows, three pins and a single failed physical mean test.
The first invocation of the audit should read the included records;
the final one checks the newly generated records instead. The summary
parser is a consistency check, not a substitute for recomputing them.
