# Count-15 radical-79 slot with one marked point excluded

Exact external computation excludes the slot (q,p,a,z,h)=(1,9,1,79,0)
in the rank-seven short side of the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).

The audit checked 43 inactive-side representatives, 20,225
sealed shards and 20,684,689 exact lift branches. Both opposite-side
implementations returned the same terminal line:

    terminal 18 0 rows 30784 tests 30784 live 0

The independent quota recount and direct Walsh controls returned:

    30784 pins; 256 direct Walsh controls; [(1, 30784)] opposite quota calls

The [coverage ledger](m25-r7-k15-coverage-p9-z79-a1.tsv) now indexes
126 of 128 exact exclusions. The two open slots both have nine active
points, radical 79, and no marked point. These are external exact
computations, not Lean certificates or a solution of the full open problem.

Concatenate the archive parts in order and base64-decode.
The gzip SHA-256 is `747b7284c7241ba6b5b8af9e5d6c39d125f9c51a2de20d9efede14f68228a86f`. Extract and run `bash replay.sh`
using Python 3 and a C++20 compiler. The live search and terminal
audits passed; a full independent rerun from the archive remains pending.

- [Part 00](m25-r7-k15-p9-z79-a1-1142-part-00)
- [Part 01](m25-r7-k15-p9-z79-a1-1142-part-01)
- [Part 02](m25-r7-k15-p9-z79-a1-1142-part-02)
