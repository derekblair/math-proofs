# Thirteen more short-side count-15 cases ruled out

Exact external computation now excludes 89 of 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
These exclusions are neither Lean certificates nor a solution of the
full problem.

The final eight eleven-active cases are excluded, completing that
class. Fixing the inactive half leaves 39 row orbits. The audit
checked all branch indexes across 8,897 shards, covering 9,093,988
lifts and producing 35,500 local pins. Both opposite-side checkers
rejected all 37,874 quota calls.

The five new seven-active cases are the four zero-quota cases at
radicals 1, 31, 64, and 79, and the case `(q,p,a,z,h)=(1,7,0,31,0)`.
Fixing the active half gives 5,784 rooted row orbits, 328,647
canonical phases, 416,847 lift branches, and 64,833 local pins.
Both checkers rejected all 86,792 quota calls. Three seven-active
cases remain.

A separate audit recounted admissible quotas and checked up to 256
direct Walsh transforms for each nonempty pin bank.

Concatenate [part 0](m25-r7-k15-p7-p11-part-00),
[part 1](m25-r7-k15-p7-p11-part-01),
[part 2](m25-r7-k15-p7-p11-part-02), and
[part 3](m25-r7-k15-p7-p11-part-03), then base64-decode.
Gzip SHA-256:
`8717842f6d4b9022e9477b40da30b8979eb4775c3156a7f4d0e5853d0b3b38b1`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
The live exact calculations and both audits finished. A whole
replay of this extracted archive remains unverified.
