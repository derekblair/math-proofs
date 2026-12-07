# Rank-six class-zero count twelve, zero-centered quota zero excluded

In Lou–Xu–Wang’s balanced-nine nonlinearity-242 search, this excludes the
minimum-cut-eight, 25-point, half-distance-158, weight-136 branch with
short-side rank six, class zero, 12 corrections, and none of those
corrections at centered zero sites. Both interior and transverse radicals
are included. The positive quotas remain open as full cases. This is not
a Lean proof and does not resolve the original Open Problem 1.

The existing packed six-plus-six enumeration from the [count-ten replay](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ZERO-TEN-EXCLUDED.md)
runs on all sixteen residues of the XOR of the first six sorted sites.
A lexicographically least support in its signed-base linear orbit has
lexicographically least prefixes: a smaller transformed prefix would
force a smaller full transformed set. Thus the linear prefix filter
retains a representative. The fixed sign at every occupied site
makes this an orbit argument for signed supports as well.

| Stage | Total |
|---|---:|
| Left bank rows | 3,203,899 |
| Right rows | 66,255,619 |
| Nominal candidate joins | 10,603,533,222 |
| Full palette and rank-six phase | 10,335,391 |
| Capacity-passing signed pins | 445,705 |
| Interior / transverse pins | 159,505 / 286,200 |
| Signed orbit representatives | 1,674 |
| Opposite quota tests | 5,022 |
| Survivors | 0 |

Direct integer character products independently checked all 445,705
pins, including sign, quota, exact residue, palette, quadratic ANF,
Walsh magnitude, and capacity. Independent exhaustive re-expansion
under the 144 linear base symmetries and 128 affine layer shears covered
every raw support from exactly one emitted representative. The optimized
and plain builds of the shared opposite-side solver agreed on all
sixteen shards. The plain build keeps the quota semantics and disables
the six optional pruning flags; it is not independent of the written
opposite-side reduction.

For positive quotas 1 and 2, only residue 0 of 128 has been tested:
6,021 and 9,661 representatives, with 11,976 and 11,932 opposite quota
tests respectively, all negative. These pilot counts are not claimed
to cover the remaining positive quotas.

### Replay

Recover the prior count-ten archive into `previous-k10/`, and the prior
[count-eighteen interior archive](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ZERO-EIGHTEEN-INTERIOR-EXCLUDED.md)
into `tree/`. Place the new source files beside those directories,
stripping `m25-r6-k12-` from the source filenames. Compile:

```sh
c++ -O3 -std=c++20 -mpopcnt previous-k10/M25SmallCountPacked.cpp -o M25SmallCountPacked
c++ -O3 -std=c++20 -mpopcnt tree/M25OrbitBudget18.cpp -o tree/M25OrbitBudget18
c++ -O3 -std=c++20 -mpopcnt tree/M25RankFiveOpposite.cpp -o tree/M25RankFiveOpposite
bash run-k12-q0-chart.sh 16
bash run-k12-q0-opposite.sh
python3 k12-signed-base-linear-group.py tree/case-6-0.base > k12-q0-mod16/linear-group.txt
c++ -O3 -std=c++20 -mpopcnt AuditK12OrbitCoverage.cpp -o AuditK12OrbitCoverage
cat k12-q0-mod16/residue-*.tsv | ./AuditK12OrbitCoverage tree/case-6-0.base k12-q0-mod16/linear-group.txt k12-q0-mod16/orbit.pins 445705
```

The orbit bank supplied separately decodes with `base64 -d | xz -dc`.
Compressed SHA-256: `b0e4aa79570d84f3ec0a4e671ef9925ef51655e45d66cd73cbe94e4db1b9d506`.
Decompressed SHA-256: `9d9af4b9758c3810d265b91f21d8fb616f7ee5641bc9eee776da8d23d1266636`.

### Independent opposite-side occupancy replay

A separate integer-only route uses the direct menu builder from the
count-ten archive and the new standalone ordinary audit. Across all
1,674 representatives it makes the same 5,022 quota calls. It
expands 1,055,980 exact ordinary menus, of which 6,851 pass the
coordinate-wise mean bound. The standalone audit exhausts their
ordinary selections by exact count intervals (43,985,551 search
nodes); 232 pass all scalar mean and total weighted-mean checks.

The 232 are eliminated by the exact occupancy total, without the
recursive production checker. For each projected pair, a mean from
`{-18,-14,-10,-6,-2,2,6}` comes from two values in
`{-18,-10,-2,6}`. Count how many of the two values are interior
(`-10` or `-2`). The attainable counts, in increasing mean order,
are `{0},{1},{1,2},{0,2},{1,2},{1},{0}`. Sum the 64 such sets
by bitset convolution. The required total is 25−8=17; none of the
232 mean-feasible leaves can have that total.

From the decoded bank, run
`python3 previous-k10/audit-m25-scalar-means.py tree/case-6-0.base k12-q0-mod16/orbit.pins ordinary.txt`.
Compile the attached `AuditK12OrdinaryOccupancy.cpp` with C++20,
then run it on `ordinary.txt`. It depends on neither of the original
opposite solvers. The reduction from the open problem to these
finite menus is still written mathematics, not Lean-certified.
