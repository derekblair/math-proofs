# Sixteen local corrections are excluded in rank-six class 1

This excludes a case of the 25-point, affine-rank-eight,
weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The [count-12](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-TWELVE-EXCLUDED.md)
and [count-14](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-FOURTEEN-EXCLUDED.md)
cases were excluded before; count 18 is not covered here.
The calculation is exact external replay, not a Lean proof.

At count 16, two of 26 radical slots fail joint moments. All
other radicals are interior. The 24 exact tangent joins leave
4,556,037 projected rows, which the omitted-pair check reduces
to 644,850 seeds. The omitted-pair check can now run without
the sumset iteration: for a pair with zero centered coefficients,
its possible (active squared mass, inactive squared mass,
signed active mass) triples are (4,0,-2), (4,16,2), and
(36,0,6), subject to the correction quotas. This follows by
looking at the two signed-palette values -3(c+d) and -3(c-d).
Their equal signs require c+d and c-d each to lie in the same
one of the two sets {-2,6} and {2,-6}. If x and y count the
third and second types among m omitted pairs, the exact totals
are (4m+32x,16y,-2m+8x+4y). A type unavailable at that quota
must have count zero. The prior iterative sumset and this
formula produce byte-identical seed banks at count 16.

The same affine gauge gives 267,934,464 physical lifts.
Of those, 4,778,046 meet the scalar palette, 2,459,574 have
quadratic phase rank six, and 590,580 meet every local signed
pin constraint. Both plain and optimized opposite runs reject
all 734,580 quota calls, without any orbit reduction of the
pin bank. A separate script independently counts 272,628 calls
at quota zero and 461,952 at quota one, and recomputes the
Walsh tests on 256 pins.

Base64-decode the [replay archive](m25-r6-j1-sixteen.b64),
gzip SHA-256
`77067a29c48cb1fa0c5e87c5471ab1ff4e4d561ca8df246b2c392fccca05a2c5`.
Run `bash replay-k16.sh` after extraction. Upstream chart,
radical and moment reductions are in the preceding reports.

[Integer palette and sum identities](M25ZeroPairTypes.lean)
are kernel-checked with Lean 4.34.1 at trust level zero using
only standard axioms. The chart reductions, physical census
and opposite exclusions remain external.
