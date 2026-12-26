# All four- and five-active cases are ruled out at short-side count 15

Exact external computation now excludes 52 of the 128 normalized
rank-seven short-side count-15 cases in the 25-point minimum-cut-eight,
affine-rank-eight, weight-136, half-distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The ten new cases are the eight four-active cases at radical 127
and the two five-active cases at radicals 31 and 79.
This is not a Lean certificate or a solution of the published problem.

Fixing the active half leaves 152 rooted row orbits across the ten
cases. Exact dual-phase enumeration and parity lifting reported
17,371 canonical phases and 18,024 lift branches. The audit checked
every branch index and extracted 15,972 local pins. Both opposite-side
implementations rejected all 18,435 quota calls: every pin was checked
at every admissible quota. A separate checker recounted the quotas and
verified up to 256 direct Walsh controls in each nonempty case.

The brute quadratic-phase enumerator and the pinned dual enumeration
produced byte-identical phase lists on four fixed-row controls,
including both five-active radicals. These are replay controls, not a
claim of independent human peer review.

Concatenate [part 0](m25-r7-k15-p4-p5-part-00) and
[part 1](m25-r7-k15-p4-p5-part-01), then base64-decode.
Gzip SHA-256:
`df59c85953b9e4d02547e2bce0a76f1a54a758d031226b54bf58344b6f11304e`.
Extract and run `bash replay.sh` with Python 3 and a C++20 compiler.
Live audits passed; a fresh whole replay from this archive is still
unverified.
