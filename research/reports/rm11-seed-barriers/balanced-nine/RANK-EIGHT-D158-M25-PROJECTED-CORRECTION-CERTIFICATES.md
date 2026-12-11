# Six short-side classes excluded in the 25-point branch

The [18-class signed eight-cut atlas](RANK-EIGHT-D158-M25-SIGNED-EIGHT-CUT-ATLAS.md)
for the 25-point, rank-eight, weight-136, distance-158 reduction now
has six excluded classes. Rank-five classes 5 and 9 were already
excluded analytically. The new screens also exclude rank-five classes
6, 8 and 10, and rank-six class 5. These four are exact external
exclusions under the written reduction, not Lean-certified.

## Projected correction relaxation

At every short-direction spatial fibre, put a nonnegative total
for each admissible correction sign. At a nonzero centered site,
only the centered sign is allowed. At a zero site both signs are
allowed, but their combined multiplicity cannot exceed the size of
the fibre. Sum the ordinary totals to k−q and the zero totals to q.
Each tangent Walsh coefficient is a signed linear combination of
these counts. Its possible values are constrained by the signed
palette for A−3T, magnitude at most k, and parity k. An empty
menu immediately excludes the case; otherwise retaining its minimum
and maximum is a relaxation.

The earlier relaxed moment program with budget 18 generates 571
candidate (chart,k,q) combinations, ignoring the stronger existing
rank-seven restrictions. The projected screen removes 280 by empty
menus and 128 by exact rational linear certificates. The floating
solver only finds candidate dual weights. The checker verifies
nonnegativity, zero in every variable coefficient, and strictly
negative constant with Python fractions. A numerical status without
an exact dual never counts.

## Inactive-half capacity

For a rank-six quadratic phase, its inactive half contains at
most U centered zeros, where U is the maximum over all nonzero
radical characters and either half. Ordinary corrections in that
half can only reduce the available capacity. The opposite mean
capacity inequality gives the necessary lower bound
`2k−2(109−w)/3+4q`, where w is the centered support weight:
the total budget is 18, ambient size is 25, short size is 8, and
the total number of paired corrections is at least q. Its use is
the same capacity condition as in the preceding physical replay.
Eight more cases fail that inequality. The remaining 155 pass these
relaxations only and are not asserted feasible.

For example, rank-six class 5 has weight 112 and at most 16 zero
sites. Its four projected survivors require (k,q) of (8,8),
(10,7), (10,8), or (12,6). Every required capacity exceeds 16.
A separate direct enumeration of its (8,8) scope covered all
12,870 supports and 3,294,720 sign assignments. There were 128
local pins, not zero: it is the capacity condition that excludes
them. This separates the local and opposite-side conclusions.

Concatenate [part 0](m25-projected-certificates-part-00) and
[part 1](m25-projected-certificates-part-01), then base64-decode.
The gzip SHA-256 is
`574c21ce1407d2a25ad3743911529457033511247170bc3baf4687c9b53bf311`.
After extraction, run:

```sh
python3 audit-m25-screen-coverage.py moments \
  m25-eightcut-full-signed-atlas.txt m25-projected-farkas.jsonl | \
  cmp - m25-projected-coverage.txt
```

The package includes source plus all 342 scalar moment terminal
records. For a fresh scalar replay, build `moments-relaxed.cpp`
with C++20 and `-DBUDGET=18`; pass correction count and short
rank, with the selected chart base on standard input. The dual
replay does not require SciPy or a linear optimizer.
